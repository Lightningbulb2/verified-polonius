"""Is a broken checker noticed? For each entry of mutants.py, breaks a copy of the Lean checker. As a
control, the checker `unchanged` goes through the same: it must pass.

  python3 -I hunt.py tests <lean project> <work directory> <fuzz program> [options] [mutant ..]
      Builds it with proofs switched off and lets `fuzz hunt` look for a wrong answer.
  python3 -I hunt.py proofs <lean project> <work directory> [options] [mutant ..]
      Compiles it with its proofs, which must fail.

    --seconds N   time per mutant and kind of input (default 3)
    --kinds K,K   (default: every kind)
    --jobs N      copies at a time (default 8 for tests, 3 for proofs)
    --part I/N    only every N-th mutant, beginning with number I (from 0)
    --minutes N   do not begin with another one after that time (default 60)
    --out FILE    append the results as tab-separated lines: mutant, kind, functions needed, how;
                  or mutant, file, line, declaration, message

The Lean project itself is not modified."""

import concurrent.futures, os, re, runpy, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
MUTANTS = runpy.run_path(os.path.join(HERE, "mutants.py"))["MUTANTS"]
UNCHANGED = ("unchanged", None, None, None, "the checker as it is")
KINDS = "tiny,raw,mir,fz-mix,fz-line,fz-rows,fz-slots,fz-wide,fz-many,bad"


DECLARATION = re.compile(r"(@\[[^\]]*\]\s*)*((private|protected|noncomputable)\s+)*"
                         r"(?P<what>def|abbrev|instance|structure|inductive|theorem|lemma|example)\b\s*(?P<name>\S*)")


def declarations(text):
    """(start, end, what, name) of every declaration; each ends where the next unindented word,
    comment or attribute starts, except for `termination_by` and `decreasing_by`."""
    starts = [m.start() for m in re.finditer(r"^(?!termination_by|decreasing_by|deriving)[^\s·|)}\]]", text, re.M)]
    for start, end in zip(starts, starts[1:] + [len(text)]):
        found = DECLARATION.match(text, start)
        if found:
            yield start, end, found["what"], found["name"]


def patched(text, old, new):
    """Replaces one occurrence in the definitions (the only one, unless its number is given) or all."""
    if isinstance(old, list):
        for o, n in zip(old, new, strict=True):
            text = patched(text, o, n)
        return text
    which = None
    if isinstance(old, tuple):
        old, which = old
    places = [m.start() for m in re.finditer(re.escape(old), text)]
    code = [(a, b) for a, b, what, _ in declarations(text) if what in ("def", "abbrev", "instance")]
    places = [at for at in places if any(a <= at < b for a, b in code)]
    if not places or (which is None and len(places) != 1):
        raise ValueError(f"{len(places)} occurrences of {old!r}")
    for at in reversed(places if which == "all" else [places[which or 0]]):
        text = text[:at] + new + text[at + len(old):]
    return text


def limited(command, seconds, **more):
    """Runs a command politely: low priority, limited memory and time."""
    line = 'ulimit -v 16000000; exec nice -n 18 timeout "$0" "$@"'
    return subprocess.run(["bash", "-c", line, str(seconds), *command],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **more)


def broken_copy(mutant, project, copy):
    name, file, old, new, _ = mutant
    shutil.rmtree(copy, ignore_errors=True)
    shutil.copytree(project, copy, symlinks=True)
    if mutant is UNCHANGED:
        return
    path = os.path.join(copy, "VP", file + ".lean")
    with open(path) as f:
        text = f.read()
    with open(path, "w") as f:
        f.write(patched(text, old, new))


def without_proofs(project):
    """Makes Lean accept every proof unseen. The two options do that for theorems and for `by`, but not
    for `decreasing_by`."""
    with open(os.path.join(project, "lakefile.toml"), "r+") as f:
        settings = f.read()
        f.seek(0)
        f.write(settings.replace("[leanOptions]\n", "[leanOptions]\ndebug.proofAsSorry = true\ndebug.byAsSorry = true\n", 1))
    for file in os.listdir(os.path.join(project, "VP")):
        with open(os.path.join(project, "VP", file), "r+") as f:
            text = f.read()
            f.seek(0)
            f.truncate()
            f.write(re.sub(r"^decreasing_by.*(\n[ \t].*)*", "decreasing_by all_goals exact (by decide)", text, flags=re.M))


def by_tests(mutant, project, work, options):
    """(True, a line per kind of input) if the fuzzer notices, else (False, ...)."""
    name = mutant[0]
    copy = os.path.join(work, name)
    try:
        broken_copy(mutant, project, copy)
        without_proofs(copy)
        built = limited(["lake", "build", "vpcheck"], 300, cwd=copy)
        if built.returncode != 0:
            errors = [l for l in built.stdout.splitlines() if "error" in l][:3]
            return None, [["does not build even without proofs", " | ".join(errors)]]
        out = os.path.join(copy, "raw")
        built = limited(["bash", os.path.join(HERE, "..", "vpraw", "build.sh"), copy, out, "vpraw", "checked"], 300)
        if built.returncode != 0:
            return None, [["does not link", " | ".join(built.stdout.splitlines()[-4:])]]
        seconds = int(options["--seconds"])
        run = limited([options["fuzz"], "hunt", "--seconds", str(seconds), "--kinds", options["--kinds"],
                       "--patience", "2000", "--checker", out + "/vpraw", "--checked", out + "/vpraw-checked"],
                      60 * seconds + 60)
        if run.returncode not in (0, 2):
            return None, [["fuzz fails", " | ".join(run.stdout.splitlines()[-4:])]]
        lines = [line.split("\t") for line in run.stdout.splitlines()]
        return any(n != "-" for _, n, _ in lines), lines
    finally:
        shutil.rmtree(copy, ignore_errors=True)


def by_proofs(mutant, project, work, options):
    """(True, where Lean first complains) if it does not compile, else (False, ...)."""
    copy = os.path.join(work, mutant[0])
    try:
        broken_copy(mutant, project, copy)
        built = limited(["lake", "build", "VP"], 600, cwd=copy)
        errors = re.findall(r"error: (?:\./)*(VP/\w+\.lean):(\d+):\d+: (.*)", built.stdout)
        if built.returncode == 0:
            return False, [["-", "-", "-", "it compiles" + (", with `sorry`" if "sorry" in built.stdout else "")]]
        if not errors:
            return None, [["-", "-", "-", " | ".join(built.stdout.splitlines()[-3:])]]
        file, line, message = errors[0]
        with open(os.path.join(copy, file)) as f:
            text = f.read()
        at = sum(len(l) + 1 for l in text.split("\n")[:int(line) - 1])
        inside = [f"{what} {name}" for a, b, what, name in declarations(text) if a <= at < b]
        return True, [[file, line, *(inside or ["-"]), message]]
    finally:
        shutil.rmtree(copy, ignore_errors=True)


def main(args):
    if not args or args[0] not in ("tests", "proofs"):
        sys.exit(__doc__)
    tests = args.pop(0) == "tests"
    options = {"--seconds": "3", "--kinds": KINDS, "--jobs": "8" if tests else "3", "--part": "0/1", "--out": "", "--minutes": "60"}
    words = []
    while args:
        word = args.pop(0)
        if word in options:
            options[word] = args.pop(0)
        elif word.startswith("--"):
            sys.exit(__doc__)
        else:
            words.append(word)
    if len(words) < 2 + tests:
        sys.exit(__doc__)
    project, work = words[:2]
    names = words[2:]
    if tests:
        options["fuzz"] = names.pop(0)
    all_of_them = [UNCHANGED, *MUTANTS]
    unknown = set(names) - {m[0] for m in all_of_them}
    if unknown:
        sys.exit(f"no such mutant: {', '.join(unknown)}")
    first, of = map(int, options["--part"].split("/"))
    chosen = [m for m in all_of_them if not names or m[0] in names][first::of]
    os.makedirs(work, exist_ok=True)
    right, end = 0, time.time() + 60 * float(options["--minutes"])
    judge = by_tests if tests else by_proofs
    with concurrent.futures.ThreadPoolExecutor(min(int(options["--jobs"]), 8)) as pool:
        in_time = lambda m: judge(m, project, work, options) if time.time() < end else (None, [["no time left"]])
        runs = {pool.submit(in_time, m): m[0] for m in chosen}
        for run in concurrent.futures.as_completed(runs):
            name = runs[run]
            try:
                ok, lines = run.result()
            except ValueError as e:
                ok, lines = None, [["cannot be applied", str(e)]]
            if name == "unchanged":
                verdict = {True: "WRONGLY REJECTED", False: "passes, as it should", None: "PROBLEM"}[ok]
                ok = None if ok is None else not ok
            else:
                verdict = {True: "caught", False: "SURVIVES", None: "PROBLEM"}[ok]
            right += ok is True
            if tests and ok is not None:
                print(f"{name}: {verdict}: {'  '.join(f'{kind} {n}' for kind, n, _ in lines)}", flush=True)
            else:
                print(f"{name}: {verdict}: {'; '.join(' '.join(line) for line in lines)}"[:300], flush=True)
            if options["--out"]:
                with open(options["--out"], "a") as f:
                    f.writelines("\t".join([name, *line]) + "\n" for line in lines)
    print(f"{right} of {len(chosen)} as expected")
    return right == len(chosen)


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1:]) else 2)
