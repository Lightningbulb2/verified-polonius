"""Compiles rustc's own UI tests and compares everything the compilers print.

usage: python3 -I compare-ui.py <rust checkout> <toolchain>/bin [--lines | --before VP_RUSTC] [--jobs N]
                                [--timeout SECONDS]

The compilers:

  default     rustc as released
  official    the same with -Zpolonius=legacy
  repaired    vp-rustc with POLONIUS_ALGORITHM=Hybrid: the official engine, but the repaired input
  verified    vp-rustc: the verified checks, on the same repaired input

`repaired` and `verified` must print the same, with one exception: `verified` reports an illegal access only if
the rules of `-Zpolonius=next` forbid it, too. So it may accept a test that `next` accepts as well (a fifth
compilation finds out). Where `official` ends differently, the repairs to the input are the reason, or this
exception. Where `default` ends differently, the rules of Polonius are. All these tests are listed.

With --lines, only `default` and `verified` are compared, by the lines with borrow errors: one error in a
test cannot hide another. A third run uses the location-insensitive analysis of the official engine. That one is
coarser than `default`, so it finds every error that `default` finds, unless something is missing in the input.

With --before, only `verified` and another vp-rustc are compared, one with a change for example. They must print the same.

Every test below tests/ui is compiled once per revision (metadata only, nothing is run), honouring
the same headers as corpus/ui.py.
"""

import argparse
import collections
import concurrent.futures
import functools
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "corpus"))
import ui

LEGACY = "-Zpolonius=legacy"
NEXT = "-Zpolonius=next"
COMPILERS = [("rustc", [], None), ("rustc", [LEGACY], None), ("vp-rustc", [LEGACY], "Hybrid"), ("vp-rustc", [LEGACY], None),
             ("rustc", [NEXT], None)]
JSON = "--error-format=json"
BY_LINE = [("rustc", [JSON], None), ("vp-rustc", [JSON, LEGACY], "LocationInsensitive"), ("vp-rustc", [JSON, LEGACY], None)]
SOURCE = re.compile(rb"/\S*/(?=(?:src|toolchain)/)")  # of the compiler itself: some messages name a line of it
BORROW_ERROR = re.compile(r"^error(\[E0(381|382|499|50\d|51[05]|521|59[4-7]|626|71[236]|716)\]|: lifetime may not)", re.M)
OUTCOME = {0: "accepted", 1: "rejected", 101: "crash", None: "timeout"}


def said(output):
    """Some folders and the files for long type names get a random name, and crash reports name the thread."""
    output = re.sub(rb"long-type-\d+", b"long-type", output)
    output = re.sub(rb"/rmeta\w{6}\b", b"/rmeta", output)
    return re.sub(rb"thread 'rustc' \(\d+\) panicked", b"thread 'rustc' panicked", output)


def compile_with(compiler, algorithm, args, cwd, timeout):
    """Returns the exit status (None: out of time) and what was printed."""
    env = {"PATH": os.environ["PATH"], "RUSTC_BOOTSTRAP": "1", "RUSTC_ICE": "0", "RUST_BACKTRACE": "0"}
    if algorithm:
        env["POLONIUS_ALGORITHM"] = algorithm
    try:
        done = subprocess.run([str(compiler), *args], cwd=cwd, env=env, timeout=timeout,
                              stdin=subprocess.DEVNULL, capture_output=True)
    except subprocess.TimeoutExpired:
        return None, b""
    return done.returncode, done.stdout + said(done.stderr)


def run_revision(test, revision, headers, compiler, mode, algorithm, work, timeout):
    """Starts from an empty folder, at the same place every time (messages may name it)."""
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir()
    aux = [(key, value) for key, value in headers if key in ("aux-build", "aux-crate")]
    flags = ui.build_aux(test, aux, work, timeout) if aux else []
    if flags is None:
        return None
    args = [str(test), "--emit=metadata", "--out-dir", str(work), *flags]
    args += ["--cfg", revision] if revision else []
    for key, value in headers:
        if key == "edition":
            args += ["--edition", ui.edition(value)]
        elif key == "compile-flags":
            value = re.sub(r"-Z *polonius(=\w+)?", "", value)
            args += ui.split_flags(value)
    return compile_with(compiler, algorithm, args + mode, work, timeout)


def run_test(test, bin, timeout, compilers):
    found = ui.headers(test)
    revisions = next((value.split() for _, key, value in found if key == "revisions"), [None])
    results = []
    for revision in revisions:
        mine = [(key, value) for only, key, value in found if only is None or revision in only]
        answers = [None] * len(compilers)
        if not any(key == "proc-macro" for key, _ in mine):
            with tempfile.TemporaryDirectory() as parent:
                work = pathlib.Path(parent) / "work"
                answers = [run_revision(test, revision, mine, bin / name, mode, algorithm, work, timeout)
                           for name, mode, algorithm in compilers]
        results.append((f" ({revision})" if revision else "", *answers))
    return results


def error_lines(output, kind=BORROW_ERROR):
    """The file and line of each error of this kind; for a macro, where it is called."""
    lines = set()
    for message in map(json.loads, filter(lambda line: line.startswith("{"), output.decode(errors="replace").splitlines())):
        for span in message.get("spans", []):
            if span["is_primary"] and kind.search(message["rendered"]):
                while span["expansion"]:
                    span = span["expansion"]["span"]
                lines.add((span["file_name"], span["line_start"]))
    return lines


def compare_lines(results):
    total = collections.Counter()
    for name, default, coarser, verified in results:
        if verified is None:
            total["skipped, needs a proc macro of the test suite"] += 1
            continue
        lines, found = error_lines(default[1]), error_lines(verified[1])
        total["compilations"] += 1
        total["  with borrow errors"] += bool(lines or found)
        missing = lines - error_lines(coarser[1]) if coarser[0] in (0, 1) else set()
        for what, which in (("only the default rejects", lines - found), ("only vp-rustc rejects", found - lines),
                            ("MISSING IN THE INPUT", missing)):
            if which:
                total[f"with lines: {what}"] += 1
                print(f"{what}: {name}: {', '.join(str(line) for _, line in sorted(which))}")
        if coarser[0] not in (0, 1):
            total[f"location-insensitive analysis: {OUTCOME.get(coarser[0], coarser[0])}"] += 1
        if default[0] != verified[0]:
            what = f"default {OUTCOME.get(default[0], default[0])}, verified {OUTCOME.get(verified[0], verified[0])}"
            total[what] += 1
    return total, total["with lines: MISSING IN THE INPUT"]


def compare_versions(results):
    total, bad = collections.Counter(), 0
    for name, before, now in results:
        if before is None:
            total["skipped, needs a proc macro of the test suite"] += 1
            continue
        total["compilations"] += 1
        total[f"  {OUTCOME.get(now[0], now[0])}"] += 1
        if (before[0], SOURCE.sub(b"", before[1])) != (now[0], SOURCE.sub(b"", now[1])):
            bad += 1
            print(f"DIFFERENT: {name}: {OUTCOME.get(before[0], before[0])}, now {OUTCOME.get(now[0], now[0])}")
    return total, bad


def compare_outputs(results):
    total, bad = collections.Counter(), 0
    for name, default, official, repaired, verified, alpha in results:
        if official is None:
            total["skipped, needs a proc macro of the test suite"] += 1
            continue
        if repaired[0] is None:
            total["official engine out of time"] += 1
            print(f"official engine out of time: {name} (verified: {OUTCOME[verified[0]]})")
        elif repaired[0] == 1 and verified[0] == alpha[0] == 0:
            total["accepted because `next` accepts it"] += 1
            print(f"accepted because `next` accepts it: {name}")
        elif repaired != verified:
            bad += 1
            print(f"DIFFERENT: {name}: {OUTCOME[repaired[0]]}, verified: {OUTCOME[verified[0]]}")
        else:
            total["same output with both engines"] += 1
            borrow = BORROW_ERROR.search(verified[1].decode(errors="replace"))
            total[f"  {OUTCOME[verified[0]]}{' with borrow errors' if verified[0] == 1 and borrow else ''}"] += 1
        if None not in (official[0], verified[0]) and official[0] != verified[0]:
            total["changed by the repairs"] += 1
            print(f"changed by the repairs: {name}: official {OUTCOME[official[0]]}, now {OUTCOME[verified[0]]}")
        if default[0] != verified[0]:
            what = f"default {OUTCOME[default[0]]}, verified {OUTCOME[verified[0]]}"
            total[what] += 1
            print(f"{what}: {name}")
    return total, bad


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkout", type=pathlib.Path)
    parser.add_argument("bin", type=pathlib.Path)
    parser.add_argument("--lines", action="store_true")
    parser.add_argument("--before", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    os.nice(10)
    root, bin = args.checkout.resolve() / "tests" / "ui", args.bin.resolve()
    os.environ["PATH"] = f"{bin}:{os.environ['PATH']}"  # corpus/ui.py compiles the aux crates with `rustc`
    tests = sorted(p for p in root.rglob("*.rs") if "auxiliary" not in p.parts)
    compilers, compare = (BY_LINE, compare_lines) if args.lines else (COMPILERS, compare_outputs)
    if args.before:
        compilers, compare = [(args.before.resolve(), [LEGACY], None), ("vp-rustc", [LEGACY], None)], compare_versions
    run = functools.partial(run_test, bin=bin, timeout=args.timeout, compilers=compilers)
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        answers = zip(tests, pool.map(run, tests))
        results = ((f"{test.relative_to(root)}{revision}", *rest) for test, found in answers for revision, *rest in found)
        total, bad = compare(results)
    for what, count in total.items():
        print(f"{count:6} {what}")
    print(f"{bad:6} {'MISSING IN THE INPUT' if args.lines else 'DIFFERENT'}")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
