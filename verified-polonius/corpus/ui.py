"""Dumps the borrow-check facts of rustc's own UI tests.

usage: python3 -I ui.py <rust checkout> <output dir> [--jobs N] [--timeout SECONDS]

Every test below tests/ui is compiled (metadata only; nothing is linked or run) once per revision
and mode:

  nll      -Znll-facts
  legacy   -Znll-facts -Zpolonius=legacy

honouring the `edition`, `compile-flags`, `revisions`, `aux-build` and `aux-crate` headers. Most
tests are meant to fail; rustc dumps the facts before it reports borrow errors, so that is fine.

The dump of one function goes to <output dir>/ui/<test>/<revision.mode>/<function>. The modes and
revisions of a test mostly give the same facts, so a dump that is byte for byte the same as an
earlier one of the same function in the same test is deleted. <output dir>/summary.json counts what
happened to every compilation.
"""

import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import resource
import shutil
import subprocess

HEADER = re.compile(r"^//@ *(?:\[([^\]]*)\])? *([a-z-]+) *:? *(.*?) *$")
MODES = {"nll": [], "legacy": ["-Zpolonius=legacy"]}
MEMORY = 16 << 30


def headers(path):
    """All `//@ [revision] name: value` lines as (revisions or None, name, value)."""
    found = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        match = HEADER.match(line)
        if match:
            revisions = match[1] and [r.strip() for r in match[1].split(",")]
            found.append((revisions, match[2], match[3]))
    return found


def split_flags(value):
    """Only '...' keeps spaces together, as in rustc's own test runner."""
    return [flag for i, part in enumerate(value.split("'")) for flag in ([part] if i % 2 else part.split())]


def edition(value):
    """`2021`, or the lower end of a range such as `2015..2021`."""
    return value.split("..")[0].strip()


def rustc(args, cwd, timeout):
    """Runs rustc and returns "ok", "errors", "ICE" or "timeout"."""
    env = {"PATH": os.environ["PATH"], "RUSTC_BOOTSTRAP": "1", "RUSTC_ICE": "0"}

    def limits():
        os.nice(10)
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    try:
        done = subprocess.run(["rustc", *args], cwd=cwd, env=env, timeout=timeout,
                              stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL, preexec_fn=limits)
    except subprocess.TimeoutExpired:
        return "timeout"
    return {0: "ok", 1: "errors"}.get(done.returncode, "ICE")


def build_aux(test, wanted, work, timeout):
    """Compiles the auxiliary crates a test names. Returns extra flags, or None if it cannot be
    done without running a proc macro that belongs to the test suite."""
    flags = ["-L", str(work)]
    for name, value in wanted:
        extern, _, file = value.rpartition("=") if name == "aux-crate" else ("", "", value)
        source = test.parent / "auxiliary" / file
        if not source.is_file() or "proc_macro" in source.read_text(errors="replace"):
            return None
        args = [str(source), "--emit=metadata", "--crate-type=lib", "--cap-lints=allow",
                "--out-dir", str(work)]
        for _, name, value in headers(source):
            if name == "edition":
                args += ["--edition", edition(value)]
        rustc(args, work, timeout)
        if extern:
            extern = extern.split(":")[-1]
            flags += ["--extern", f"{extern}={work}/lib{pathlib.Path(file).stem.replace('-', '_')}.rmeta"]
    return flags


def fingerprint(function):
    digest = hashlib.sha256()
    for file in sorted(function.iterdir()):
        digest.update(file.name.encode() + b"\0" + file.read_bytes() + b"\0")
    return digest.digest()


def run_test(test, root, out, timeout):
    """Compiles one test in every revision and mode. Returns the outcomes and dump counts."""
    counts = collections.Counter()
    name = test.relative_to(root / "tests" / "ui").with_suffix("")
    found = headers(test)
    revisions = [None]
    for _, key, value in found:
        if key == "revisions":
            revisions = value.split()
    seen = set()
    for revision in revisions:
        mine = [(key, value) for only, key, value in found if only is None or revision in only]
        if any(key == "proc-macro" for key, _ in mine):
            counts["skipped: needs a test proc macro"] += len(MODES)
            continue
        work = out / "work" / "-".join([*name.parts, revision or ""])
        work.mkdir(parents=True)
        flags = ["--emit=metadata", "-Znll-facts", "-Awarnings"]
        flags += ["--out-dir", str(work)]
        if revision:
            flags += ["--cfg", revision]
        for key, value in mine:
            if key == "edition":
                flags += ["--edition", edition(value)]
            elif key == "compile-flags":
                flags += split_flags(value)
        aux = [(key, value) for key, value in mine if key in ("aux-build", "aux-crate")]
        aux_flags = build_aux(test, aux, work, timeout) if aux else []
        if aux_flags is None:
            counts["skipped: needs a test proc macro"] += len(MODES)
            shutil.rmtree(work)
            continue
        for mode, mode_flags in MODES.items():
            variant = f"{revision}.{mode}" if revision else mode
            facts = out / "ui" / name / variant
            facts.mkdir(parents=True)
            outcome = rustc([str(test), *flags, *aux_flags, *mode_flags, f"-Znll-facts-dir={facts}"],
                            work, timeout)
            counts[f"{mode}: {outcome}"] += 1
            for function in sorted(facts.iterdir()):
                key = (function.name, fingerprint(function))
                if key in seen:
                    shutil.rmtree(function)
                    counts["function dumps: duplicate"] += 1
                else:
                    seen.add(key)
                    counts[f"function dumps: new from {mode}"] += 1
        shutil.rmtree(work)
    return str(name), counts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkout", type=pathlib.Path)
    parser.add_argument("output", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args()
    root, out = args.checkout.resolve(), args.output.resolve()
    tests = sorted(p for p in (root / "tests" / "ui").rglob("*.rs") if "auxiliary" not in p.parts)
    total = collections.Counter({"test files": len(tests)})
    trouble = {}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(run_test, test, root, out, args.timeout) for test in tests]
        for job in jobs:
            name, counts = job.result()
            total += counts
            bad = [key for key in counts if "ICE" in key or "timeout" in key or "skipped" in key]
            if bad:
                trouble[name] = sorted(bad)
    summary = {"totals": dict(sorted(total.items())), "tests with trouble": trouble}
    (out / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary["totals"], indent=1))


if __name__ == "__main__":
    main()
