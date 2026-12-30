"""Compiles the programs in tests/ and compares the errors to the `//~ ERROR` notes in them. Then it tests whether the
compiler finds libraries behind symbolic links (see realpath.rs).

usage: python3 -I test.py <toolchain>/bin/vp-rustc [FLAG...]

It works with any compiler: `<toolchain>/bin/rustc -Zpolonius=legacy` shows what the official input for
Polonius misses. Nothing is run.
"""

import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ENV = {**os.environ, "RUSTC_BOOTSTRAP": "1", "RUSTC_ICE": "0", "RUST_BACKTRACE": "0"}


def errors(file, compiler):
    """Returns the exit status and the line and text of each error, for a macro where it is called."""
    edition = re.search(r"^//@ edition: (\d+)", file.read_text(), re.M)[1]
    with tempfile.TemporaryDirectory() as out:
        done = subprocess.run([*compiler, str(file), "--edition", edition, "--emit=metadata", "--out-dir", out,
                               "--cap-lints=allow", "--error-format=json"], env=ENV, capture_output=True, text=True)
    found = []
    for message in map(json.loads, filter(lambda line: line.startswith("{"), done.stderr.splitlines())):
        for span in message["spans"]:
            if message["level"] == "error" and span["is_primary"]:
                while span["expansion"]:
                    span = span["expansion"]["span"]
                found.append((span["line_start"], message["message"]))
    return done.returncode, found


def finds_libraries(compiler):
    """Tests whether a library that can be reached in several ways is one, and another one with the same name is not."""
    with tempfile.TemporaryDirectory() as folder:
        def compile(program, out, *places):
            command = [*compiler, "-", f"--crate-name={out}", "--crate-type=lib", "--emit=metadata", "--edition=2021",
                       f"--out-dir={folder}/{out}", *(f"-L{folder}/{place}" for place in places)]
            return subprocess.run(command, env=ENV, input=program, capture_output=True, text=True)

        for place in "first", "second":
            compile(f"pub struct {place.title()};", "twice").check_returncode()
            os.rename(f"{folder}/twice", f"{folder}/{place}")
        os.symlink("first", f"{folder}/link")
        os.mkdir(f"{folder}/links")
        os.symlink("../link/libtwice.rmeta", f"{folder}/links/libtwice.rmeta")
        user = "extern crate twice; pub use twice::First;"
        same, other = compile(user, "same", "first", "link", "links"), compile(user, "other", "first", "second")
        return same.returncode == 0 and other.returncode == 1 and "error[E0464]" in other.stderr


failed = False
for file in sorted((pathlib.Path(__file__).resolve().parent / "tests").glob("*.rs")):
    notes = [(number, line.split("//~ ERROR ")[1]) for number, line in enumerate(file.read_text().splitlines(), 1)
             if "//~ ERROR " in line]
    status, found = errors(file, sys.argv[1:])
    missed = [note for note in notes if note not in found]
    extra = [error for error in found if error not in notes]
    good = not missed and not extra and status == (1 if notes else 0)
    failed |= not good
    crash = "" if status in (0, 1) else f", exit status {status}"
    print(f"{'ok  ' if good else 'FAIL'} {file.name}: {len(notes) - len(missed)} of {len(notes)} errors found{crash}")
    for what, errors_ in ("missed", missed), ("unexpected", extra):
        for line, message in errors_:
            print(f"       {what}: line {line}: {message}")
good = finds_libraries(sys.argv[1:])
print(f"{'ok  ' if good else 'FAIL'} libraries behind symbolic links")
sys.exit(failed or not good)
