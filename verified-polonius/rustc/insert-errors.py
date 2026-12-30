"""The comparison for insert-errors.sh, which writes down in <work>/calls how each library was compiled."""

import argparse
import collections
import concurrent.futures
import functools
import importlib
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
compare = importlib.import_module("compare-ui")

# `&mut x` can be wrong for other reasons, too: x has been moved, or is not `mut`. That says nothing about borrows,
# and must not hide that such an error is missing in the same line.
STILL_BORROWED = re.compile(r"^error(\[E0(499|50[0-6]|51[05]|521|597|626|71[236])\]|: lifetime may not)", re.M)
# There are more kinds of errors about lifetimes.
WRONG_LIFETIME = re.compile(r"^error(\[E0(309|31[01]|499|50[0-6]|51[05]|521|597|621|626|700|71[236])\]|: lifetime may not)", re.M)
# These can stop the compiler before it checks borrows.
OTHER_ERROR = re.compile(rf"^error(?!\[E0(309|31[01]|621|700)\]|{compare.BORROW_ERROR.pattern.removeprefix('^error')})", re.M)
TOKEN = re.compile(r"""
    //[^\n]* | /\*.*?\*/ | \s+                                          # nothing
  | [bc]?r(\#*)".*?"\1 | [bc]?"(?:[^"\\]|\\.)*"                         # strings
  | b?'(?:[^'\\\n]|\\(?:u\{[^}]*\}|x..|.))' | '\w+                      # characters and lifetimes
  | \w+ | :: | -> | => | .""", re.S | re.X)
NAME = re.compile(r"(?!(?:self|mut|ref|box|true|false|_)$)[a-z_]\w*$")
LIFETIME = re.compile(r"'[a-z_]\w*$")
# What `insert_borrows` adds for each kind.
BORROWS = {"borrows": " let _ = &mut {};", "ends": " let _: &'static _ = &{};"}


class Bracket:
    """An open bracket. `names`: the variables declared in it, if this is code. A function starts anew."""

    def __init__(self, names=None, function=False, macro=False):
        self.names, self.function, self.macro, self.new = names, function, macro, None


def insert_borrows(text, chance, share, not_in, borrow):
    """Adds `borrow` after some statements, for a variable that is visible there. No line is added, so the numbers
    of all lines stay the same. Knows just enough of Rust: what it gets wrong, `not_in` leaves out the next time."""
    tokens = [m for m in TOKEN.finditer(text) if not m[0].isspace() and not m[0].startswith(("//", "/*"))]
    word = [token[0] for token in tokens] + [""] * 3
    open_, header, depth, places = [], None, 0, []
    for i, token in enumerate(tokens):
        now, before = word[i], word[i - 1] if i else ""
        top = open_[-1] if open_ else Bracket()
        if header is not None:  # between `fn` and the body
            depth += (now in "([") - (now in ")]")
            if depth == 1 and before in ("(", ",", "mut") and word[i + 1] == ":" and NAME.match(now):
                header.append(now)
            elif depth == 1 and now == "self" and before in ("(", "mut"):
                header.append(now)
            elif depth == 0 and now in ("{", ";"):
                if now == "{":
                    open_.append(Bracket(None if top.macro else header, function=True, macro=top.macro))
                header = None
        elif now == "fn" and NAME.match(word[i + 1]):
            header, depth = [], 0
        elif now in ("(", "[", "{"):
            macro = top.macro or before == "!" or (i > 1 and word[i - 2] == "!" and NAME.match(before) is not None)
            code = now == "{" and not macro and any(it.names is not None for it in open_)
            open_.append(Bracket([] if code else None, macro=macro))
        elif now in (")", "]", "}"):
            open_ = open_[:-1]
        elif top.names is not None and now == "let":
            name, after = (word[i + 2], word[i + 3]) if word[i + 1] == "mut" else (word[i + 1], word[i + 2])
            top.new = name if NAME.match(name) and after in (":", "=") else None
        elif top.names is not None and now == ";":
            if top.new:
                top.names.append(top.new)
                top.new = None
            visible = []
            for it in reversed(open_):
                visible += it.names or []
                if it.function:
                    break
            if visible and chance.random() < share:
                name = chance.choice(visible)
                if text.count("\n", 0, token.end()) + 1 not in not_in:
                    places.append((token.end(), borrow.format(name)))
    result, at = [], 0
    for place, added in places:
        result += [text[at:place], added]
        at = place
    return "".join(result) + text[at:], len(places)


def exchange_lifetimes(text, chance, share, not_in):
    """In a share of all signatures, puts one or two other lifetimes into the parameters or the result: some that are
    declared there, or `'static`. No line is added."""
    tokens = [m for m in TOKEN.finditer(text) if not m[0].isspace() and not m[0].startswith(("//", "/*"))]
    word = [token[0] for token in tokens] + [""] * 3
    open_, of_impl, places, i = [set()], set(), [], 0  # open_: the lifetimes declared for each open `{`

    def declared(i):
        """The lifetimes declared in the `<...>` that starts at i, and where it ends."""
        depth, names = 0, set()
        while i < len(tokens):
            depth += (word[i] == "<") - (word[i] == ">")
            if depth == 0:
                return names, i + 1
            if depth == 1 and LIFETIME.match(word[i]) and word[i - 1] in ("<", ","):
                names.add(word[i])
            i += 1
        return names, i

    while i < len(tokens):
        now, i = word[i], i + 1
        if now == "impl" and word[i] == "<" and (i == 1 or word[i - 2] in ("}", "]", ";", "{", "unsafe", "default")):
            of_impl, i = declared(i)
        elif now == "fn" and NAME.match(word[i]):
            names, i = declared(i + 1) if word[i + 1] == "<" else (set(), i + 1)
            visible = sorted(names.union(*open_)) + ["'static"]
            chosen, depth, spots = chance.random() < share and len(visible) > 1, 0, []
            while i < len(tokens) and not (depth == 0 and word[i] in ("{", ";")):
                now, before = word[i], word[max(0, i - 8):i]
                depth += (now in ("(", "[")) - (now in (")", "]"))
                if LIFETIME.match(now) and now != "'_" and word[i + 1] != ":" and "for" not in before[-6:]:
                    spots.append((tokens[i].start(), tokens[i].end(), now))
                elif now == "&" and word[i + 1][:1] not in ("'", "&") and not re.search("[Ff]n", " ".join(before)):
                    spots.append((tokens[i].end(), tokens[i].end(), ""))
                i += 1
            if chosen and spots:
                for start, end, old in chance.sample(spots, min(len(spots), chance.choice([1, 1, 2]))):
                    new = chance.choice([name for name in visible if name != old])
                    if text.count("\n", 0, start) + 1 not in not_in:
                        places.append((start, end, new if old else new + " "))
            of_impl = set()
        elif now == "{":
            open_.append(of_impl)
            of_impl = set()
        elif now == "}" and len(open_) > 1:
            open_.pop()
        elif now == ";":
            of_impl = set()
    result, at = [], 0
    for start, end, new in sorted(places):
        result += [text[at:start], new]
        at = end
    return "".join(result) + text[at:], len(places)


def functions(text):
    """The first and the last line of each function, the innermost ones last."""
    tokens = [m for m in TOKEN.finditer(text) if not m[0].isspace() and not m[0].startswith(("//", "/*"))]
    found, open_, header, depth = [], [], None, 0
    for token, after in zip(tokens, tokens[1:] + [None]):
        now = token[0]
        if now == "fn" and after and NAME.match(after[0]):
            header, depth = text.count("\n", 0, token.start()) + 1, 0
        elif header and depth == 0 and now == ";":
            header = None
        elif now == "{" and depth == 0:
            open_.append(header)
            header = None
        elif now == "}" and open_:
            first = open_.pop()
            if first:
                found.append((first, text.count("\n", 0, token.start()) + 1))
        elif header:
            depth += (now in ("(", "[")) - (now in (")", "]"))
    return sorted(found)


def rejected(output, cwd, kind):
    """The lines with errors of this kind, and where the functions begin that have one."""
    lines = compare.error_lines(output, kind)
    found = {}
    for file, _ in lines:
        if file not in found and pathlib.Path(cwd, file).exists():
            found[file] = functions(pathlib.Path(cwd, file).read_text(errors="surrogateescape"))
    around = lambda file, line: [first for first, last in found.get(file, []) if first <= line <= last]
    return {"lines": lines, "functions": {(file, max(around(file, line), default=line)) for file, line in lines}}


def compile_with(compiler, call, env, cwd):
    env = {**env, "PATH": os.environ["PATH"], "RUSTC_ICE": "0", "RUST_BACKTRACE": "0"}
    try:
        done = subprocess.run([str(compiler), *call], cwd=cwd, env=env, timeout=300, stdin=subprocess.DEVNULL,
                              capture_output=True)
    except subprocess.TimeoutExpired:
        return None, b""
    return done.returncode, done.stderr


def try_package(recorded, compilers, work, change, share, seed):
    """Returns the package, how much was changed, and for each compiler how it ended, what it rejects, and what it
    printed."""
    cwd, *args = recorded.read_bytes().decode().split("\0")[:-1]
    env = dict(it.split("=", 1) for it in recorded.with_suffix(".env").read_bytes().decode().split("\0")[:-1])
    package = pathlib.Path(env.get("CARGO_MANIFEST_DIR", ""))
    if "/registry/src/" not in str(package):
        return None  # not a package from crates.io, or only a question about the compiler
    with tempfile.TemporaryDirectory(dir=work / "copies") as parent:
        copy = pathlib.Path(parent) / package.name
        shutil.copytree(package, copy)
        call, skip = [], False
        for arg in args:
            if not skip and not arg.startswith(("--error-format", "--json", "--emit", "--diagnostic-width")) and arg != "--out-dir":
                call.append(arg.replace(str(package), str(copy)))
            skip = arg == "--out-dir"
        call += ["--out-dir", parent, "--emit=metadata", "--error-format=json", "--cap-lints=allow"]
        env = {key: value.replace(str(package), str(copy)) for key, value in env.items()}
        cwd = cwd.replace(str(package), str(copy))
        sources = {path: path.read_text(errors="surrogateescape") for path in copy.rglob("*.rs")}
        not_in = collections.defaultdict(set)
        for _ in range(4):
            changed = 0
            for path, text in sources.items():
                chance = random.Random(f"{seed} {package.name} {path.relative_to(copy)}")
                text, count = change(text, chance, share, not_in[path])
                path.write_text(text, errors="surrogateescape")
                changed += count
            if not changed:
                return None
            first = compile_with(compilers[0], call, env, cwd)
            others = {(pathlib.Path(os.path.normpath(os.path.join(cwd, file))), line)
                      for file, line in compare.error_lines(first[1], OTHER_ERROR)}
            others = {(path, line) for path, line in others if path in sources and line not in not_in[path]}
            if not others:
                break
            for path, line in others:
                not_in[path].add(line)
        second = compile_with(compilers[1], call, env, cwd)
        kind = WRONG_LIFETIME if change is exchange_lifetimes else STILL_BORROWED
        answers = [(status, rejected(output, cwd, kind),
                    compare.said(output.replace(parent.encode(), b""))) for status, output in (first, second)]
        return package.name, changed, *answers


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("bin", type=pathlib.Path)
    parser.add_argument("work", type=pathlib.Path)
    parser.add_argument("--kind", choices=[*BORROWS, "lifetimes"], default="borrows")
    parser.add_argument("--share", type=float, default=0.5)
    parser.add_argument("--seed", default="1")
    parser.add_argument("--before", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    args = parser.parse_args()
    os.nice(10)
    compilers = [args.before or args.bin / "rustc", args.bin / "vp-rustc"]
    first = "the other vp-rustc" if args.before else "rustc"
    # Several lines of a function can be to blame for a wrong lifetime, and rustc does not name all.
    change, compared, added = exchange_lifetimes, ["functions"], "lifetimes exchanged"
    if args.kind in BORROWS:
        change, compared, added = (functools.partial(insert_borrows, borrow=BORROWS[args.kind]), ["functions", "lines"],
                                   "borrows added")
    calls = sorted((args.work / "calls").glob("*.args"), key=lambda path: path.read_bytes())
    total = collections.Counter()
    run = functools.partial(try_package, compilers=compilers, work=args.work, change=change, share=args.share,
                            seed=args.seed)
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        for result in filter(None, pool.map(run, calls)):
            package, changed, (status, wrong, said), (verified, found, says) = result
            total["libraries"] += 1
            total[added] += changed
            if args.before and (status, said) != (verified, says):
                total["libraries for which something else is printed"] += 1
                print(f"something else is printed: {package}")
            if not {status, verified} <= {0, 1}:
                total["crash or out of time"] += 1
                print(f"crash or out of time: {package}: {first} {status}, vp-rustc {verified}")
                continue
            for places in compared:
                total[f"{places} with wrong borrows or lifetimes, says {first}"] += len(wrong[places])
                for what, which in ((f"only {first} rejects", wrong[places] - found[places]),
                                    ("only vp-rustc rejects", found[places] - wrong[places])):
                    total[f"{places} that {what}"] += len(which)
                    for file, line in sorted(which):
                        print(f"{places[:-1]} that {what}: {package}: {file.split(package + '/')[-1]}:{line}")
    for what, count in total.items():
        print(f"{count:7} {what}")


if __name__ == "__main__":
    main()
