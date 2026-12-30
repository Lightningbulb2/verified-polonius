"""Reads the profiles that in-rustc.sh collects (rustc -Zself-profile, format version 9)."""

import collections
import pathlib
import re
import struct
import sys

FIRST_PLAIN_ID = 100_000_003  # from here on, a string id is a position in the string table


def recorded(path):
    """What rustc has recorded in one compilation: its name, the thread, and when it began and ended."""
    d = path.read_bytes()
    assert d[:4] == b"MMPD" and struct.unpack_from("<I", d, 4)[0] == 9, f"{path}: unknown format"
    stream, i = collections.defaultdict(bytearray), 8
    while i < len(d):
        kind, size = struct.unpack_from("<BI", d, i)
        stream[kind] += d[i + 5 : i + 5 + size]
        i += 5 + size
    events, strings, index = stream[0], stream[1], stream[2]
    at = {i: a for i, a in struct.iter_unpack("<QQ", index[8:])}

    def name(i):
        a = at.get(i, i - FIRST_PLAIN_ID)
        return bytes(strings[a : strings.index(b"\xff", a)]).decode(errors="replace") if a >= 0 else ""

    names = {}
    for _, what, thread, lo1, lo2, hi in struct.iter_unpack("<QQIIII", events[8:]):
        if what not in names:
            names[what] = name(what)
        yield names[what], thread, (lo1 | (hi >> 16) << 32) / 1e9, (lo2 | (hi & 0xFFFF) << 32) / 1e9


def activities(path):
    """Seconds spent in each generic activity of one compilation."""
    out = collections.Counter()
    for what, _, start, end in recorded(path):
        out[what] += end - start
    return out


def own_work(path):
    """Seconds spent in borrow checking itself. The query `mir_promoted`, which it asks for, builds the
    function's MIR first; every borrow checker needs that."""
    out, stack = collections.Counter(), []
    queries = (it for it in recorded(path) if it[0] in ("mir_borrowck", "mir_promoted"))
    for what, thread, start, end in sorted(queries, key=lambda it: (it[1], it[2], -it[3])):
        while stack and (stack[-1][1] != thread or stack[-1][2] <= start):
            stack.pop()
        out[what] += end - start
        if stack:
            out[stack[-1][0]] -= end - start
        stack.append((what, thread, end))
    return out["mir_borrowck"]


work = pathlib.Path(sys.argv[1])
modes = ["default", "next", "legacy", "verified"]
if (work / "other").exists():
    modes.append("other")
rows = collections.defaultdict(collections.Counter)
for mode in modes:
    for path in (work / mode).glob("*.mm_profdata"):
        crate = re.sub(r"-\d+$", "", path.stem)
        seconds = activities(path)
        rows[crate][mode] += seconds["MIR_borrow_checking"]
        # The quick check together with writing its outlines, and the exact checker or the official engine.
        rows[crate][mode + " engine"] += seconds["polonius_quick_check"] + seconds["polonius_analysis"]

columns = {"default": "default", "next": "`next`", "legacy": "`legacy`", "legacy engine": "of that the engine",
           "verified": "`vp-rustc`", "verified engine": "of that the checker", "other": "the other compiler"}
columns = {c: title for c, title in columns.items() if c.split()[0] in modes}
print("| crate |" + "".join(f" {title} |" for title in columns.values()))
print("|---" * (len(columns) + 1) + "|")
total = collections.Counter()
for r in rows.values():
    total.update(r)
for crate, r in sorted(rows.items(), key=lambda kv: -kv[1]["legacy"]):
    if r["legacy"] >= 0.05:
        print(f"| {crate} |" + "".join(f" {r[c]:.2f} s |" for c in columns))
print("| all together |" + "".join(f" {total[c]:.2f} s |" for c in columns))
own = {mode: sum(map(own_work, (work / "own" / mode).glob("*.mm_profdata"))) for mode in modes}
print("| without building the MIR |" + "".join(f" {own[c]:.2f} s |" if c in own else " |" for c in columns))
