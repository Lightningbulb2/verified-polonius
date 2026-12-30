"""Summarises the CSV files that bench/run.sh collects with `vpbench --times`.

usage: python3 -I summary.py TITLE FOLDER [TITLE FOLDER]..
       python3 -I summary.py --slower FOLDER

Prints a line of the table for each folder, about all the functions in it that both engines
checked. What else there is to know about them goes to stderr.

--slower lists the functions on which the official engine was faster: package, index,index,.."""

import collections
import csv
import pathlib
import sys


def read(folder):
    """Rows (package, index, name, ours, official or None, ours on the compact form), times in ns."""
    for path in sorted(pathlib.Path(folder).glob("*.csv")):
        with open(path, newline="") as f:
            for r in csv.DictReader(f):
                official = int(r["official_ns"]) if r["official_ns"] else None
                ours, compact = int(r["ours_ns"]), int(r["compact_ns"])
                yield path.stem.rpartition("-")[0], int(r["index"]), r["name"], ours, official, compact


def show(ns):
    s = ns / 1e9
    return f"{s:,.0f} s" if s >= 100 else f"{s:.1f} s" if s >= 1 else f"{s * 1e3:.0f} ms"


def at(sorted_values, percent):
    return sorted_values[min(len(sorted_values) - 1, int(len(sorted_values) * percent / 100))]


def slower(rows):
    return [r for r in rows if r[4] is not None and r[4] < max(r[3], r[5])]


if sys.argv[1] == "--slower":
    indices = collections.defaultdict(list)
    for package, index, *_ in slower(read(sys.argv[2])):
        indices[package].append(str(index))
    for package, some in indices.items():
        print(package, ",".join(some))
    sys.exit()

print("| functions of | count | official | verified, same facts | | median function | slowest 1% below "
      "| verified, compact facts | |")
print("|---|---|---|---|---|---|---|---|---|")
for title, folder in zip(sys.argv[1::2], sys.argv[2::2], strict=True):
    rows = list(read(folder))
    both = [r for r in rows if r[4] is not None]
    ours, official, compact = (sum(r[i] for r in both) for i in (3, 4, 5))
    ratios = sorted(r[4] / r[3] for r in both)
    print(f"| {title} | {len(both):,} | {show(official)} | {show(ours)} | **{official / ours:,.0f}×** "
          f"| {at(ratios, 50):.1f}× | {at(ratios, 1):.1f}× | {show(compact)} | **{official / compact:,.0f}×** |",
          flush=True)
    alone = [r for r in rows if r[4] is None]
    if alone:
        text = [f"{show(sum(r[i] for r in alone))}, the slowest {show(max(r[i] for r in alone))}" for i in (3, 5)]
        print(f"{title}: {len(alone)} more function{"s" * (len(alone) != 1)}, which the official engine does not finish, took this "
              f"checker {text[0]}; in the compact form {text[1]}", file=sys.stderr)
    again = list(read(pathlib.Path(folder) / "again"))
    still = sorted(slower(again), key=lambda r: r[4] / r[3])
    print(f"{title}: the official engine was faster on {len(slower(rows))} functions, and still on {len(still)} "
          f"of them when measured again", file=sys.stderr)
    for package, index, name, mine, theirs, compact in still[:20]:
        print(f"  {theirs / 1e6:.3f} ms, this checker {mine / 1e6:.3f} ms, in the compact form "
              f"{compact / 1e6:.3f} ms: {name} (--only {index})", file=sys.stderr)
