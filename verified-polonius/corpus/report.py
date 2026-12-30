"""Prints the tables of BASELINE.md from the files written by baseline.sh.

usage: python3 -I report.py <runs dir> <corpus>...

Reads <runs dir>/<corpus>.<algo>.csv and .res for naive, opt, hybrid and li, and
<runs dir>/<corpus>.phases.csv, as written by the harness's `official` binary.
"""

import collections
import csv
import pathlib
import sys

ALGOS = ["naive", "opt", "hybrid", "li"]
BUCKETS = [0, 100, 1_000, 10_000, 100_000, 1_000_000, None]
SIZES = ["points", "origins", "loans", "vars", "paths", "tuples"]


def percentile(ordered, p):
    """Nearest-rank percentile of an ascending list."""
    rank = max(1, -(-p * len(ordered) // 100))
    return ordered[int(rank) - 1]


def seconds(ns):
    s = ns / 1e9
    return f"{s:.1f} s" if s >= 100 else f"{s:.2f} s" if s >= 1 else f"{s * 1e3:.2f} ms"


def share(part, whole):
    return f"{100 * part / whole:.1f}%" if whole else "-"


def table(header, rows):
    print("| " + " | ".join(header) + " |")
    print("|" + "|".join([" --- "] + [" ---: "] * (len(header) - 1)) + "|")
    for row in rows:
        print("| " + " | ".join(str(cell) for cell in row) + " |")
    print()


def load_times(path):
    """The CSV's rows with integer sizes; `ns` is None for skipped functions."""
    rows = []
    with open(path, newline="") as file:
        for row in csv.DictReader(file):
            for size in SIZES:
                row[size] = int(row[size])
            row["skipped"] = None if row["ns"].isdigit() else row["ns"]
            row["ns"] = int(row["ns"]) if row["ns"].isdigit() else None
            rows.append(row)
    return rows


def load_results(path):
    """For every function: None if skipped, else the set of its error kinds (E, S, M)."""
    kinds = []
    with open(path) as file:
        for line in file:
            if line.startswith("F "):
                kinds.append(set())
            elif line.startswith("X "):
                kinds[-1] = None
            else:
                kinds[-1].add(line[0])
    return kinds


def bucket_of(tuples):
    return max(i for i, low in enumerate(BUCKETS[:-1]) if tuples >= low)


def bucket_name(i):
    low, high = BUCKETS[i], BUCKETS[i + 1]
    return f"{low:,} – {high - 1:,}" if high else f"{low:,} or more"


def report(runs, corpus):
    times = {a: load_times(runs / f"{corpus}.{a}.csv") for a in ALGOS}
    results = {a: load_results(runs / f"{corpus}.{a}.res") for a in ALGOS}
    hybrid = times["hybrid"]
    functions = len(hybrid)
    print(f"### `{corpus}.vpb`\n")
    print(f"{functions:,} functions, {sum(r['tuples'] for r in hybrid):,} facts.\n")

    rows = []
    for size in SIZES:
        ordered = sorted(r[size] for r in hybrid)
        cells = [f"{percentile(ordered, p):,}" for p in (50, 90, 99, 99.9, 100)]
        rows.append([size, f"{sum(ordered) / functions:,.1f}", *cells])
    table(["per function", "mean", "p50", "p90", "p99", "p99.9", "max"], rows)

    # Totals over the functions that every variant finished, so that the columns are comparable.
    common = [i for i in range(functions) if all(times[a][i]["ns"] is not None for a in ALGOS)]
    rows = []
    for a in ALGOS:
        done = [r["ns"] for r in times[a] if r["ns"] is not None]
        why = collections.Counter(r["skipped"] for r in times[a] if r["skipped"])
        errors = collections.Counter(kind for kinds in results[a] if kinds for kind in kinds)
        rows.append([
            a,
            seconds(sum(done)),
            seconds(sum(times[a][i]["ns"] for i in common)),
            f"{percentile(sorted(done), 50) / 1e3:.1f} µs",
            seconds(max(done)),
            ", ".join(f"{n} {reason}" for reason, n in sorted(why.items())) or "0",
            *(errors[kind] for kind in "ESM"),
        ])
    table(["variant", "total time", f"same {len(common):,} functions", "median", "slowest", "skipped",
           "with E", "with S", "with M"], rows)

    ranked = sorted((r["ns"] for r in hybrid if r["ns"] is not None), reverse=True)
    total = sum(ranked)
    top = [(f"slowest {name}", max(1, n)) for name, n in
           [("10 functions", 10), ("0.1%", len(ranked) // 1000), ("1%", len(ranked) // 100),
            ("10%", len(ranked) // 10)]]
    print("Hybrid, concentration: " + ", ".join(
        f"{name} take {share(sum(ranked[:n]), total)}" for name, n in top) + " of the time.\n")

    rows = []
    for i in range(len(BUCKETS) - 1):
        here = [r for r in hybrid if bucket_of(r["tuples"]) == i]
        done = sorted(r["ns"] for r in here if r["ns"] is not None)
        if not here:
            continue
        rows.append([
            bucket_name(i), f"{len(here):,}", share(len(here), functions), seconds(sum(done)),
            share(sum(done), total), f"{percentile(done, 50) / 1e3:,.1f} µs" if done else "-",
            seconds(done[-1]) if done else "-", len(here) - len(done),
        ])
    table(["facts per function (hybrid)", "functions", "share", "time", "share of time", "median",
           "slowest", "skipped"], rows)

    li = [kinds for kinds in results["li"] if kinds is not None]
    passed = sum(1 for kinds in li if not kinds & {"E", "S"})
    print(f"Location-insensitive pre-pass: {passed:,} of {len(li):,} functions "
          f"({share(passed, len(li))}) have no potential error, so the hybrid stops there.\n")

    with open(runs / f"{corpus}.phases.csv", newline="") as file:
        phases = [r for r in csv.DictReader(file) if r["total_ns"].isdigit()]
    names = {"init_ns": "initialization", "liveness_ns": "liveness", "li_ns": "borrowck: pre-pass",
             "borrowck_ns": "borrowck: DatafrogOpt", "other_ns": "other (copying and indexing inputs)"}
    whole = sum(int(r["total_ns"]) for r in phases)
    rows = []
    for key, name in names.items():
        part = sum(int(r[key]) for r in phases)
        shares = sorted(int(r[key]) / int(r["total_ns"]) for r in phases)
        rows.append([name, seconds(part), share(part, whole), f"{100 * percentile(shares, 50):.1f}%"])
    table(["hybrid phase", "time", "share of total", "median share per function"], rows)

    slowest = sorted((r for r in hybrid if r["ns"] is not None), key=lambda r: -r["ns"])[:10]
    table(["slowest functions (hybrid)", "index", "facts", "points", "origins", "loans", "time"],
          [[f"`{r['name']}`", r["index"], f"{r['tuples']:,}", f"{r['points']:,}",
            f"{r['origins']:,}", f"{r['loans']:,}", seconds(r["ns"])] for r in slowest])
    skipped = [(a, r) for a in ALGOS for r in times[a] if r["skipped"]]
    if skipped:
        table(["skipped", "variant", "reason", "index", "facts", "points", "origins"],
              [[f"`{r['name']}`", a, r["skipped"], r["index"], f"{r['tuples']:,}", f"{r['points']:,}",
                f"{r['origins']:,}"] for a, r in skipped[:40]])


def main():
    runs = pathlib.Path(sys.argv[1])
    for corpus in sys.argv[2:]:
        report(runs, corpus)


if __name__ == "__main__":
    main()
