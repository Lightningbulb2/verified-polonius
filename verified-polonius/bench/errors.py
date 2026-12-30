"""The evaluation for errors.sh, which counts in <counts> the instructions of both compilers for each library."""

import pathlib
import statistics
import sys


def instructions(path):
    return int(next(line for line in path.read_text().splitlines() if "instructions" in line).split(";")[0]) / 1e9


def main():
    counts = pathlib.Path(sys.argv[1])
    libraries = {}
    # The errors that stop the compiler before it checks borrows are taken out again, so only the last attempt counts.
    for it in sorted(counts.iterdir(), key=lambda it: (it / "name").stat().st_mtime_ns):
        libraries[(it / "call").read_text()] = it
    rows = []
    for it in libraries.values():
        rustc, ours = instructions(it / "rustc"), instructions(it / "vp-rustc")
        rows.append((ours / rustc, (it / "name").read_text().strip(), rustc, ours))
    rows.sort(reverse=True)
    factors = [row[0] for row in rows]
    rustc, ours = sum(row[2] for row in rows), sum(row[3] for row in rows)
    print(f"{len(rows):,} libraries with errors")
    print(f"all together, in billions of instructions: rustc {rustc:.1f}, vp-rustc {ours:.1f} ({ours / rustc:.4f})")
    print(f"vp-rustc / rustc: smallest {factors[-1]:.4f}, median {statistics.median(factors):.4f}, "
          f"largest {factors[0]:.4f}")
    for limit in (1, 1.1, 1.5, 2):
        print(f"{sum(factor > limit for factor in factors):6,} of the libraries need more than {limit} times the work")
    print("\nThe largest factors, and the billions of instructions of rustc and of vp-rustc:")
    for factor, name, rustc, ours in rows[:40]:
        print(f"{factor:8.4f}  {name:36} {rustc:8.2f} {ours:8.2f}")


main()
