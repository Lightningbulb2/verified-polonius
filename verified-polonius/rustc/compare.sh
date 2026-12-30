#!/usr/bin/env bash
# Compares the new, fast ways of vp-rustc with the old ones, for every function of many real packages.
#
#   rustc/compare.sh [mini|crates]       (default: mini, 1 minute; crates: 3 minutes and 5 GB in $VP_SCRATCH)
#
# 1. vp-rustc-compare (see compare.rs) checks each function in both ways, and crashes if they do not fit together.
# 2. `outlinetest`, whose answer is proved to be exact, finds out whether the outline that vp-rustc made of each
#    function is right. The proof of the quick check assumes that; it cannot be proved in Lean, as the outline
#    comes from Rust code.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
corpus=${1:-mini}
compiler=$("$here/build.sh" --compare)
(cd "$VP_ROOT/lean" && lake build --quiet outlinetest)
work=$(mktemp -d "$VP_SCRATCH/compare.XXXXXX"); trap 'rm -rf "$work"' EXIT
mkdir -p "$work"/{ws/src,dump}
: > "$work/ws/src/lib.rs"
cp "$here/../corpus/$corpus"/Cargo.* "$work/ws/"
cd "$work/ws"
cargo fetch --quiet --locked
echo "checks the packages in both ways"
VP_DUMP=$work/dump RUSTC=$compiler CARGO_TARGET_DIR=$work/target \
    cargo check --locked --offline --keep-going > "$work/log" 2>&1 || true
rm -rf "$work/target"
echo "$(grep -cE '^ +(Checking|Compiling) ' "$work/log") packages, failed:" \
    "$(sed -n 's/^error: could not compile `\([^`]*\)`.*/\1/p' "$work/log" | sort -u | xargs)"
if grep -A 1 "panicked at" "$work/log"; then echo "THE WAYS DIFFER"; exit 1; fi

echo "tests the outlines"
export tester=$VP_ROOT/lean/.lake/build/bin/outlinetest
one() { "$tester" "$1" "${1%.vpb}.vpo" > "${1%.vpb}.txt" 2>&1 || echo "FAILED: $1" >> "${1%.vpb}.txt"; }
export -f one
find "$work/dump" -name '*.vpb' -not -name '*.other.vpb' -printf '%s %p\n' | sort -rn | cut -d' ' -f2 |
    xargs -P "$(nproc)" -I{} bash -c 'one {}'
python3 -I - "$work/dump" <<'PY'
import collections, pathlib, re, struct, sys
dump, total, ok = pathlib.Path(sys.argv[1]), collections.Counter(), True
others = sum(struct.unpack("<II", f.open("rb").read(8))[1] for f in dump.glob("*.other.vpb"))
for file in dump.glob("*.txt"):
    for line in file.read_text().splitlines():
        if re.match("NOT DESCRIBED|ACCEPTED WITH ERRORS|FAILED|uncaught", line):
            ok = False
            print(line)
        elif match := re.match(r"(\d+) are accepted by the quick check, (\d+) more", line):
            total.update(accepted=int(match[1]), conditions=int(match[2]))
        elif match := re.match(r"(\d+) (functions|are described|have errors)", line):
            total[match[2]] += int(match[1])
        elif match := re.match(r"time in us: .*, quick check (\d+), full checker (\d+)", line):
            total.update(quick=int(match[1]), exact=int(match[2]))
print(f"{total['functions']:9,} functions have an outline")
print(f"{total['are described']:9,} of these outlines describe the function")
print(f"{total['accepted']:9,} are accepted by the quick check, in {total['quick'] / 1e6:.2f} s")
print(f"{total['conditions']:9,} more are accepted under conditions, which the creators of these closures have to fulfil")
print(f"{total['have errors']:9,} have errors according to the exact checker, which takes {total['exact'] / 1e6:.2f} s for all")
print(f"{others:9,} more functions have no outline, because rustc saw that the quick check would say no")
sys.exit(0 if ok and total["functions"] == total["are described"] else 1)
PY
