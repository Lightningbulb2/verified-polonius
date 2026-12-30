#!/usr/bin/env bash
# Runs the verified checker on a crate or workspace of yours.
#
#   scripts/check-crate.sh PATH [--compare] [-- CARGO CHECK OPTIONS]
#
# rustc compiles the crate as usual and writes down its borrow-check facts; the checker then reads
# them. This shows what the checker finds and how long it takes. To compile with the checker instead
# of rustc's own borrow checker, see rustc/build.sh.
#
#   --compare   also run the official engine on the same facts (can take minutes on large functions)
#
# The crate must compile. Nothing is written into it (cargo may create a missing Cargo.lock).
set -euo pipefail
if [[ $# == 0 || $1 == -* ]]; then sed -n '2,13s/^# \{0,1\}//p' "$0"; exit 2; fi
crate=$(cd "$1" && pwd); shift
compare=
if [[ ${1-} == --compare ]]; then compare=1; shift; fi
if [[ ${1-} == -- ]]; then shift; fi

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/facts"

# Build the tools with the project's own cargo settings, the crate with yours.
(
    source "$root/scripts/env.sh"
    (cd "$root/harness" && cargo build --release --offline --quiet)
    (cd "$root/lean" && lake build --quiet vpcheck)
    if [[ $compare ]]; then (cd "$root/bench" && cargo build --release --offline --quiet); fi
    echo "bin=$CARGO_TARGET_DIR/release"
) | grep '^bin=' > "$work/env"
source "$work/env"
command -v cargo > /dev/null || source "$root/scripts/env.sh"

cd "$crate"
VP_FACTS_ONLY=$(cargo metadata --no-deps --format-version 1 |
    python3 -I -c 'import json, sys; print(*{p["name"] for p in json.load(sys.stdin)["packages"]})')
export VP_FACTS_ONLY VP_FACTS_OUT=$work/facts VP_FACTS_RAW=$work/raw VP_PACK=$bin/pack
RUSTC_WRAPPER=$root/corpus/rustc-facts.sh CARGO_TARGET_DIR=$work/target cargo check "$@"

shopt -s nullglob
bundles=("$work"/facts/*.vpb)
if [[ ${#bundles[@]} == 0 ]]; then echo "no facts were written: does the crate compile?" >&2; exit 1; fi
"$bin/pack" "${bundles[@]}" -o "$work/all.vpb" --compact > /dev/null
"$root/lean/.lake/build/bin/vpcheck" "$work/all.vpb" --repeat 5 --results "$work/results"
awk '/^F / { name = $3; next }
     { kind[$1] = 1; seen[$1, name] = 1 }
     END {
         text["E"] = "conflicting access to borrowed data"; text["M"] = "possibly uninitialized path"
         text["S"] = "undeclared lifetime relation (in closures: passed on to the enclosing function)"
         for (k in kind) { n = 0; for (s in seen) { split(s, a, SUBSEP); if (a[1] == k) n++ }
             printf "  %d with: %s\n", n, text[k] }
     }' "$work/results"
if [[ $compare ]]; then "$bin/vpbench" "$work/all.vpb"; fi
