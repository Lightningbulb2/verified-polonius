#!/usr/bin/env bash
# Runs `fuzz` with many seeds at the same time and adds up what it says.
#
#   scripts/fuzz.sh [PROCESSES] [PROGRAMS EACH] [FIRST SEED] [WRONG VERSION]        default: 16 5000 1 0
#
# With a wrong version, programs that go wrong should be found; SHOW says how many lines of them are printed. 1 to 35 are
# wrong versions of the facts (Testing/Random.lean), 101 to 121 of the check for missing values (Testing/Gaps.lean), and
# 201 to 223 of the check for the variants of enums (Testing/Variants.lean). Otherwise there must be none, and the script
# fails if there is one, or if a process does not finish.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
processes=${1:-16} each=${2:-5000} first=${3:-1} version=${4:-0}
export PATH="${LEAN_BIN:-$PWD/../verified-polonius-build/lean-4.29.0-linux/bin}:$PATH"
log=$(lake build fuzz 2>&1) || { echo "$log"; exit 1; }
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
export work
seq "$first" $((first + processes - 1)) |
    xargs -P 16 -I{} sh -c "timeout ${LIMIT:-600} .lake/build/bin/fuzz {} $each $version > $work/{} 2>&1 || true"
cat "$work"/* | { grep '^broken' || true; } | { grep -oP '\([^()]*, \d+\)' || true; } | sed 's/[()]//g' |
    awk -F', ' '{ k = $0; sub(/, [0-9]+$/, "", k); a[k] += $NF } END { for (k in a) printf "%9d %s\n", a[k], k }' | sort -k2
finished=$(cat "$work"/* | grep -c '^broken' || true)
wrong=$({ grep -l '^accepted, but' "$work"/* || true; } | wc -l)
echo "$finished of $processes processes finished, $wrong found an accepted program that goes wrong"
{ grep -h -A 60 '^accepted, but' "$work"/* || true; } | head -"${SHOW:-60}"
[[ $finished = "$processes" ]] && [[ $version != 0 || $wrong = 0 ]]
