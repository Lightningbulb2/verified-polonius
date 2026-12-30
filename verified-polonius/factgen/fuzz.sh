#!/usr/bin/env bash
# fuzz.sh [--seed N] [--seconds T] [--jobs J] [--lean DIR] [--work DIR]
#
# Tries to break the verified checker: builds it and the fuzzer, then compares its answers on random
# functions with those of the official Naive algorithm, on valid and on malformed input.
#   --seed N      which random functions (default 1); the same seed gives the same functions
#   --seconds T   how long to test, after building (default 60)
#   --jobs J      processes at a time (default and maximum 8)
#   --lean DIR    the Lean project with the checker (default: lean/ of this project). It is copied, not
#                 changed.
#   --work DIR    where to build (default: $VP_SCRATCH/fuzz-work)
# Ends with status 0 if there was no disagreement, no crash and no wrong refusal.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$here/../scripts/env.sh"
seed=1 seconds=60 jobs=8 lean="$VP_ROOT/lean" work="$VP_SCRATCH/fuzz-work"
while [ $# -gt 0 ]; do
  case "$1" in
    --seed) seed="$2" ;; --seconds) seconds="$2" ;; --jobs) jobs="$2" ;;
    --lean) lean="$2" ;; --work) work="$2" ;;
    *) sed -n '2,/^set /{/^set /d;s/^# \{0,1\}//p}' "${BASH_SOURCE[0]}" >&2; exit 1 ;;
  esac
  shift 2
done
ulimit -c 0; ulimit -v 24000000
polite() { nice -n 10 timeout "$@"; }

echo "== building"
export CARGO_TARGET_DIR="$VP_SCRATCH/target-gen"
(cd "$here" && polite 600 cargo build --release --quiet)
mkdir -p "$work"; rm -rf "$work/lean"; cp -a "$lean" "$work/lean"
rm -rf "$work/lean/.lake/build/bin"
(cd "$work/lean" && polite 1800 lake build vpcheck > "$work/lake.log" 2>&1) || { tail -20 "$work/lake.log"; exit 1; }
polite 300 bash "$here/vpraw/build.sh" "$work/lean" "$work"
fuzz="$CARGO_TARGET_DIR/release/fuzz"
vpcheck="$work/lean/.lake/build/bin/vpcheck"
programs=(--checker "$work/vpraw" --checked "$work/vpraw-checked" --vpcheck "$vpcheck")
[ -e "$work/vpraw-cov.map" ] && counting=(--coverage "$work/vpraw-cov") || counting=()

status=0
echo "== known cases"
for file in "$here/special.txt" "$here"/repro/*.txt; do
  polite 60 "$fuzz" file "$file" "${programs[@]}" > "$work/known.log" \
    || { status=1; echo "WRONG: $file"; cat "$work/known.log"; }
done
smoke="$VP_SCRATCH/gen/smoke.vpb"
if [ -e "$smoke" ]; then polite 60 "$fuzz" file "$smoke" "${programs[@]}" || status=1; fi

echo "== random functions, valid and malformed"
polite $((seconds + 300)) "$fuzz" run --seed "$seed" --seconds $((seconds * 4 / 6)) --jobs "$jobs" \
  "${programs[@]}" "${counting[@]}" || status=1
if [ ${#counting[@]} -gt 0 ]; then
  echo
  echo "== functions developed from those that made the checker do something new"
  polite $((seconds + 300)) "$fuzz" evolve --seed "$seed" --seconds $((seconds / 6)) --jobs "$jobs" \
    "${programs[@]}" "${counting[@]}" || status=1
fi
echo
echo "== damaged bundle files"
polite $((seconds + 300)) "$fuzz" bundles --seed "$seed" --seconds $((seconds / 6)) --jobs "$jobs" \
  --memory 4000000 --vpcheck "$vpcheck" || status=1
echo
[ $status = 0 ] && echo "PASSED: nothing wrong found (seed $seed)" || echo "FAILED: see above (seed $seed)"
exit $status
