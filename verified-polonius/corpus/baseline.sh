#!/usr/bin/env bash
# Runs all algorithms of the official engine on the two small collections, compares them and prints tables.
#
#   corpus/baseline.sh [mini] [ui]     default: both
#
# Output goes to $VP_SCRATCH/baseline: <corpus>.<algo>.{res,csv}, <corpus>.phases.csv, report.md.
# Timings are single-threaded, minimum over VP_REPEAT calls (default 3); run on a quiet machine.
# VP_TIMEOUT / VP_MEM: caps per call in seconds / GB (default 120 / 12).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
(cd "$here/../harness" && cargo build --release --offline --quiet)
bin=$CARGO_TARGET_DIR/release
runs=$VP_SCRATCH/baseline
mkdir -p "$runs"
if [[ $# == 0 ]]; then set -- mini ui; fi

for corpus in "$@"; do
    bundle=$VP_SCRATCH/corpus/$corpus.vpb
    limits=(--timeout-s "${VP_TIMEOUT:-120}" --mem-gb "${VP_MEM:-12}")
    for algo in hybrid opt naive li; do
        "$bin/official" "$bundle" --algo $algo --repeat "${VP_REPEAT:-3}" "${limits[@]}" \
            --results "$runs/$corpus.$algo.res" --times "$runs/$corpus.$algo.csv"
    done
    # A separate run, so that logging cannot disturb the timings above.
    "$bin/official" "$bundle" --algo hybrid "${limits[@]}" --phases "$runs/$corpus.phases.csv"
    for pair in "naive opt" "naive hybrid" "opt hybrid"; do
        read -r a b <<< "$pair"
        echo "$corpus: $a against $b"
        "$bin/cmp" "$runs/$corpus.$a.res" "$runs/$corpus.$b.res" || true
    done
done | tee "$runs/log.txt"
python3 -I "$here/report.py" "$runs" "$@" > "$runs/report.md"
echo "tables: $runs/report.md"
