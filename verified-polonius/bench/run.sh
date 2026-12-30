#!/usr/bin/env bash
# Measures this checker and the official engine on the collections of corpus/README.md, compares
# their answers and prints the table of the project's README.md. The checker gets every function in two
# forms: with the table that the official engine reads, and in the compact one that vp-rustc uses.
#
#   bench/run.sh [mini] [ui] [crates]     default: mini ui
#
# They check every function once, one after the other in the same process. A single time can
# be disturbed by other programs, so functions on which the official engine was faster are measured
# again, five times each.
#
# `mini` and `ui` take about a minute; close other programs for that long. `crates` takes the
# official engine two hours of computing, so the work is shared by VP_JOBS processes (default 8),
# which slow each other down a little, and needs some 20 GB of memory. The official engine cannot be
# stopped; it does not get the functions that it is known not to finish (unfinished.txt).
#
# Every time measured: $VP_SCRATCH/bench/<collection>/*.csv
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
(cd "$here" && cargo build --release --offline --quiet)
export vpbench=$CARGO_TARGET_DIR/release/vpbench unfinished=$here/unfinished.txt
declare -A title=([mini]="7 well-known crates" [ui]="rustc's test programs" [crates]="1,279 crates")

measure() { # output file without ending, bundle, options
    local out=$1; shift
    if ! "$vpbench" "$@" --times "$out.csv" > "$out.log" 2>&1 || grep -q DIFFERENT "$out.log"; then
        echo "$out:" >&2; cat "$out.log" >&2
        return 1
    fi
}
export -f measure

table=()
for set in "${@:-mini ui}"; do for name in $set; do
    bundles=$VP_SCRATCH/corpus/$name out=$VP_SCRATCH/bench/$name jobs=${VP_JOBS:-8}
    [[ -e $bundles || -e $bundles.vpb ]] || { echo "no facts of $name: run corpus/build.sh first, see corpus/README.md" >&2; exit 1; }
    # `crates` is a folder with a bundle for each package. The large ones are cut into parts.
    if [[ -d $bundles ]]; then
        bytes=$(($(du -sb "$bundles" | cut -f 1) / 500))
    else
        bundles+=.vpb jobs=1 bytes=1000000000000
    fi
    rm -rf "$out"; mkdir -p "$out/again"
    # Three functions are so large that they get the machine for themselves.
    while read -r package index limit _; do
        bundle=$bundles/$package.vpb
        if [[ $limit == memory && -e $bundle ]]; then measure "$out/$package-large" "$bundle" --only "$index" --ours-only; fi
    done < "$unfinished"
    find "$bundles" -name '*.vpb' -printf '%s %p\n' | sort -rn | while read -r size bundle; do
        package=$(basename "$bundle" .vpb) parts=$((1 + size / bytes))
        skip=$(awk -v package="$package" '$1 == package && $3 == "timeout" { print $2 }' "$unfinished" | paste -sd,)
        except=$(awk -v package="$package" '$1 == package && $3 == "memory" { print $2 }' "$unfinished" | paste -sd,)
        for ((i = 0; i < parts; i++)); do
            printf '%s\0' "$out/$package-$i" "$bundle" --part "$i/$parts" --skip "$skip" --except "$except"
        done
    done | xargs -0 -n 8 -P "$jobs" bash -c 'measure "$@"' _
    python3 -I "$here/summary.py" --slower "$out" | while read -r package indices; do
        bundle=$bundles
        if [[ -d $bundles ]]; then bundle=$bundles/$package.vpb; fi
        measure "$out/again/$package-0" "$bundle" --only "$indices" --repeat 5
    done
    table+=("${title[$name]}" "$out")
done; done
python3 -I "$here/summary.py" "${table[@]}"
