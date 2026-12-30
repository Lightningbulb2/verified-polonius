#!/usr/bin/env bash
# Runs random programs on this machine and compares each run with the model (see Testing/Native.lean): the way through the
# program, all values, and when memory is freed. All programs pass the checks of `rustc_safe`, and `vp-rustc` has to accept
# them. They are compiled without and with optimizations.
#
#   scripts/native.sh [CRATES] [FIRST SEED]        default: 160 1, with 25 programs in each crate, and four runs of each
#
# Uses the compiler of ../verified-polonius-build, or the one in the folder that TOOLCHAIN names. Fails if there is a difference,
# or if a mistake in the model is not noticed.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
build=$PWD/../verified-polonius-build
export PATH="${LEAN_BIN:-$build/lean-4.29.0-linux/bin}:$PATH"
export TOOLCHAIN="${TOOLCHAIN:-$build/vp-rustc/1.101.0/toolchain/bin}" RUSTC_BOOTSTRAP=1
# On Guix the linker has to be called `gcc`, see build-extract.sh.
export linker=${CC:-$(command -v gcc || command -v cc)}
crates=${1:-160} first=${2:-1}
if [ -n "${KEEP:-}" ]; then work=$KEEP; else work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT; fi
export work
lake build native > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
export tool=$PWD/.lake/build/bin/native
ulimit -c 0

one() {
    mkdir "$work/$1"; cd "$work/$1"
    "$tool" emit "$1" 25 > p.rs; "$tool" expect "$1" 25 > model
    for level in 0 3; do
        "$TOOLCHAIN/vp-rustc" --edition 2021 -Copt-level=$level -Clinker="$linker" -o "p$level" p.rs > "log$level" 2>&1 ||
            { echo "crate $1, level $level: $(grep -m 1 '^error' "log$level")" > "bad$level"; continue; }
        for k in {0..24}; do for run in {0..3}; do
            "./p$level" $k $run && end=0 || end=$?
            # a panic that is not allowed to go on ends the program with this signal
            case $end in 0) ;; 134) echo " abort" ;; *) echo " crash $end" ;; esac
        done; done > "real$level" 2> /dev/null
        diff model "real$level" > "diff$level" || echo "crate $1, level $level: $(grep -c '^<' "diff$level") runs differ" > "bad$level"
        rm "p$level"
    done
}
wrong() {
    for ((seed = first; seed < first + crates; seed++)); do
        "$tool" expect "$seed" 25 "$1" > "$work/wrong$1"
        cmp -s "$work/wrong$1" "$work/$seed/model" || return 0
    done
    echo "the mistake $1 in the model: not noticed"; return 1
}
export -f one wrong; export first crates
status=0
seq "$first" $((first + crates - 1)) | xargs -P "${PROCESSES:-16}" -I{} bash -c 'one {} 2> /dev/null'
awk '{ runs++; n[$NF]++; if (/-/) freed++; if (/ [1-9]\.0/) calls++ }
     END { printf "%d programs, %d runs at each level: %d get to the end, %d end with a panic, %d are aborted, %d are stopped;\n", runs / 4, runs,
           n["end"], n["panic"], n["abort"], n["stopped"]
           printf "in %d a function is called, and in %d memory is freed\n", calls, freed }' "$work"/*/model
# The function fPF is function F of program P, and its block bNx1 does what node N says. A run is "P RUN: F.N=VALUE F.N ... END".
for d in "$work"/*/; do
    awk '/pub fn f[0-9]+\(/ { match($0, /fn f[0-9]+/); f = substr($0, RSTART + 4, RLENGTH - 4); p = substr(f, 1, length(f) - 1); f = substr(f, length(f)) }
         /^  b[0-9]+x1 = .*(take_behind|std::mem::replace)\(/ { split($1, n, /[bx]/); at[p " " f "." n[2]] = /std::mem::replace/ ? 2 : 1 }
         FNR != NR { moved = replaced = 0
                     for (i = 3; i <= NF; i++) { sub(/=.*/, "", $i); k = at[$1 " " $i]; if (k) moved = 1; if (k == 2) replaced = 1 }
                     print moved, replaced }' "$d/p.rs" "$d/model"
done | awk '{ moved += $1; replaced += $2 }
            END { printf "in %d a value is moved out from behind a reference, in %d of them by `mem::replace`\n", moved, replaced }'
if cat "$work"/*/bad* 2> /dev/null; then status=1; else echo "All runs are the same as in the model."; fi
if seq 1 11 | xargs -P "${PROCESSES:-16}" -I{} bash -c 'wrong {}'; then echo "Each of 11 mistakes in the model was noticed."; else status=1; fi
exit $status
