#!/usr/bin/env bash
# Compares the fact generator with rustc on random programs, and the errors with what `vp-rustc` and
# `rustc -Zpolonius=next` print (see Testing/Rustc.lean).
#
#   scripts/against-rustc.sh [CRATES] [FIRST SEED]        default: 400 1, with 25 programs in each crate
#
# Uses the compilers of ../verified-polonius-build, or those in the folder that TOOLCHAIN names.
#
# rustc itself crashes on a few of these programs. If this happens before it writes any facts, then this program
# and those after it in the same crate are skipped. Otherwise only its messages are missing. They are also missing if it
# needs more than LIMIT seconds (default: 100) for a crate.
#
# Prints the sums over all crates, and then all differences. Fails if there is one, or if a wrong version of the facts
# is not noticed.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
build=$PWD/../verified-polonius-build
export PATH="${LEAN_BIN:-$build/lean-4.29.0-linux/bin}:$PATH"
export TOOLCHAIN="${TOOLCHAIN:-$build/vp-rustc/1.101.0/toolchain/bin}" RUSTC_BOOTSTRAP=1
export crates=${1:-400} first=${2:-1}
# With KEEP, the output of the compilers stays in that folder.
if [ -n "${KEEP:-}" ]; then work=$KEEP; else work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT; fi
export work
lake build against-rustc > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
export tool=$PWD/.lake/build/bin/against-rustc

# The programs have errors on purpose, so the compilers fail. We need what they say, and how they ended.
one() {
    mkdir "$work/$1"; cd "$work/$1"
    "$tool" emit "$1" 25 > p.rs
    compile() { timeout "${LIMIT:-100}" "$TOOLCHAIN/$1" --edition 2021 --crate-type lib --emit=metadata --error-format json "${@:2}" p.rs; }
    { compile vp-rustc -Znll-facts -Znll-facts-dir="$PWD/facts"; } > vp.log 2>&1 && echo 0 > vp.status || echo $? > vp.status
    { compile rustc -Zpolonius=next; } > next.log 2>&1 && echo 0 > next.status || echo $? > next.status
    mkdir -p facts
    "$tool" compare "$1" 25 "$PWD" > result 2>&1 || true
}
# The test must be able to fail: with a wrong version of our facts there have to be differences, in a crate that has
# none with the right ones.
wrong() {
    for ((seed = first; seed < first + crates; seed++)); do
        grep -q ' different 0 ' "$work/$seed/result" || continue
        "$tool" compare "$seed" 25 "$work/$seed" "$1" > "$work/wrong$1" 2>&1 || return 0
    done
    echo "wrong facts, version $1: not noticed"; return 1
}
export -f one wrong
status=0
seq "$first" $((first + crates - 1)) | xargs -P "${PROCESSES:-16}" -I{} bash -c 'one {} 2> /dev/null' || true
cat "$work"/*/result | grep '^functions ' | awk '{ for (i = 1; i < NF; i += 2) { sum[$i] += $(i + 1); if (NR == 1) name[++n] = $i } }
     END { for (i = 1; i <= n; i++) printf "%8d %s\n", sum[name[i]], name[i] }'
for ((seed = first; seed < first + crates; seed++)); do
    if ! grep -q ' different 0 ' "$work/$seed/result" 2> /dev/null; then
        status=1; echo; echo "seed $seed:"; grep -v '^functions ' "$work/$seed/result" || echo "no result"
    fi
done
# number 30 is about an instruction that is not in MIR, 31 and 32 are about uses that rustc has anyway, and 35 is about programs that
# rustc rejects before it makes any facts
if { seq 1 29; echo 33; echo 34; } | xargs -P "${PROCESSES:-16}" -I{} bash -c 'wrong {}'; then echo "Each of 31 wrong versions was noticed."; else status=1; fi
exit $status
