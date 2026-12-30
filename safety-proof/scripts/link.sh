#!/usr/bin/env bash
# Shows with a small Rust program and its library (Testing/link/) that the conditions of the theorem `rustc_safe` can be met
# by a whole program: translates each function once, finds all instances that the program needs, checks the conditions for
# them, and runs the program in the model.
#
#   scripts/link.sh [EXTRACT]        EXTRACT: the program that build-extract.sh makes
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
extract=${1:-$work/extract}
[[ -x $extract ]] || scripts/build-extract.sh "$extract"
export RUSTC_BOOTSTRAP=1 EXTRACT_LINK=1
look() { EXTRACT_OUT=$work/$1 "$extract" --edition 2021 --crate-type lib --emit=metadata --out-dir "$work" -Awarnings "${@:2}"; }
look slot.txt --crate-name slot Testing/link/slot.rs
look main.txt --crate-name main --extern slot="$work/libslot.rmeta" Testing/link/main.rs
# once more with the types of the library written out, to fill the black boxes
EXTRACT_OPEN=slot look slot.open --crate-name slot Testing/link/slot.rs
EXTRACT_OPEN=slot look main.open --crate-name main --extern slot="$work/libslot.rmeta" Testing/link/main.rs
good=0
for start in start other; do ${LINK:-.lake/build/bin/link} $start "=$work/main" "slot::=$work/slot" || good=1; done
exit $good
