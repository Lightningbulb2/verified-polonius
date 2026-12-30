#!/usr/bin/env bash
# Shows with a small Rust program and its library (Testing/link/) that the conditions of the theorem `rustc_safe` can be met
# by a whole program: translates each function once, finds all instances that the program needs, checks the conditions for
# them, and runs the program in the model. Then it runs the real program. It hangs if a value is not the expected one, in the model
# as well as here.
#
#   scripts/link.sh [EXTRACT]        EXTRACT: the program that build-extract.sh makes
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
export PATH="${LEAN_BIN:-$PWD/../verified-polonius-build/lean-4.29.0-linux/bin}:$PATH"
if [[ -z ${LINK:-} ]]; then log=$(lake build link 2>&1) || { echo "$log"; exit 1; }; fi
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
for start in start other third; do ${LINK:-.lake/build/bin/link} $start "=$work/main" "slot::=$work/slot" || good=1; done
cat > "$work/run.rs" <<'RUST'
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for (name, run) in [("start", program::start as fn()), ("other", program::other), ("third", program::third)] {
        println!("{name}, on this machine: {}", if std::panic::catch_unwind(run).is_err() { "end, with a panic" } else { "end" });
    }
}
RUST
bin=${TOOLCHAIN:-$PWD/../verified-polonius-build/vp-rustc/1.101.0/toolchain/bin}
linker=${CC:-$(command -v gcc || command -v cc)}
"$bin/vp-rustc" --edition 2021 --crate-type rlib --crate-name slot --out-dir "$work" -Awarnings Testing/link/slot.rs
"$bin/vp-rustc" --edition 2021 --crate-type rlib --crate-name program --extern slot="$work/libslot.rlib" --out-dir "$work" -Awarnings Testing/link/main.rs
"$bin/vp-rustc" --edition 2021 --extern program="$work/libprogram.rlib" -L "$work" -C linker="$linker" -o "$work/run" "$work/run.rs"
timeout 20 "$work/run" || { echo "the real program does not get to its end"; good=1; }
exit $good
