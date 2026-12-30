#!/usr/bin/env bash
# Programs that are bad for vp-rustc: one long function in which each value may borrow whatever the ones before
# it borrow. Prints the seconds of one compiler run, the median of three. Needs rustc/build.sh.
#
#   bench/bad-cases.sh [RUSTC]     (about 20 seconds)
#
# RUSTC is the path of another compiler, a newer release for example. It is tried in its default mode.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../scripts/env.sh"
bin=$VP_SCRATCH/vp-rustc/$VP_RUSTC/toolchain/bin
if [[ ! -x $bin/vp-rustc ]]; then echo "run rustc/build.sh first" >&2; exit 1; fi
compilers=("$bin/rustc" "$bin/vp-rustc")
if [[ ${1-} ]]; then compilers+=("$(compiler_path "$1")"); fi
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT

# iterators N: one around the other
iterators() {
    cat <<'RUST'
fn first<'a>(x: &'a [u32]) -> impl Iterator<Item = u32> + 'a {
    x.iter().copied()
}
fn more<'a, 'b, I: Iterator<Item = u32> + 'a>(x: I, y: &'b str) -> impl Iterator<Item = u32> + use<'a, 'b, I> {
    let n = y.len();
    x.map(move |x| x + n as u32)
}
pub fn all(all: &[u32], name: String) {
    let i0 = first(all);
RUST
    for ((k = 1; k <= $1; k++)); do
        echo "    let i$k = Box::new(more(i$((k - 1)), &name)) as Box<dyn Iterator<Item = u32> + '_>;"
    done
    printf '    println!("{}", i%d.count());\n}\n' "$1"
}

# values N: each printed after it was made
values() {
    cat <<'RUST'
use std::fmt::Display;
fn text<'a, 'b>(x: &'a u32, y: &'b str) -> impl Display + 'a + use<'a, 'b> {
    let _ = y;
    x
}
pub fn all(all: &[u32], name: String) {
RUST
    for ((k = 0; k < $1; k++)); do printf '    let a%d = text(&all[%d], &name);\n    println!("{a%d}");\n' "$k" "$k" "$k"; done
    echo "}"
}

echo "| | default | \`vp-rustc\` |${1+ $1 |}"
echo "|---|---|---|${1+---|}"
TIMEFORMAT=%R
for case in "iterators 250" "iterators 500" "iterators 1000" "values 500" "values 1000" "values 2000"; do
    $case > "$work/bad.rs"
    line="| ${case#* } ${case% *} |"
    for compiler in "${compilers[@]}"; do
        times=()
        for _ in 1 2 3; do
            times+=("$({ time "$compiler" --edition 2021 --crate-type lib --emit=metadata --out-dir "$work" "$work/bad.rs" > "$work/log" 2>&1; } 2>&1)")
        done
        if grep -q '^error' "$work/log"; then cat "$work/log" >&2; exit 1; fi
        line+=" $(printf '%s\n' "${times[@]}" | sort -n | sed -n 2p) s |"
    done
    echo "$line"
done
