#!/usr/bin/env bash
# Checks with the real compilers that Testing/examples.rs and Testing/hand_written.rs have errors exactly in the
# functions marked "error". Where the compilers do not agree, the comment says which of them has the error.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
bin=${TOOLCHAIN:-$PWD/../verified-polonius-build/vp-rustc/1.101.0/toolchain/bin}
export RUSTC_BOOTSTRAP=1 # for hand-written MIR
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
# errors FILE COMPILER...: the functions with errors, from the line numbers in the compiler's messages.
errors() {
    "${@:2}" --edition 2021 --crate-type lib --emit=metadata --out-dir "$work" --error-format short "Testing/$1" 2>&1 |
        grep -oP "$1:\K[0-9]+(?=:[0-9]+: error)" |
        while read -r line; do head -n "$line" "Testing/$1" | grep -oP '^fn \K\w+' | tail -n 1; done | sort -u
}
# expected FILE PATTERN: the functions with a comment like this.
expected() { grep -P "$2" "Testing/$1" | grep -oP '^fn \K\w+' | sort -u; }
check() { # FILE PATTERN COMPILER...
    diff <(expected "$1" "$2") <(errors "$1" "${@:3}") || { echo "${*:3}, $1: not as expected"; exit 1; }
    echo "$(basename "$3")${4:+ ${*:4}}, $1: errors in $(expected "$1" "$2" | wc -l) of $(grep -cP '^fn .*// (ok|error)' "Testing/$1") functions, as expected"
}
vp=${VP_RUSTC:-$bin/vp-rustc}
for file in examples.rs hand_written.rs; do
    check $file '// error' "$vp"
    check $file '// error(?!, but not in next)|and in next' "$bin/rustc" -Zpolonius=next
    check $file "// error(?!.* or in today)|// ok, but an error in today" "$bin/rustc"
done
