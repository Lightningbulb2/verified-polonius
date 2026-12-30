#!/usr/bin/env bash
# Which of rustc's own Polonius test programs does each mode of its borrow checker accept, and which
# does vp-rustc? Needs rustc/build.sh.
#
#   bench/accepted.sh RUST_CHECKOUT [RUSTC]     (the sources of the compiler's version; a few seconds)
#
# RUSTC is the path of another compiler, a newer release for example. It is tried in its default mode.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../scripts/env.sh"
export bin=$VP_SCRATCH/vp-rustc/$VP_RUSTC/toolchain/bin other=
if [[ ${2-} ]]; then other=$(compiler_path "$2"); fi
modes=(default next legacy verified ${2:+other})
if [[ ! -x $bin/vp-rustc ]]; then echo "run rustc/build.sh first" >&2; exit 1; fi
cd "$1/tests/ui/nll"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export work RUSTC_BOOTSTRAP=1 RUSTC_ICE=0 # no crash reports: `legacy` crashes on one of the programs
try() {
    local file=$1 mode=$2 compiler=$bin/rustc flag= out edition
    case $mode in
        next | legacy) flag=-Zpolonius=$mode ;;
        verified) compiler=$bin/vp-rustc ;;
        other) compiler=$other ;;
    esac
    out=$work/$(basename "$file")-$mode; mkdir "$out"
    edition=$(sed -n 's/^\/\/@ *edition: *\([0-9]*\).*/\1/p' "$file")
    if "$compiler" --edition "${edition:-2015}" --emit=metadata --out-dir "$out" --cap-lints allow $flag \
        "$file" > "$out/log" 2>&1; then echo "$mode $file"; fi
}
export -f try
files=(polonius/*.rs issue-46589.rs)
for file in "${files[@]}"; do for mode in "${modes[@]}"; do echo "$file $mode"; done; done |
    xargs -P 8 -L 1 bash -c 'try $0 $1' > "$work/accepted"
echo "${#files[@]} programs"
for mode in "${modes[@]}"; do
    echo "$mode accepts $(grep -c "^$mode " "$work/accepted")"
done
echo "accepted by legacy and verified, but not by the others:"
for mode in legacy verified; do sed -n "s/^$mode //p" "$work/accepted" | sort > "$work/$mode"; done
grep -v '^legacy \|^verified ' "$work/accepted" | cut -d' ' -f2 | sort -u > "$work/others"
comm -12 "$work/legacy" "$work/verified" | comm -23 - "$work/others" | sed 's/^/  /'
comm -3 "$work/legacy" "$work/verified" | sed 's/^/only one of the two: /'
