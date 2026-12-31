#!/usr/bin/env bash
# Puts borrow errors into real packages, and compares which lines rustc and vp-rustc reject.
#
#   rustc/insert-errors.sh [mini|crates] [borrows|ends|lifetimes] [SHARE] [SEED] [VP_RUSTC]
#                              (default: mini borrows 0.5 1)
#
#   borrows     adds `let _ = &mut x;` after a SHARE of all statements, for some variable x. That is an error if a
#               borrow of x is still needed there, so it shows whether the compiler knows that.
#   ends        adds `let _: &'static _ = &x;` instead. That is an error where x goes away: at the end of a block, or
#               of the function.
#   lifetimes   puts other lifetimes into a SHARE of all signatures. Most of these are wrong then, or the callers.
#
# Prints what only one of the two compilers rejects: the first lines of functions, and except for lifetimes also the
# lines with errors. (Several places can be to blame for a wrong lifetime.) With the path of another VP_RUSTC, one with
# a change for example, that one is taken in place of rustc, and everything they print is compared. `mini` takes half a
# minute, `crates` about 4 minutes and 3 GB, with `ends` 10 minutes. Needs rustc/build.sh. JOBS=N limits the compilers
# that run at once. Nothing but build scripts and procedural macros is run.
set -euo pipefail

# As RUSTC_WRAPPER: runs the compiler, and writes down how it was called for a library. What comes from the standard
# input (" - ") is none: some build scripts compile a few such lines to find out what the compiler can do.
if [[ ${VP_CALLS-} ]]; then
    "$@"
    args=" $* "
    if [[ $args == *" --crate-name "* && $args != *" build_script_"* && $args != *" proc-macro "* &&
        $args != *" - "* ]]; then
        call=$(mktemp "$VP_CALLS/XXXXXXXXXX") # not the number of the process: these repeat
        printf '%s\0' "$PWD" "${@:2}" > "$call.args"
        env -0 | grep -zv '^PATH=\|^VP_\|^RUSTC' > "$call.env"
    fi
    exit
fi

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
corpus=${1:-mini}
bin=$VP_SCRATCH/vp-rustc/$VP_RUSTC/toolchain/bin
if [[ ! -x $bin/vp-rustc ]]; then echo "run rustc/build.sh first" >&2; exit 1; fi
work=$(mktemp -d "$VP_SCRATCH/insert-errors.XXXXXX"); trap 'rm -rf "$work"' EXIT
mkdir -p "$work"/{ws/src,calls,copies}
: > "$work/ws/src/lib.rs"
cp "$here/../corpus/$corpus"/Cargo.* "$work/ws/"
cd "$work/ws"
cargo fetch --quiet --locked
VP_CALLS=$work/calls RUSTC_WRAPPER=$here/insert-errors.sh RUSTC=$bin/rustc CARGO_TARGET_DIR=$work/target \
    cargo check --quiet --locked --offline --keep-going ${JOBS:+--jobs $JOBS} 2> "$work/log" ||
    echo "not compiled: $(sed -n 's/^error: could not compile `\([^`]*\)`.*/\1/p' "$work/log" | xargs)"
python3 -I "$here/insert-errors.py" "$bin" "$work" --kind "${2:-borrows}" --share "${3:-0.5}" --seed "${4:-1}" \
    ${5:+--before "$(compiler_path "$5")"} ${JOBS:+--jobs $JOBS}
