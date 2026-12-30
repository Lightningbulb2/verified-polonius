#!/usr/bin/env bash
# How long borrow checking takes inside rustc on the crates of corpus/mini, in each of rustc's modes
# and with the verified checker. Needs rustc/build.sh.
#
#   bench/in-rustc.sh [JOBS] [RUSTC]      JOBS compilers at once (default 1; about two minutes)
#
# RUSTC is the path of another compiler, a newer release for example. It is measured in its default mode.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
bin=$VP_SCRATCH/vp-rustc/$VP_RUSTC/toolchain/bin
if [[ ! -x $bin/vp-rustc ]]; then echo "run rustc/build.sh first" >&2; exit 1; fi
other=
if [[ ${2-} ]]; then other=$(compiler_path "$2"); fi
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
mkdir -p "$work/ws/src"; : > "$work/ws/src/lib.rs"
cp "$here"/../corpus/mini/Cargo.* "$work/ws/"
cd "$work/ws"
cargo fetch --quiet --locked
export RUSTC_BOOTSTRAP=1
# Twice: rustc's queries are recorded separately, because that takes time.
for run in default next legacy verified ${other:+other} own/{default,next,legacy,verified} ${other:+own/other}; do
    mode=${run#own/}
    mkdir -p "$work/$run"
    compiler=$bin/rustc
    events=generic-activity
    if [[ $run != "$mode" ]]; then events=query-provider; fi
    flags="-Zself-profile=$work/$run -Zself-profile-events=$events"
    case $mode in
        next | legacy) flags+=" -Zpolonius=$mode" ;;
        verified) compiler=$bin/vp-rustc ;;
        other) compiler=$other ;;
    esac
    RUSTC=$compiler RUSTFLAGS=$flags CARGO_TARGET_DIR=$work/target-$run \
        cargo check --quiet --locked --offline --jobs "${1:-1}"
done
python3 -I "$here/in-rustc.py" "$work"
