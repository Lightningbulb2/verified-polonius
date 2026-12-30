#!/usr/bin/env bash
# `cargo check` of a whole workspace of dependencies, from nothing, with each compiler: time, and the memory
# of the largest process. Needs rustc/build.sh.
#
#   bench/cargo-check.sh [mini|crates] [default] [verified] [official] [/PATH/TO/RUSTC]
#                                                                         (default: mini default verified)
#
#   default    rustc as released, in the version that $VP_RUSTC names (see scripts/env.sh)
#   verified   vp-rustc: Polonius with the verified checker
#   official   vp-rustc with the official Polonius engine; for `crates` this takes some 10 minutes,
#              because a few functions alone take several
#   a path     any other compiler, a newer release for example
#
# JOBS=N limits the compilers that run at once. Network access is needed the first time.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
corpus=mini
if [[ ${1-} == mini || ${1-} == crates ]]; then corpus=$1; shift; fi
if [[ $# == 0 ]]; then set -- default verified; fi
wanted=()
for which; do
    if [[ $which == */* ]]; then which=$(compiler_path "$which"); fi
    wanted+=("$which")
done
bin=$VP_SCRATCH/vp-rustc/$VP_RUSTC/toolchain/bin
if [[ ! -x $bin/vp-rustc ]]; then echo "run rustc/build.sh first" >&2; exit 1; fi

work=$(mktemp -d "$VP_SCRATCH/cargo-check.XXXXXX"); trap 'rm -rf "$work"' EXIT
mkdir "$work/src"; : > "$work/src/lib.rs"
cp "$here/../corpus/$corpus"/Cargo.* "$work/"
cd "$work"
cargo fetch --quiet --locked
for which in "${wanted[@]}"; do
    compiler=$bin/vp-rustc algorithm= name=$which
    case $which in
        default) compiler=$bin/rustc ;;
        official) algorithm=Hybrid ;;
        verified) ;;
        */*) compiler=$which name=other ;;
        *) echo "unknown: $which" >&2; exit 1 ;;
    esac
    log=$VP_SCRATCH/cargo-check-$corpus-$name.log
    env RUSTC="$compiler" ${algorithm:+POLONIUS_ALGORITHM=$algorithm} CARGO_TARGET_DIR="$work/target" \
        python3 -I - "$name" "$log" cargo check --locked --offline --keep-going ${JOBS:+--jobs $JOBS} <<'PY'
import resource, subprocess, sys, time
name, log, *command = sys.argv[1:]
began = time.time()
with open(log, "w") as out:
    subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out, stderr=out)
wall, used = time.time() - began, resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"{name:9}{wall:7.1f} s, {used.ru_utime + used.ru_stime:7.1f} s of processor time, "
      f"{used.ru_maxrss * 1024 / 1e9:5.2f} GB; ", end="")
PY
    rm -rf "$work/target"
    echo "$(grep -cE '^ +(Checking|Compiling) ' "$log") packages, failed:" \
        "$(sed -n 's/^error: could not compile `\([^`]*\)`.*/\1/p; s/^error: failed to run custom build command for `\([^`]*\)`.*/\1/p' "$log" | sort -u | xargs)"
done
echo "logs: $VP_SCRATCH/cargo-check-$corpus-*.log"
