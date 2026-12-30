#!/usr/bin/env bash
# The work for unusual programs: long functions with thousands of borrows, loops, matches, chains of constraints or
# lifetimes. Compares vp-rustc with the rustc it is made from, on each program as it is and with one mistake in it, of
# several kinds.
# Needs rustc/build.sh.
#
#   bench/unusual.sh [PROGRAM...]      default: all of them (a few minutes)
#
# It counts instructions with `perf` (or the program that PERF names), because times differ from run to run. Without
# perf it takes the processor time, which is less exact. RUSTC_A and RUSTC_B name two other compilers to compare.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
bin=$VP_SCRATCH/vp-rustc/$VP_RUSTC/toolchain/bin
if [[ ! -x $bin/vp-rustc ]]; then echo "run rustc/build.sh first" >&2; exit 1; fi
python3 -I "$here/unusual.py" "${RUSTC_A:-$bin/rustc}" "${RUSTC_B:-$bin/vp-rustc}" "$@"
