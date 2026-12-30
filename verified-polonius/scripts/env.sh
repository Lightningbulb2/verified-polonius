# Source this first: it puts the tools on PATH and keeps all caches and builds in one folder.
#
# VP_SCRATCH is that folder: `verified-polonius-build` beside the project if there is one, otherwise
# ~/.cache/verified-polonius. It must not be inside the project, whose cargo settings would then apply to
# other people's crates.
#
# VP_RUSTC is the version of rustc from which rustc/build.sh makes vp-rustc, and which everything that uses
# vp-rustc then takes. So far there is only 1.101.0.
#
# Needed: Lean 4.29.0 and, except for rustc/build.sh, Rust (tested with 1.98.1). Lean is taken from
# $VP_SCRATCH/lean-4.29.0-linux if somebody unpacked it there, otherwise from PATH. With elan on PATH, the
# right version is fetched. VP_LEAN and VP_RUST name other bin folders for the two. If there is a file
# $VP_SCRATCH/local.sh, it is read first; that is the place for settings of one computer.
export VP_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -z ${VP_SCRATCH-} ]]; then
    VP_SCRATCH=$(dirname "$VP_ROOT")/verified-polonius-build
    if [[ ! -d $VP_SCRATCH ]]; then VP_SCRATCH=${XDG_CACHE_HOME:-$HOME/.cache}/verified-polonius; fi
fi
mkdir -p "$VP_SCRATCH"
export VP_SCRATCH="$(cd "$VP_SCRATCH" && pwd)"
if [[ -f $VP_SCRATCH/local.sh ]]; then source "$VP_SCRATCH/local.sh"; fi
export VP_RUSTC="${VP_RUSTC:-1.101.0}"
export ELAN_TOOLCHAIN="$(cat "$VP_ROOT/lean/lean-toolchain")" # for elan: the same Lean in every folder
export CARGO_HOME="$VP_SCRATCH/cargo-home"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$VP_SCRATCH/target}"
mkdir -p "$CARGO_HOME"
# rustc links with `cc`, which not every system has. On Guix it has to be called `gcc`: given `cc`, a rustc
# from the Rust project uses its own linker, which does not find its libraries there.
if [[ -d /gnu/store ]] || ! command -v cc > /dev/null; then
    vp_cc=$(command -v gcc || command -v clang || true)
    if [[ $vp_cc ]]; then export CC=$vp_cc CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=$vp_cc; fi
    if ! command -v c++ > /dev/null; then export CXX=g++; fi
    unset vp_cc
fi
for vp_dir in "${VP_RUST-}" "${VP_LEAN:-$VP_SCRATCH/lean-4.29.0-linux/bin}"; do
    if [[ -d $vp_dir ]]; then export PATH="$vp_dir:$PATH"; fi
done
unset vp_dir

# The full path of a compiler, because the scripts change folders.
compiler_path() {
    if [[ ! -f $1 || ! -x $1 ]]; then echo "not a program: $1" >&2; return 1; fi
    echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
}
