#!/usr/bin/env bash
# Makes borrowck.profdata, which build.sh needs to optimize vp-rustc for typical programs.
#
#   rustc/profile.sh        needed again only after changes to the code of vp-rustc. VP_RUSTC chooses the
#                           version of rustc, as for build.sh.
#
# Builds a vp-rustc that counts how often each part of its own code runs, lets it check the crates of
# training/ and what they need, and adds the counts up. Takes about a minute and downloads 50 MB:
# `llvm-profdata` in the version that belongs to this rustc, and the crates.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
version=$here/$VP_RUSTC
base=$VP_SCRATCH/vp-rustc/$VP_RUSTC
work=$base/profile
tools=$base/toolchain
read -r _ archive < "$version/SHA256SUMS.profile"
rm -rf "$work"
mkdir -p "$work/raw" "$work/ws/src" "$work/tools" "$base/dl"
trap 'rm -rf "$work" "$base/build-counting" "$tools/bin/vp-rustc-counting"' EXIT

cd "$base/dl"
if ! sha256sum --check --status "$version/SHA256SUMS.profile" 2> /dev/null; then
    curl --fail --silent --show-error --location -O "https://static.rust-lang.org/dist/$archive"
    sha256sum --check --quiet "$version/SHA256SUMS.profile"
fi
tar -xJf "$archive" -C "$work/tools" --strip-components 2

"$here/build.sh" --count "$work/raw"
rm -f "$work"/raw/* # what `--version` left

cp "$here"/training/Cargo.* "$work/ws/"
: > "$work/ws/src/lib.rs"
cd "$work/ws"
cargo fetch --quiet --locked
RUSTC=$tools/bin/vp-rustc-counting CARGO_TARGET_DIR=$work/target cargo check --locked --offline

LD_LIBRARY_PATH="$tools/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
    "$work/tools/lib/rustlib/x86_64-unknown-linux-gnu/bin/llvm-profdata" merge --sparse \
    -o "$version/borrowck.profdata" "$work"/raw/*.profraw
ls -l "$version/borrowck.profdata"
