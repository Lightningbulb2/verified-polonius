#!/usr/bin/env bash
# Compiles extract/main.rs with the libraries of rustc 1.101.0 in ../verified-polonius-build.
#
#   scripts/build-extract.sh OUTPUT
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
toolchain=${TOOLCHAIN:-$PWD/../verified-polonius-build/vp-rustc/1.101.0/toolchain/bin}/..
lib=$(realpath "$toolchain/lib")
# On Guix the linker has to be called `gcc`: given `cc`, this rustc uses its own one, which does not find its libraries.
linker=${CC:-$(command -v gcc || command -v cc)}
RUSTC_BOOTSTRAP=1 "$toolchain/bin/rustc" --edition 2021 -C opt-level=1 -C linker="$linker" -C prefer-dynamic -L native="$lib" -C link-arg="-Wl,-rpath,$lib" \
    extract/main.rs -o "$1"
