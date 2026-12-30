#!/usr/bin/env bash
# Regenerates the fact corpora from nothing (README.md says what is in them).
#
#   corpus/build.sh [mini] [crates]       default: all
#
# Output:  $VP_SCRATCH/corpus/mini.vpb and $VP_SCRATCH/corpus/crates/<package>-<version>.vpb
# Needs:   network access to crates.io (first run only); for `crates` 75 GB of scratch space, nearly all
#          of which is free again at the end.
# VP_JOBS  sets the number of parallel jobs (default 16).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
jobs=${VP_JOBS:-16}
work=$VP_SCRATCH/corpus-build
out=$VP_SCRATCH/corpus
mkdir -p "$work" "$out"

(cd "$here/../harness" && cargo build --release --offline --quiet)
export VP_PACK=$CARGO_TARGET_DIR/release/pack

# One bundle per package version: a package can be compiled several times with different features
# (for the host and for the target); keep the unit with the most functions.
pick_units() {
    for log in "$1"/*.log; do
        base=$(basename "$log" .log)
        echo "${base%@*} $(sed -n 's/.*: \([0-9]*\) functions.*/\1/p' "$log") $base"
    done | LC_ALL=C sort -k1,1 -k2,2nr -k3,3 | awk '!seen[$1]++ { print $3 }'
}

# Compiles the dummy package corpus/<name> and collects the facts of its dependencies: a bundle for
# each package in $out/<name>.
build_from_crates_io() {
    local name=$1 ws=$work/$1/workspace facts=$work/$1/facts
    rm -rf "$work/$name"
    mkdir -p "$ws/src" "$facts"
    cp "$here/$name"/Cargo.* "$ws/"
    : > "$ws/src/lib.rs"
    # The workspace lives outside the project, so the project's offline cargo settings don't apply.
    (
        cd "$ws"
        export VP_FACTS_OUT=$facts VP_FACTS_RAW=$work/$name/raw RUSTC_WRAPPER=$here/rustc-facts.sh
        # A crate that fails to build costs the corpus that crate, not everything else.
        CARGO_TARGET_DIR=$work/$name/target CC=gcc CXX=g++ \
            nice -n 10 cargo check --jobs "$jobs" --keep-going || touch "$facts/INCOMPLETE"
    )
    cp "$ws/Cargo.lock" "$here/$name/Cargo.lock"
    if grep -h LOST "$facts"/*.log; then echo "warning: some dumps were lost (listed above)"; fi
    if [[ -e $facts/FAILED ]]; then echo "warning: no facts for:"; cat "$facts/FAILED"; fi
    if [[ -e $facts/INCOMPLETE ]]; then echo "warning: cargo check failed for some crates"; fi
    rm -rf "$out/$name"
    mkdir "$out/$name"
    pick_units "$facts" | while read -r unit; do mv "$facts/$unit.vpb" "$out/$name/${unit%@*}.vpb"; done
    rm -rf "$work/$name"
}

mini() {
    # Only the packages named in the manifest, not their dependencies.
    VP_FACTS_ONLY=$(sed -n 's/^\([a-z0-9_-]*\) = "=.*/\1/p' "$here/mini/Cargo.toml" | tr '\n' ' ')
    export VP_FACTS_ONLY
    build_from_crates_io mini
    unset VP_FACTS_ONLY
    "$VP_PACK" "$out"/mini/*.vpb -o "$out/mini.vpb" --compact
    rm -r "$out/mini"
}

crates() {
    build_from_crates_io crates
}

if [[ $# == 0 ]]; then set -- mini crates; fi
for part in "$@"; do
    "$part"
done
