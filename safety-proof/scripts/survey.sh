#!/usr/bin/env bash
# Counts how many functions of real crates are in the language of Safety/Lang.lean, and what the others need that it does
# not have. Only compiles, and runs no code of the crates.
#
#   scripts/survey.sh EXTRACT CRATE_FOLDER...   EXTRACT: the program that build-extract.sh makes; the folders have a
#                                               Cargo.toml and src/lib.rs, and need no other crates
#   KEEP=FOLDER   also leaves the lists of functions there
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export EXTRACT=$(realpath "$1") RUSTC_BOOTSTRAP=1; shift
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
export work
look() {
    d=$work/$(basename "$1"); mkdir -p "$d/out"
    edition=$(grep -m1 -oP '^edition = "\K\d+' "$1/Cargo.toml" || echo 2015)
    EXTRACT_OUT=$d/functions timeout "${LIMIT:-60}" "$EXTRACT" --crate-name x --crate-type lib --edition "$edition" --emit=metadata \
        --cap-lints allow --cfg 'feature="std"' --cfg 'feature="alloc"' --cfg 'feature="default"' \
        --out-dir "$d/out" "$1/src/lib.rs" > "$d/log" 2>&1 && touch "$d/ok" || true
}
export -f look
printf '%s\0' "$@" | xargs -0 -P "${PROCESSES:-16}" -I{} bash -c 'look "$1"' _ {}
if [[ ${KEEP-} ]]; then
    mkdir -p "$KEEP"
    for d in "$work"/*/; do n=$(basename "$d"); [[ -e $d/ok && -s $d/functions ]] && cp "$d/functions" "$KEEP/$n.json"; cp "$d/log" "$KEEP/$n.log"; done
fi
python3 -I scripts/survey.py "$work"
