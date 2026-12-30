#!/usr/bin/env bash
# Runs the check of the theorem `rustc_safe` on the functions of real crates: translates each one from rustc's MIR
# (extract/translate.rs) and compares rustc's facts with the proved ones (Testing/Real.lean). Only compiles the crates, and
# runs none of their code.
#
#   scripts/real-crates.sh FOLDER CRATE_FOLDER...     FOLDER gets the results, one file for each crate (see judge.sh)
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
out=$(realpath -m "$1"); shift
mkdir -p "$out/lists"
[[ -x $out/extract ]] || scripts/build-extract.sh "$out/extract"
KEEP=$out/lists scripts/survey.sh "$out/extract" "$@" > "$out/survey.txt"
scripts/judge.sh "$out"
cat "$out"/judged/*.txt | cut -f1 | sort | uniq -c | sort -rn
echo "refused because of:"; cat "$out"/judged/*.txt | grep "^refused" | cut -f3 | sort | uniq -c | sort -rn
