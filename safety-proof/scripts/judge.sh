#!/usr/bin/env bash
# The second half of real-crates.sh and check-project.sh: checks the functions that extract/ has translated.
#
#   scripts/judge.sh FOLDER       reads FOLDER/lists/*.json and writes FOLDER/judged/*.txt
#
# Each line there is about one function: safe (the theorem applies), differs (rustc has other facts), error (the borrow checker
# rejects it), unreachable (it is not certain that the program never gets to a place that rustc marked so), refused (the language
# does not have something in it), or stopped (it takes longer than LIMIT seconds).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
out=$(realpath "$1"); export out
mkdir -p "$out/judged" "$out/pieces"
if [[ ! -x $out/judge ]]; then
    export PATH="${LEAN_BIN:-$PWD/../verified-polonius-build/lean-4.29.0-linux/bin}:$PATH"
    log=$(lake build real-functions 2>&1) || { echo "$log"; exit 1; }
    cp .lake/build/bin/real-functions "$out/judge"
fi
# In pieces of 50 functions. If one of these takes too long, then each of its functions is checked alone.
for f in "$out"/lists/*.json; do split -l 50 -d -a 4 "$f" "$out/pieces/$(basename "$f" .json)=="; done
judge() { timeout "${LIMIT:-100}" "$out/judge" "$1" > "$1.txt"; }
check() {
    judge "$1" && return
    rm "$1.txt"; split -l 1 -d -a 2 "$1" "$1-"
    for f in "$1"-??; do printf '%s\0' "$f"; done | xargs -0 -P 4 -I{} bash -c 'alone "$1"' _ {}
    cat "$1"-??.txt > "$1.txt"
}
alone() { judge "$1" || printf 'stopped\t%s\n' "$(grep -oP '"name": *"\K[^"]*' "$1" | head -n 1)" > "$1.txt"; }
export -f judge check alone
printf '%s\0' "$out"/pieces/*==???? | xargs -0 -P "${PROCESSES:-16}" -I{} bash -c 'check "$1"' _ {}
for f in "$out"/lists/*.json; do n=$(basename "$f" .json); cat "$out/pieces/$n"==????.txt > "$out/judged/$n.txt" 2> /dev/null || true; done
rm -r "${out:?}/pieces"
