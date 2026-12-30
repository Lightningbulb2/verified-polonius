#!/usr/bin/env bash
# Checks the whole proof again, from nothing: this project, and what it uses of ../verified-polonius (which is
# only read). Takes about half a minute.
#
#   scripts/audit.sh
#
# 1. No file of the proof contains a word that leaves a gap, adds an assumption or lets other code run in place
#    of the code that was proved.
# 2. Everything compiles in a fresh copy.
# 3. Nothing depends on an assumption beyond Lean's three standard axioms.
# 4. `leanchecker` replays every proof in a new kernel. As a test of the test, a false theorem is planted that
#    was never checked, and it must be found.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root=$PWD
export PATH="${LEAN_BIN:-$root/../verified-polonius-build/lean-4.29.0-linux/bin}:$PATH"
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
fail() { echo "FAILED: $*" >&2; exit 1; }

words='sorry|admit|axiom|native_decide|bv_decide|ofReduceBool|implemented_by|extern|unsafe|partial'
words+='|opaque|csimp|skipKernelTC|addDecl|run_cmd|run_elab|run_meta|run_tac|initialize|elab|debug'
if grep -nwE "$words" Safety/*.lean Safety.lean; then fail "the words above do not belong in the proof"; fi
echo "1. $(cat Safety/*.lean | wc -l) lines in $(ls Safety/*.lean | wc -l) files, no forbidden word"

mkdir -p "$work/safety/deps/vp"
cp -r Safety Safety.lean Testing Audit.lean lakefile.toml lake-manifest.json lean-toolchain "$work/safety/"
for file in VP VP.lean Main.lean OutlineTestMain.lean lakefile.toml lake-manifest.json lean-toolchain; do
    cp -rL "deps/vp/$file" "$work/safety/deps/vp/$file"
done
cd "$work/safety"
lake build Safety Testing > "$work/build.log" 2>&1 || { cat "$work/build.log"; fail "does not compile"; }
if grep -E "^(warning|error)" "$work/build.log"; then fail "the compiler complains"; fi
echo "2. compiled from scratch, no warnings"

# Steps 3 and 4 do not depend on each other, so they run at the same time.
lake env lean Audit.lean > "$work/axioms.log" 2>&1 & axioms=$!

export LEAN_PATH=$PWD/.lake/build/lib/lean:$PWD/deps/vp/.lake/build/lib/lean work
replay() { leanchecker "$1" > "$work/$1.log" 2>&1; }
export -f replay
modules=$( (cd .lake/build/lib/lean; find Safety -name '*.olean'; cd "$work/safety/deps/vp/.lake/build/lib/lean"
            find VP -name '*.olean') | sed 's/\.olean$//; s|/|.|g')
printf '%s\n' $modules | xargs -P 16 -I{} bash -c 'replay {} || { echo "{}:"; cat "$work/{}.log"; exit 1; }' ||
    fail "leanchecker rejects a proof"
cat > Planted.lean <<'LEAN'
import Lean
set_option debug.skipKernelTC true in
run_elab Lean.addDecl (.thmDecl
  { name := `planted, levelParams := [], type := .const ``False [], value := .const ``True.intro [] })
LEAN
lean -o .lake/build/lib/lean/Planted.olean Planted.lean || fail "could not plant the false theorem"
if replay Planted; then fail "leanchecker did not notice a false theorem"; fi

wait "$axioms" || { cat "$work/axioms.log"; fail "audit"; }
[[ $(grep -c '; 0 declarations use other axioms' "$work/axioms.log") = 2 ]] || { cat "$work/axioms.log"; fail "axioms"; }
grep -oE '(Safety|VP): [0-9]+ theorems checked; .*' "$work/axioms.log" | sed 's/^/3. /'
echo "4. $(wc -w <<< "$modules") files replayed by leanchecker, which also found the planted false theorem"

echo
echo "What is proved:"
awk '/^theorem / { on = 1 } on { s = $0; sub(/ := by$/, "", s); sub(/ :=$/, "", s); print "    " s } / := by$| :=$/ { on = 0 }' \
    "$root/Safety/Main.lean" "$root/Safety/Library.lean"
