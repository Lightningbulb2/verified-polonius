#!/usr/bin/env bash
# Checks the whole proof again, from nothing. Takes about a minute.
#
#   scripts/audit.sh
#
# 1. No file of the proof contains a word that leaves a gap, adds an assumption or lets other code
#    run in place of the code that was proved.
# 2. Everything compiles in a fresh copy.
# 3. Nothing depends on an assumption beyond Lean's three standard axioms.
# 4. `leanchecker` replays every proof in a new kernel. This finds what steps 1 to 3 cannot: a
#    file can hand the kernel's work in without having it checked. As a test of the test, one such
#    false theorem is planted, and it must be found.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
fail() { echo "FAILED: $*" >&2; exit 1; }

cd "$VP_ROOT/lean"
words='sorry|admit|axiom|native_decide|bv_decide|ofReduceBool|implemented_by|extern|unsafe|partial'
words+='|opaque|csimp|skipKernelTC|addDecl|run_cmd|run_elab|run_meta|run_tac|initialize|elab'
if grep -nwE "$words" VP/*.lean VP.lean; then fail "the words above do not belong in the proof"; fi
echo "1. $(cat VP/*.lean | wc -l) lines in $(ls VP/*.lean | wc -l) files, no forbidden word"

mkdir "$work/lean"
cp -r VP VP.lean Main.lean OutlineTestMain.lean Audit.lean lakefile.toml lake-manifest.json lean-toolchain "$work/lean/"
cd "$work/lean"
lake build VP vpcheck outlinetest > "$work/build.log" 2>&1 || { cat "$work/build.log"; fail "does not compile"; }
if grep -E "^(warning|error)" "$work/build.log"; then fail "the compiler complains"; fi
echo "2. compiled from scratch, no warnings"

lake env lean Audit.lean > "$work/axioms.log" 2>&1 || { cat "$work/axioms.log"; fail "audit"; }
grep -q '; 0 declarations use other axioms' "$work/axioms.log" || { cat "$work/axioms.log"; fail "axioms"; }
echo "3. $(grep -oE '[0-9]+ theorems checked; .*' "$work/axioms.log")"

export LEAN_PATH=$PWD/.lake/build/lib/lean
replay() { leanchecker "$1" > "$work/$1.log" 2>&1; }
export -f replay; export work
printf 'VP.%s\n' $(basename -s .lean VP/*.lean) |
    xargs -P 8 -I{} bash -c 'replay {} || { echo "{}:"; cat "$work/{}.log"; exit 1; }' ||
    fail "leanchecker rejects a proof"
cat > Planted.lean <<'LEAN'
import Lean
set_option debug.skipKernelTC true in
run_elab Lean.addDecl (.thmDecl
  { name := `planted, levelParams := [], type := .const ``False [], value := .const ``True.intro [] })
LEAN
lean -o .lake/build/lib/lean/Planted.olean Planted.lean || fail "could not plant the false theorem"
if replay Planted; then fail "leanchecker did not notice a false theorem"; fi
echo "4. every proof replayed by leanchecker, which also found the planted false theorem"

echo
echo "What is proved:"
awk '/^theorem (check_|checkBoth_|accept_sound|suspected|errors_|relations_|no_errors|describes_iff)/ { on = 1 }
     on { s = $0; sub(/ :=( by)?$/, "", s); print "    " s }
     / :=( by)?$/ { on = 0 }' VP/{Check,AlphaCheck,QuickScope,Split,OutlineTest}.lean
