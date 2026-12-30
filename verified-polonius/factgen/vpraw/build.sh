#!/usr/bin/env bash
# build.sh <lean project> <output directory> [vpraw] [checked] [cov]
#
# Builds three programs, or only those named, from the C code that Lean generated for the checker:
#   vpraw          links the object files of the project's own `vpcheck` as they are;
#   vpraw-checked  compiles the same C code again with lean.h's assertions on, so that an unchecked
#                  access (`uget`) outside an array aborts instead of reading garbage;
#   vpraw-cov      compiles it a third time so that every branch is counted. vpraw-cov.map says which
#                  function and line of the C code each branch belongs to. Skipped without addr2line.
# The Lean project itself is not modified.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$here/../../scripts/env.sh"
lean_dir="$(cd "$1" && pwd)"; mkdir -p "$2"; out="$(cd "$2" && pwd)"
shift 2; what=" ${*:-vpraw checked cov} "
build="$lean_dir/.lake/build"
[ -x "$build/bin/vpcheck" ] || { echo "no $build/bin/vpcheck: run \`lake build\` there first" >&2; exit 1; }

# The C interface is not part of vpcheck, so its C code may be missing or old: generate it here. The
# setup file says which package it belongs to; the names of all C functions depend on that.
echo '{"name": "VP.Ffi", "package": "vp", "isModule": false, "importArts": {}, "dynlibs": [], "plugins": [], "options": {}}' > "$out/Ffi.setup.json"
LEAN_PATH="$build/lib/lean" lean --setup "$out/Ffi.setup.json" -c "$out/Ffi.c" "$lean_dir/VP/Ffi.lean"

modules=$(python3 -I - "$build/bin/vpcheck.trace" <<'PY'
import json, sys
command = json.load(open(sys.argv[1]))["log"][0]["message"].split()
print(*(p.split("/ir/")[1][:-len(".c.o.export")] for p in command if p.endswith(".c.o.export") and "/ir/VP/" in p))
PY
)
# The C interface also offers both rule sets together, which vpcheck does not use.
modules+=" VP/Alpha VP/AlphaCheck"
flags=(-O3 -ffunction-sections -fdata-sections -Wno-unused-command-line-argument)

leanc "${flags[@]}" -DNDEBUG -c "$out/Ffi.c" -o "$out/Ffi.o"

if [[ $what == *" vpraw "* ]]; then
frozen=(); for m in $modules; do frozen+=("$build/ir/$m.c.o.export"); done
leanc "${flags[@]}" -DNDEBUG -c "$here/vpraw.c" -o "$out/main.o"
leanc -o "$out/vpraw" "$out/main.o" "$out/Ffi.o" "${frozen[@]}" -Wl,--gc-sections
echo "built $out/vpraw"
fi

if [[ $what == *" checked "* ]]; then
# lean.h uses our `assert`, plus one in the only unchecked accessor that has none.
mkdir -p "$out/checked/VP" "$out/checked/include/lean"
sed '/^static inline lean_object \* lean_array_uset(/,/^}/ s/^    lean_object \*\* it = .*/    assert(i < lean_array_size(r));\n&/' \
  "$(lean --print-prefix)/include/lean/lean.h" > "$out/checked/include/lean/lean.h"
grep -A3 '^static inline lean_object \* lean_array_uset(' "$out/checked/include/lean/lean.h" | grep -q assert
checked=("${flags[@]}" -UNDEBUG -include "$here/checked.h" -I "$out/checked/include")
objects=()
for m in $modules; do
  leanc "${checked[@]}" -c "$build/ir/$m.c" -o "$out/checked/$m.o"; objects+=("$out/checked/$m.o")
done
leanc "${checked[@]}" -c "$here/vpraw.c" -o "$out/checked/main.o"
leanc "${checked[@]}" -c "$out/Ffi.c" -o "$out/checked/Ffi.o"
leanc -o "$out/vpraw-checked" "$out/checked/main.o" "$out/checked/Ffi.o" "${objects[@]}" -Wl,--gc-sections
echo "built $out/vpraw-checked"
fi

[[ $what == *" cov "* ]] && command -v addr2line > /dev/null || exit 0
mkdir -p "$out/cov/VP"
echo 'src:*
fun:lp_vp_*
fun:l_VP_*' > "$out/cov/functions"
counted=(-O1 -fno-inline -g1 -DNDEBUG -ffunction-sections -fdata-sections -Wno-unused-command-line-argument)
objects=()
for m in $modules; do
  leanc "${counted[@]}" -fsanitize-coverage=trace-pc-guard,pc-table \
    -fsanitize-coverage-allowlist="$out/cov/functions" -c "$build/ir/$m.c" -o "$out/cov/$m.o"
  objects+=("$out/cov/$m.o")
done
leanc "${flags[@]}" -DNDEBUG -DVPRAW_COVERAGE -c "$here/vpraw.c" -o "$out/cov/main.o"
leanc -o "$out/vpraw-cov" "$out/cov/main.o" "$out/Ffi.o" "${objects[@]}" -Wl,--gc-sections \
  -Wl,--wrap=lp_vp_VP_Exact_slots_x3f
"$out/vpraw-cov" --list > "$out/cov/list"
paste -d' ' "$out/cov/list" <(cut -d' ' -f1 "$out/cov/list" | addr2line -f -s -e "$out/vpraw-cov" | paste -d' ' - -) \
  > "$out/vpraw-cov.map"
echo "built $out/vpraw-cov: $(wc -l < "$out/vpraw-cov.map") branches in $(grep -c ' f ' "$out/vpraw-cov.map") functions"
