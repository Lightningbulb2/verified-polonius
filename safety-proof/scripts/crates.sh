#!/usr/bin/env bash
# Lists the crates in a cargo registry that can be compiled alone: they have a src/lib.rs, are no procedural macros, and
# need no other crate, except for optional features and for some targets. Of each crate it takes the last version, in
# alphabetical order. For scripts/real-crates.sh.
#
#   scripts/crates.sh [REGISTRY]        default: ~/.cargo/registry/src
set -euo pipefail
exec python3 -I - "${1:-$HOME/.cargo/registry/src}" <<'PY'
import sys, glob, os, re, tomllib
last = {}
for d in sorted(glob.glob(sys.argv[1] + '/*/*/')):
    if not os.path.exists(d + 'src/lib.rs'): continue
    try: t = tomllib.load(open(d + 'Cargo.toml', 'rb'))
    except Exception: continue
    if t.get('lib', {}).get('proc-macro') or t.get('lib', {}).get('proc_macro'): continue
    needs = [k for k, v in t.get('dependencies', {}).items() if not (isinstance(v, dict) and v.get('optional'))]
    if not needs: last[re.sub(r'-\d+\.\d+\.\d+.*$', '', os.path.basename(d[:-1]))] = d[:-1]
for d in sorted(last.values()): print(d)
PY
