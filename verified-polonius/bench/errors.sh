#!/usr/bin/env bash
# The work for programs with very many mistakes: puts one into every second place of real packages where that is
# possible (see rustc/insert-errors.sh), and compares the work that rustc and vp-rustc have with each library then.
# Needs rustc/build.sh.
#
#   bench/errors.sh [mini|crates] [ends|borrows]      default: mini ends (`crates` takes some 20 minutes)
#
# It counts instructions with `perf` (or the program that PERF names), because times differ from run to run. JOBS=N
# limits the compilers that run at once.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
bin=$VP_SCRATCH/vp-rustc/$VP_RUSTC/toolchain/bin
if [[ ! -x $bin/vp-rustc ]]; then echo "run rustc/build.sh first" >&2; exit 1; fi
perf=$(command -v "${PERF:-perf}") || { echo "needs perf" >&2; exit 1; }
work=$(mktemp -d "$VP_SCRATCH/errors.XXXXXX"); trap 'rm -rf "$work"' EXIT
mkdir "$work/counts"

# In place of a compiler: runs both.
cat > "$work/both" <<END
#!/bin/sh
out=\$(mktemp -d "$work/counts/XXXXXXXXXX")
echo "\$CARGO_PKG_NAME \$CARGO_PKG_VERSION" > "\$out/name"
echo "\$PWD \$*" > "\$out/call"
"$perf" stat -x ';' -o "\$out/rustc" -e instructions:u "$bin/rustc" "\$@" > /dev/null 2>&1
exec "$perf" stat -x ';' -o "\$out/vp-rustc" -e instructions:u "$bin/vp-rustc" "\$@"
END
chmod +x "$work/both"
bash "$here/../rustc/insert-errors.sh" "${1:-mini}" "${2:-ends}" 0.5 1 "$work/both" > "$work/log"
python3 -I "$here/errors.py" "$work/counts"
