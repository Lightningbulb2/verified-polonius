#!/usr/bin/env bash
# hybrid.sh [vpcheck]
#
# Shows a case in which the official `Hybrid` algorithm misses an error that the official `Naive` and
# `DatafrogOpt` algorithms report, next to the answer of the verified checker. The official algorithms
# are run by the project's own harness (`official`), on the three functions of the .txt files here.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$here/../../scripts/env.sh"
official="$CARGO_TARGET_DIR/release/official"
vpcheck="${1:-$VP_SCRATCH/fuzz-work/lean/.lake/build/bin/vpcheck}" # the one that fuzz.sh built
[ -x "$vpcheck" ] || { echo "no $vpcheck: run factgen/fuzz.sh first, or name a vpcheck" >&2; exit 1; }
[ -x "$official" ] || (cd "$VP_ROOT/harness" && cargo build --release)
dir="$(mktemp -d "$VP_SCRATCH/hybrid.XXXXXX")"; trap 'rm -rf "$dir"' EXIT

cat "$here"/hybrid-{missing-placeholder,shared-placeholder,regular-placeholders}.txt
python3 -I "$here/bundle.py" "$dir/x.vpb" \
  "$here"/hybrid-{missing-placeholder,shared-placeholder,regular-placeholders}.txt
for algo in naive opt hybrid li; do
  "$official" "$dir/x.vpb" --algo "$algo" --results "$dir/$algo.res" > /dev/null
done
"$vpcheck" "$dir/x.vpb" --results "$dir/vpcheck.res" > /dev/null

python3 -I - "$dir" <<'PY'
import sys
columns = [("Naive", "naive"), ("DatafrogOpt", "opt"), ("Hybrid", "hybrid"),
           ("pre-pass of Hybrid", "li"), ("vpcheck", "vpcheck")]
answers = {}
for title, file in columns:
    for line in open(f"{sys.argv[1]}/{file}.res"):
        if line.startswith("F "):
            name = line.split()[2]
            answers.setdefault(name, {})[title] = []
        else:
            answers[name][title].append(line.strip())
print()
print(f"{'':30}" + "".join(f"{title:20}" for title, _ in columns))
for name, row in answers.items():
    print(f"{name:30}" + "".join(f"{', '.join(row[title]) or '-':20}" for title, _ in columns))
print("""
`S 0 1 0`: at point 0, origin 1 flows into origin 0 although no such bound was declared.

Why (vendor/polonius-engine/src/output):
  mod.rs:304-323  Hybrid first runs a pre-pass; if that suspects nothing, it reports nothing.
  location_insensitive.rs:105-120  The pre-pass suspects origin 1 only if a `placeholder` loan of
      origin 1 reaches origin 0 and origin 0 is not known to contain that loan. Without a
      `placeholder` fact there is no loan to follow; if both share a loan, origin 0 knows it already.
  naive.rs and datafrog_opt.rs never read `placeholder`.""")
PY
