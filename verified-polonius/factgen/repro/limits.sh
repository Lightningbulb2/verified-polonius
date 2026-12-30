#!/usr/bin/env bash
# limits.sh [vpcheck]
#
# Two inputs that rustc does not produce and on which the verified checker is right but slow or big:
#   1. a long straight line of points whose edges are listed in an unlucky order,
#   2. a tiny function that declares many ids.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$here/../../scripts/env.sh"
official="$CARGO_TARGET_DIR/release/official"
vpcheck="${1:-$VP_SCRATCH/fuzz-work/lean/.lake/build/bin/vpcheck}" # the one that fuzz.sh built
[ -x "$vpcheck" ] || { echo "no $vpcheck: run factgen/fuzz.sh first, or name a vpcheck" >&2; exit 1; }
[ -x "$official" ] || (cd "$VP_ROOT/harness" && cargo build --release)
dir="$(mktemp -d "$VP_SCRATCH/limits.XXXXXX")"; trap 'rm -rf "$dir"' EXIT
ulimit -c 0; ulimit -v 16000000
python3 -I - "$here/bundle.py" "$vpcheck" "$official" "$dir" <<'PY'
import os, random, subprocess, sys, time
bundler, vpcheck, official, folder = sys.argv[1:]

def bundle(name, counts, rows):
    counts = " ".join(f"{k}={v}" for k, v in zip("points origins loans vars paths".split(), counts))
    with open(f"{folder}/x.txt", "w") as f:
        print(f"function {name} {counts}", *rows, "end", sep="\n", file=f)
    subprocess.run([sys.executable, "-I", bundler, f"{folder}/x.vpb", f"{folder}/x.txt"], check=True)

def run(command, result):
    """Seconds, peak memory in MB, and the result file (None: no answer)."""
    target = f"{folder}/{result}.res"
    if os.path.exists(target):
        os.remove(target)
    started = time.time()
    p = subprocess.Popen(["timeout", "60", *command, "--results", target],
                         stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    message = p.stderr.read().decode().strip()
    _, status, usage = os.wait4(p.pid, 0)
    answer = open(target).read() if status == 0 else None
    return time.time() - started, usage.ru_maxrss / 1024, answer, message

def edges(n, order):
    e = [(i, i + 1) for i in range(n - 1)]
    if order == "listed backwards":
        e.reverse()
    if order == "shuffled":
        random.Random(1).shuffle(e)
    return e

print("1. A loan and a move at the first of n points in a line, both noticed at the last: seconds")
print(f"{'n':>7}  {'edges':18}{'vpcheck':>9}{'Naive':>9}{'Hybrid':>9}  same answers")
for n in (5000, 10000, 20000):
    for order in ("in order", "listed backwards", "shuffled"):
        last = n - 1
        bundle("line", (n, 2, 1, 1, 1), [f"cfg_edge({a}, {b})" for a, b in edges(n, order)] + [
            "loan_issued_at(0, 0, 0)", "subset_base(0, 1, 0)", f"loan_invalidated_at({last}, 0)",
            f"var_used_at(0, {last})", "use_of_var_derefs_origin(0, 1)",
            "path_moved_at_base(0, 0)", f"path_accessed_at_base(0, {last})"])
        x = f"{folder}/x.vpb"
        ours = run([vpcheck, x], "vpcheck")
        naive = run([official, x, "--algo", "naive"], "naive")
        hybrid = run([official, x, "--algo", "hybrid"], "hybrid")
        same = ours[2] is not None and ours[2] == naive[2] == hybrid[2]
        print(f"{n:7}  {order:18}{ours[0]:9.2f}{naive[0]:9.2f}{hybrid[0]:9.2f}  {same}", flush=True)

print("\n2. One loan error and one move error at 2 points, and a header that declares more ids than used")
rows = ["loan_issued_at(0, 0, 0)", "cfg_edge(0, 1)", "loan_invalidated_at(1, 0)", "var_used_at(0, 1)",
        "use_of_var_derefs_origin(0, 0)", "path_moved_at_base(0, 0)", "path_accessed_at_base(0, 1)"]
for i, what in enumerate("points origins loans vars paths".split()):
    for n in (10**6, 10**7, 10**8):
        counts = [2, 1, 1, 1, 1]
        counts[i] = n
        bundle("tiny", counts, rows)
        seconds, memory, answer, message = run([vpcheck, f"{folder}/x.vpb"], "vpcheck")
        right = answer == "F 0 tiny\nE 1 0\nM 1 0\n"
        print(f"{what:8}{n:>11}: {seconds:6.2f} s {memory:7.0f} MB  "
              + ("right" if right else f"no answer: {message[:60]}" if answer is None else "WRONG"), flush=True)
PY
