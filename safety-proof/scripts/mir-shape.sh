#!/usr/bin/env bash
# Checks on real crates what Safety/Lang.lean says about the MIR that rustc gives to the borrow checker: the result of
# a call goes to a whole variable, the variable for the result is never borrowed, and neither it nor a parameter has a
# storage statement. It also looks for
#
# * statements that use and assign the same variable, as in `x = f(move x)` or `x = (1, x.0)`. `-Zpolonius=next` would overlook the
#   use if there is a lifetime in the type, and the machine may store a part of the result before it reads the rest. Only
#   arithmetic like `x += 1` is fine;
# * something that is dropped twice without a new value or new storage in between. rustc finds out at run time whether there is still
#   something to drop, but it does not write down that something was dropped.
#
# Only compiles, and runs no code of the crates. First it makes sure that it finds everything unusual in Testing/unusual.rs.
#
#   scripts/mir-shape.sh CRATE_FOLDER...        folders with a Cargo.toml and src/lib.rs, without dependencies
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export RUSTC=${TOOLCHAIN:-$PWD/../verified-polonius-build/vp-rustc/1.101.0/toolchain/bin}/rustc RUSTC_BOOTSTRAP=1
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
export work
cat > "$work/check.py" <<'PY'
import collections, pathlib, re, sys
count = collections.Counter()
bad = []
arithmetic = r'(Add|Sub|Mul|Div|Rem|Bit(Xor|And|Or)|Shl|Shr|Eq|Ne|Lt|Le|Gt|Ge|Not|Neg)\('

def overlap(p, q): return p == q or p in q or q in p  # places as rustc writes them: `(_1.0: T)` is in `((_1.0: T).1: U)`
def local(p): return re.search(r'_(\d+)', p)[1]

def dropped_twice(name, text):
    """Follows each drop until the place gets a new value or new storage. There must be no other drop on the way."""
    blocks = {}
    for m in re.finditer(r'^    (bb\d+)(?: \(cleanup\))?: \{\n(.*?)^    \}', text, re.M | re.S):
        lines = [re.sub(r';\s*(//.*)?$', '', l).strip() for l in m[2].splitlines()]
        blocks[m[1]] = [l for l in lines if l and not l.startswith('//')]
    def targets(line): return re.findall(r'\bbb\d+\b', line.split(' -> ')[-1]) if ' -> ' in line else []
    for lines in blocks.values():
        if not lines or not (m := re.match(r'drop\((.*)\) -> ', lines[-1])): continue
        count['drops'] += 1
        place, x = m[1], local(m[1])
        seen, todo = set(), targets(lines[-1])
        while todo:
            b = todo.pop()
            if b in seen: continue
            seen.add(b)
            for line in blocks.get(b, []):
                if re.fullmatch(rf'Storage(Live|Dead)\(_{x}\)', line): break
                if (m := re.match(r'drop\((.*)\) -> ', line)) and local(m[1]) == x and overlap(m[1], place):
                    bad.append((name, f'{place} is dropped twice: {line}'))
                m = re.match(r'(.*?) = ', line)
                if m and (m[1] == place or m[1] == f'_{x}' or m[1] in place):
                    if ' -> [' in line: todo += re.findall(r'unwind: (bb\d+)', line)  # a call: no value if it panics
                    break
            else:
                if blocks.get(b): todo += targets(blocks[b][-1])

for file in pathlib.Path(sys.argv[1]).rglob('*nll.0.mir'):
    text = file.read_text(errors='replace')
    count['functions'] += 1
    head = re.search(r'^(?:const|static|promoted|fn)\b.*', text, re.M)
    fixed = {'0', *re.findall(r'[(, ]_(\d+): ', head[0] if head else '')}  # the result and the parameters
    for line in text.splitlines():
        line = line.strip()
        if m := re.match(r'_(\d+) = (.*)', line):
            count['assignments'] += 1
            value = re.sub(r'; *//.*', '', m[2])
            if re.search(rf'(?<![:\w])_{m[1]}\b', value) and not re.match(arithmetic, value):
                bad.append((file.name, line))
        if m := re.match(r'(.*?) = .*\) -> (\[return: |unwind)', line):
            count['calls'] += 1
            if not re.fullmatch(r'_\d+', m[1]): bad.append((file.name, line))
        elif m := re.match(r'.*? = &(.*)', line):
            count['borrows'] += 1
            if re.search(r'\b_0\b', m[1].split('; //')[0]): bad.append((file.name, line))
        elif m := re.match(r'Storage(?:Live|Dead)\(_(\d+)\)', line):
            count['storage statements'] += 1
            if m[1] in fixed: bad.append((file.name, line))
    dropped_twice(file.name, text)
for k, v in count.items(): print(f'{v} {k}')
print(f'{len(bad)} not as expected')
for name, line in bad[:20]: print(f'BAD {name}: {line}')
PY
dump() { # FOLDER FILE OPTIONS...
    mkdir -p "$1/out"
    "$RUSTC" --crate-name x --crate-type lib --emit=metadata --cap-lints allow -Zdump-mir=nll -Zdump-mir-dir="$1" \
        --out-dir "$1/out" "${@:3}" "$2" > "$1/log" 2>&1
}
one() { # crates that need others stop with an error, but what was checked before is still counted
    d=$work/$(basename "$1")
    edition=$(grep -m1 -oP '^edition = "\K\d+' "$1/Cargo.toml" || echo 2015)
    dump "$d" "$1/src/lib.rs" --edition "$edition" --cfg 'feature="std"' --cfg 'feature="alloc"' \
        --cfg 'feature="default"' --cfg 'feature="unicode"' || true
    python3 -I "$work/check.py" "$d" > "$d.txt" 2>&1 || echo "BAD $1: $(tail -n 1 "$d.txt")" >> "$d.txt"
    rm -rf "${d:?}"
}
export -f dump one

dump "$work/unusual" Testing/unusual.rs --edition 2021 || { cat "$work/unusual/log"; exit 1; }
python3 -I "$work/check.py" "$work/unusual" > "$work/found"
expected=$(grep -c '// unusual' Testing/unusual.rs)
[ "$(grep '^BAD' "$work/found" | grep -oP 'x\.\K\w+' | sort -u | wc -l)" = "$expected" ] && ! grep -q '^BAD x\.\(new_value\|usual\)' "$work/found" ||
    { echo "This does not find what is unusual in Testing/unusual.rs:"; cat "$work/found"; exit 1; }
rm -rf "$work/unusual" "$work/found"
echo "All $expected unusual functions in Testing/unusual.rs were found."

printf '%s\0' "$@" | xargs -0 -P "${PROCESSES:-8}" -I{} bash -c 'one "$1"' _ {}
sums=$(cat "$work"/*.txt | grep -v '^BAD' | awk '{ n = $1; $1 = ""; a[$0] += n } END { for (k in a) printf "%9d%s\n", a[k], k }' | sort -k2)
echo "$sums"
cat "$work"/*.txt | { grep '^BAD' || true; } | head -40
# nothing is as expected if there was nothing to look at
grep -q '^ *0 not as expected' <<< "$sums" && [ "$(grep -cvE '^ *0 ' <<< "$sums")" = 6 ]
