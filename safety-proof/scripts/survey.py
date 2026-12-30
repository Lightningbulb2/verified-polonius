"""Sums up what extract/main.rs wrote for each function: see survey.sh."""
import collections, json, pathlib, sys

functions, crates, whole = [], 0, 0
for folder in sorted(pathlib.Path(sys.argv[1]).iterdir()):
    file = folder / 'functions'
    if not file.exists() or not file.stat().st_size: continue
    crates += 1
    whole += (folder / 'ok').exists()
    for line in file.read_text(errors='replace').strip().split('\n'):
        f = json.loads(line)
        f['crate'] = folder.name
        f['why'] = {('type of a library' if w.startswith('type of a library') else w) for w in f['why']}
        f['libs'] = {w for w in json.loads(line)['why'] if w.startswith('type of a library')}
        functions.append(f)

n = len(functions)
covered = [f for f in functions if not f['why']]
print(f'{crates} crates ({whole} compile completely), {n} functions, {sum(f["nodes"] for f in functions)} nodes')
print(f'covered now: {len(covered)} ({100 * len(covered) / max(n, 1):.1f} %), with a loan: {sum(f["loans"] > 0 for f in covered)}')

count, alone = collections.Counter(), collections.Counter()
for f in functions:
    count.update(f['why'])
    if len(f['why']) == 1: alone.update(f['why'])
print('\nreason: functions with it, functions with nothing else')
for w, k in count.most_common(): print(f'  {k:7} {alone[w]:7}  {w}')

libs = collections.Counter(w for f in functions for w in f['libs'])
print('\nlibrary types')
for w, k in libs.most_common(12): print(f'  {k:7}  {w}')

# Which extension next? Small things are taken as given.
small = {w for w in count if w.startswith('small')} | {'derived'}
have = set(small)
rest = [f['why'] - have for f in functions]
print(f'\nwith all the small things: {sum(not r for r in rest)} ({100 * sum(not r for r in rest) / max(n, 1):.1f} %)')
while any(rest):
    gain = collections.Counter()
    for r in rest:
        if len(r) == 1: gain.update(r)
    if not gain: # nothing is missing alone: take what is missing most often
        gain = collections.Counter(w for r in rest for w in r)
    w = max(sorted(gain), key=gain.__getitem__)
    have.add(w)
    rest = [r - {w} for r in rest]
    k = sum(not r for r in rest)
    print(f'  + {w}: {k} ({100 * k / n:.1f} %)')
    if len(have) - len(small) > 14: break
