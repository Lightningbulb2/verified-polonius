#!/usr/bin/env bash
# Which functions of your own cargo project pass the check of the theorem `rustc_safe`? Compiles the project with `vp-rustc`
# (Rust 1.101.0), translates each of its functions into the core language, and checks them. Libraries from elsewhere are only compiled.
#
#   scripts/check-project.sh FOLDER [OPTIONS]        OPTIONS are those of `cargo check`, such as --all-targets or --features x
#
# Like every `cargo check`, this runs the build scripts and procedural macros of the project and of its libraries. It writes nothing
# into the project, except that cargo makes a Cargo.lock if there is none. It needs cargo and gcc. On Guix:
#
#   guix shell gcc-toolchain rust:cargo -- scripts/check-project.sh FOLDER
#
# CARGO, CC, TOOLCHAIN and LEAN_BIN name other programs than those that it finds. LIMIT: the seconds for one function (100).
set -euo pipefail
if [[ $# == 0 || $1 == -* ]]; then sed -n '2,/^set/{/^set/!s/^# \{0,1\}//p}' "$0"; exit 2; fi
project=$(cd "$1" && pwd); shift
[[ -f $project/Cargo.toml ]] || { echo "There is no Cargo.toml in $project" >&2; exit 2; }
cd "$(dirname "${BASH_SOURCE[0]}")/.."
build=$PWD/../verified-polonius-build
export PATH="$PATH:${LEAN_BIN:-$build/lean-4.29.0-linux/bin}"
export TOOLCHAIN=$(realpath "${TOOLCHAIN:-$build/vp-rustc/1.101.0/toolchain/bin}")
cargo=${CARGO:-$(command -v cargo)} || { echo "cargo is missing. On Guix: guix shell gcc-toolchain rust:cargo -- $0 $project" >&2; exit 2; }
linker=${CC:-$(command -v gcc || command -v cc)} || { echo "gcc is missing" >&2; exit 2; }
work=$(mktemp -d); trap 'rm -rf "${work:?}"' EXIT
export work; mkdir "$work/lists"

# the two programs behind this; they are only built again if something has changed
lake build real-functions > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
export extract=$PWD/.lake/build/bin/extract
if [[ ! -x $extract || -n $(find extract "$TOOLCHAIN/rustc" -newer "$extract") ]]; then CC=$linker scripts/build-extract.sh "$extract"; fi

# Types of a library with private fields are unknown to the check. But those of the project itself are all written out.
EXTRACT_OPEN=$(cd "$project" && "$cargo" metadata --no-deps --format-version 1 | python3 -I -c 'import json, sys
print(",".join(sorted({t["name"].replace("-", "_") for p in json.load(sys.stdin)["packages"] for t in p["targets"]})))')
export EXTRACT_OPEN

# cargo calls this for the crates of the project, and "$@" is the call of vp-rustc. Before it, the tool translates the functions. It
# is made from today's rustc, so it complains about what only Polonius accepts, but it still writes down everything.
cat > "$work/look" <<'LOOK'
#!/usr/bin/env bash
name=; args=()
for ((i = 2; i <= $#; i++)); do
    case ${!i} in
        --crate-name) i=$((i + 1)); name=${!i}; args+=(--crate-name "$name") ;;
        --out-dir) i=$((i + 1)) ;;
        --emit=*) ;;
        *) args+=("${!i}") ;;
    esac
done
case $name in '' | ___ | build_script_*) exec "$@" ;; esac
one=$(mktemp -d "$work/lists/$name=XXXXXX")
EXTRACT_OUT=$one.json RUSTC_BOOTSTRAP=1 "$extract" "${args[@]}" --emit=metadata --out-dir "$one" > "$one.log" 2>&1 || true
rm -r "${one:?}"
exec "$@"
LOOK
chmod +x "$work/look"
# rustc cannot write down its facts and prepare for the next time in one go, so not incremental
(cd "$project" && RUSTC=$TOOLCHAIN/vp-rustc RUSTC_WORKSPACE_WRAPPER=$work/look CARGO_TARGET_DIR=$work/target CARGO_INCREMENTAL=0 \
    CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=$linker "$cargo" check "$@")
if grep -l 'panicked at' "$work"/lists/*.log > "$work/crashed" 2> /dev/null; then
    echo "The tool that translates the functions crashed, so some are missing here:"
    while read -r log; do grep -m 1 -A 1 'panicked at' "$log"; done < "$work/crashed"
fi
find "$work/lists" -name '*.json' -empty -delete
[[ -n $(find "$work/lists" -name '*.json') ]] || { echo "There are no functions in this project."; exit 0; }
echo "Checking the functions. This names those that take longer than two seconds:"
scripts/judge.sh "$work"
python3 -I - "$work" <<'PY'
import collections, json, pathlib, sys
unsafe = {'unsafe', 'call of an unsafe function', 'raw pointer followed'}
words = {'unreachable': 'rustc marked a place in it as unreachable, and the check does not see why',
         'stopped': 'the check takes too long', 'error': 'the borrow checker does not accept it', 'differs': 'rustc has other facts',
         'differs, but safe': 'rustc has other facts', 'no value': 'it is not certain that everything has a value',
         'variant': 'it is not certain which variant an enum has', 'storage': 'it is not certain that a variable has no storage'}
remarks = {'the function around it has to prove relations': 'a closure that needs a relation between lifetimes: what calls it has to prove it',
           'drop of a library type that promises not to use a lifetime': 'drops something of a library after the end of a lifetime in its type',
           'drop behind a reference, without its code': 'the code is left out that runs when `*r = x` drops the old value'}
only = 'Today\'s borrow checker rejects it, Polonius does not'
work = pathlib.Path(sys.argv[1])
crates = collections.defaultdict(dict)  # a crate is compiled more than once if there are tests
for file in sorted((work / 'lists').glob('*.json')):
    functions = crates[file.stem.rsplit('=', 1)[0]]
    rejected = {f['name'] for f in map(json.loads, file.read_text(errors='replace').splitlines()) if f['rejected']}
    for line in (work / 'judged' / f'{file.stem}.txt').read_text(errors='replace').splitlines():
        word, name, what, _, remark = (line.split('\t') + [''] * 5)[:5]
        if word == 'safe': good, why = True, [remarks.get(r, r) for r in remark.split('; ') if r]
        elif word == 'refused' and set(what.split('; ')) & unsafe: good, why = False, ['`unsafe` code, or a call of an unsafe function']
        elif word == 'refused': good, why = False, [f'not in the core language: {what}']
        else: good, why = False, [words.get(word, word)]
        if name not in functions or not good: functions[name] = (good, why, name in rejected)
for crate, functions in crates.items():
    print(f'\n{crate}: {sum(good for good, _, _ in functions.values())} of {len(functions)} functions pass')
    groups = collections.defaultdict(list)
    for name, (good, why, rejected) in functions.items():
        if good and rejected: groups[0, only].append(name)
        for w in why: groups[1 + good, w].append(name)
    for (kind, why), names in sorted(groups.items()):
        print(f'  {("pass", "do not pass", "pass, with a remark")[kind]}: {why}')
        for name in names: print(f'    {name}')
every = [good for functions in crates.values() for good, _, _ in functions.values()]
print(f'''
All together, {sum(every)} of {len(every)} functions pass ({100 * sum(every) // max(len(every), 1)} %).

What this means: a program never goes wrong if each of its functions passes this check. Types and functions of libraries count
as unknown here: whatever is put in their place has to pass, too. The real `Vec`, for example, contains `unsafe` code, and about
that this says nothing. "Real functions" in README.md has the details, also about the remarks.''')
PY
