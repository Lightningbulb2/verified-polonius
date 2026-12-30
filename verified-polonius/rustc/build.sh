#!/usr/bin/env bash
# Builds vp-rustc: rustc 1.101.0 with the verified checker inside.
#
#   rustc/build.sh                then e.g.  RUSTC=.../toolchain/bin/vp-rustc cargo check
#   rustc/build.sh --compare      for compare.sh: vp-rustc-compare, which also does everything the old way
#
# Takes three parts of the official release (240 MB to download, 1.3 GB unpacked), compiles rustc's
# crate `rustc_borrowck` once more with borrowck.patch and the files of src/, and puts vp-rustc beside the
# official rustc in $VP_SCRATCH/vp-rustc/1.101.0/toolchain/bin. Nothing outside $VP_SCRATCH changes.
# Like the official compiler, this code is optimized for typical programs: borrowck.profdata says how
# often each part of it runs for them. profile.sh makes that file.
# Only for x86-64 Linux with glibc. Needs curl, patch and a C compiler (for linking).
set -euo pipefail
shopt -s nullglob
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/../scripts/env.sh"
version=$here/$VP_RUSTC
if [[ ! -d $version ]]; then echo "there is no patch for rustc $VP_RUSTC" >&2; exit 1; fi
work=$VP_SCRATCH/vp-rustc/$VP_RUSTC
tools=$work/toolchain
mkdir -p "$work/dl"

if [[ ! -e $tools/bin/rustc ]]; then
    cd "$work/dl"
    if ! sha256sum --check --status "$version/SHA256SUMS" 2> /dev/null; then
        while read -r _ file; do urls+=(-O "https://static.rust-lang.org/dist/$file"); done < "$version/SHA256SUMS"
        curl --fail --silent --show-error --location --parallel "${urls[@]}"
        sha256sum --check --quiet "$version/SHA256SUMS"
    fi
    rm -rf "$work/unpack" "$tools.new"
    mkdir "$work/unpack" "$tools.new"
    while read -r _ file; do tar -xJf "$file" -C "$work/unpack" & done < "$version/SHA256SUMS"
    wait
    # Every archive holds <archive>/<component>/{bin,lib,...}.
    for part in "$work"/unpack/*/*/lib; do cp -a "$(dirname "$part")"/* "$tools.new/"; done
    # Guix keeps libz and libgcc_s out of the default search path; its own rustdoc knows where they
    # are (its rustc is a script).
    if ! env -i "$tools.new/bin/rustc" --version > /dev/null 2>&1; then
        env -i LD_TRACE_LOADED_OBJECTS=1 "$(rustc --print sysroot)/bin/rustdoc" |
            awk '$1 ~ /^lib(z|gcc_s)\./ { print $3 }' | xargs ln -s -t "$tools.new/lib/"
        env -i "$tools.new/bin/rustc" --version > /dev/null
    fi
    # rustc-dev has a second copy of librustc_driver in the folder that cargo puts first in
    # LD_LIBRARY_PATH for build scripts, but without the libraries it needs.
    (cd "$tools.new/lib/rustlib/x86_64-unknown-linux-gnu/lib" && ln -s ../../../lib{LLVM.so,z,gcc_s}*.* .)
    rm -rf "$work/unpack" "$tools"
    mv "$tools.new" "$tools"
fi

lean_dir=${VP_LEAN_DIR:-$VP_ROOT/lean}
(cd "$lean_dir" && lake build --quiet VP:static)
# `accept` does not start Lean's runtime, because that takes a while. So the quick check must not refer to anything
# that has to be initialized.
objects=("$lean_dir"/.lake/build/ir/VP/{Quick,QuickFfi}.c.o.export)
for symbol in $(nm --undefined-only "${objects[@]}" | sed -n 's/^ *U //p' | sort -u); do
    case $symbol in
        initialize_*) ;; # only from other such functions
        lp_vp_VP_Quick_accept | mi_malloc_small | lean_dec_ref_cold | lean_inc_heartbeat | lean_usize_once_cold) ;;
        lean_big_usize_to_nat | lean_nat_big_eq | lean_internal_panic_out_of_memory) ;;
        *) echo "the quick check needs $symbol: does that work without Lean's runtime?" >&2; exit 1 ;;
    esac
done

name=vp-rustc build=$work/build tuning=(-C "profile-use=$version/borrowck.profdata")
if [[ ${1-} == --count ]]; then # for profile.sh: a compiler that writes such counts into the folder $2
    name=vp-rustc-counting build=$work/build-counting tuning=(-C "profile-generate=$2" --cfg counting)
elif [[ ${1-} == --compare ]]; then
    name=vp-rustc-compare build=$work/build-compare tuning=()
fi
rm -rf "$build"
mkdir "$build"
leanc -O3 -DNDEBUG -fPIC -DVP_USE_MALLOC -DVP_WITHOUT_INIT -DVP_INIT=initialize_vp_VP_Ffi \
    -c "$VP_ROOT/capi/vp_shim.c" -o "$build/vp_shim.o"
ar crs "$build/libvp_shim.a" "$build/vp_shim.o"

lean=$(lean --print-prefix)
export RUSTC_BOOTSTRAP=1
# The program calls 1,200 functions of rustc's library. With this relro-level, it looks for one only when it calls it,
# not for all of them whenever it starts.
compile() {
    "$tools/bin/rustc" -C opt-level=3 -C codegen-units=1 -C relro-level=partial "${tuning[@]}" -L "$build" "$@"
}

# The Rust side of the checker (the libraries are those of rust/verified-polonius/build.rs).
libs=()
for lib in vp_shim vp_VP Init leanrt c++ c++abi gmp uv; do libs+=(-l "static:-bundle=$lib"); done
for lib in gcc_s m dl pthread; do libs+=(-l "$lib"); done
dirs=()
for dir in "$tools/lib" "$lean_dir/.lake/build/lib" "$lean/lib/lean" "$lean/lib"; do dirs+=(-L "native=$dir"); done
compile "$VP_ROOT/rust/verified-polonius/src/lib.rs" --crate-name verified_polonius --edition 2021 \
    --crate-type rlib -Zcrate-attr='feature(rustc_private)' --extern polonius_engine \
    "${libs[@]}" "${dirs[@]}" --out-dir "$build"

# rustc's borrow checking crate, patched. The files of src/ are new.
crate=$tools/lib/rustlib/rustc-src/rust/compiler/rustc_borrowck
cp -r "$crate/src" "$build/src"
cp -r "$here/src/." "$build/src/"
patch --quiet --directory "$build" --strip 1 < "$version/borrowck.patch"
if [[ $name == vp-rustc-compare ]]; then
    cp "$here/compare.rs" "$build/src/"
    patch --quiet --directory "$build" --strip 1 < "$here/compare.patch"
fi
uses=()
for dep in $(sed -n '/^\[dependencies\]/,$ s/^\([a-z][a-z_-]*\) *=.*/\1/p' "$crate/Cargo.toml"); do uses+=(--extern "${dep//-/_}"); done
compile "$build/src/lib.rs" --crate-name vp_borrowck --edition 2024 --crate-type rlib \
    -Zcrate-attr='feature(rustc_private)' "${uses[@]}" --extern verified_polonius --out-dir "$build"

# The allocator in the official package is LLVM bitcode, which only the linker beside it can read. Like
# rustc itself, that linker does not find libgcc_s on Guix. The program itself always has the same address
# (`static`), so that it starts without 9,000 relocations; the libraries do not.
LD_LIBRARY_PATH="$tools/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" compile "$here/main.rs" --crate-name vp_rustc --edition 2021 \
    --extern vp_borrowck "${dirs[@]}" -C relocation-model=static \
    -Zunstable-options -C linker-features=+lld -C link-self-contained=+linker -C linker="${CC:-cc}" \
    -C link-arg='-Wl,-rpath,$ORIGIN/../lib' -o "$tools/bin/$name"

# Nobody sets up Lean's standard library in this program (VP_WITHOUT_INIT). So it must not contain any object from there
# that needs it. Those with a flag beside them, `x` and `x_once`, are made when they are used first.
if [[ $name != vp-rustc-counting ]]; then # that one also contains everything that nobody uses
    objects() { nm --defined-only "$1" 2> /dev/null | sed -n 's/^[^ ]* [bB] //p' | sort -u; }
    comm -12 <(objects "$tools/bin/$name") <(objects "$lean/lib/lean/libInit.a") > "$build/objects"
    for symbol in $(sed 's/_once$//' "$build/objects" | sort | uniq -u); do
        case $symbol in
            _G_initialized) ;; # every module has this, also those of the checker
            l_ByteArray_empty) ;; # vp_shim.c does it
            l_System_Platform_numBits | l___private_Init_Data_Repr_0__Nat_reprArray) ;; # for messages of the file system
            *) echo "the program contains $symbol: does that work without setting it up?" >&2; exit 1 ;;
        esac
    done
fi
"$tools/bin/$name" --version > /dev/null
echo "$tools/bin/$name"
