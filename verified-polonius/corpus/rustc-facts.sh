#!/usr/bin/env bash
# RUSTC_WRAPPER for building corpora: compiles a crate as cargo asked, with -Znll-facts added, packs
# the dump into $VP_FACTS_OUT/<package>-<version>@<unit hash>.vpb and deletes the raw text files.
#
#   VP_FACTS_OUT    where the per-crate bundles go
#   VP_FACTS_RAW    scratch space for the raw dumps
#   VP_FACTS_ONLY   if set, only dump these packages (space separated)
#   VP_PACK         the harness's `pack` binary
rustc=$1
shift

crate= unit=
previous=
for arg in "$@"; do
    case "$previous $arg" in
        "--crate-name "*) crate=$arg ;;
        "-C metadata="*) unit=${arg#metadata=} ;;
    esac
    previous=$arg
done

# Leave alone: cargo's own probes (no package), build scripts, and probes run by build scripts
# (cargo sets NUM_JOBS for those only).
if [[ -z ${CARGO_PKG_NAME-} || -z $crate || $crate == build_script_* || -n ${NUM_JOBS-} ]]; then
    exec "$rustc" "$@"
fi
if [[ -n ${VP_FACTS_ONLY-} && " $VP_FACTS_ONLY " != *" $CARGO_PKG_NAME "* ]]; then
    exec "$rustc" "$@"
fi

id="$CARGO_PKG_NAME-$CARGO_PKG_VERSION"
raw="$VP_FACTS_RAW/$id@$unit"
rm -rf "$raw"
mkdir -p "$raw/$id" "$VP_FACTS_OUT"
if RUSTC_BOOTSTRAP=1 "$rustc" "$@" -Znll-facts "-Znll-facts-dir=$raw/$id"; then
    "$VP_PACK" "$raw/$id" -o "$VP_FACTS_OUT/$id@$unit.vpb" --compact --jobs 4 \
        > "$VP_FACTS_OUT/$id@$unit.log" 2>&1
    rm -rf "$raw"
else
    # Dumping may be what failed (e.g. a path too long for the file system): build without it so the
    # crates that depend on this one still work, and keep a note that its facts are missing.
    rm -rf "$raw"
    echo "$id@$unit" >> "$VP_FACTS_OUT/FAILED"
    exec "$rustc" "$@"
fi
