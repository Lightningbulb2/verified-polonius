//! Builds the Lean library, compiles the C shim, and links both with Lean's runtime.
use std::{env, path::PathBuf, process::Command};

fn run(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("cannot run {cmd:?}: {e}"));
    assert!(
        out.status.success(),
        "{cmd:?} failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn main() {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let root = here.join("../..");
    // VP_LEAN_DIR lets tests link another copy of the Lean project.
    let lean_dir = env::var("VP_LEAN_DIR").map(PathBuf::from).unwrap_or(root.join("lean"));
    let shim = root.join("capi/vp_shim.c");
    println!("cargo:rerun-if-env-changed=VP_LEAN_DIR");
    println!("cargo:rerun-if-changed={}", shim.display());
    println!("cargo:rerun-if-changed={}", lean_dir.join("VP").display());

    // All of these run in the folder of the Lean project, because elan looks there for the version.
    let lean = |program| {
        let mut command = Command::new(program);
        command.current_dir(&lean_dir);
        command
    };
    let prefix = PathBuf::from(run(lean("lean").arg("--print-prefix")).trim());
    run(lean("lake").arg("build").arg("VP:static"));

    let obj = out.join("vp_shim.o");
    // leanc is the C compiler shipped with Lean; it finds lean.h by itself.
    run(lean("leanc")
        .args(["-O3", "-DNDEBUG", "-fPIC", "-DVP_INIT=initialize_vp_VP", "-c"])
        .arg(&shim)
        .arg("-o")
        .arg(&obj));
    let shim_lib = out.join("libvp_shim.a");
    let _ = std::fs::remove_file(&shim_lib);
    run(Command::new("ar").arg("crs").arg(&shim_lib).arg(&obj));

    for dir in [&out, &lean_dir.join(".lake/build/lib"), &prefix.join("lib/lean"), &prefix.join("lib")] {
        println!("cargo:rustc-link-search=native={}", dir.display());
    }
    // Only Lean's core library and runtime are needed, not the Lean compiler. Its libunwind stays
    // out: it would replace the unwinder that Rust uses (libgcc_s), and then every panic aborts.
    for lib in ["vp_shim", "vp_VP", "Init", "leanrt", "c++", "c++abi", "gmp", "uv"] {
        println!("cargo:rustc-link-lib=static={lib}");
    }
    for lib in ["gcc_s", "m", "dl", "pthread"] {
        println!("cargo:rustc-link-lib={lib}");
    }
}
