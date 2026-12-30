fn main() { println!("cargo:rustc-env=GREETING=hello"); println!("cargo:rerun-if-changed=build.rs"); }
