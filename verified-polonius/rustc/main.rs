//! vp-rustc: the official compiler, except that a patched copy of its crate `rustc_borrowck`
//! answers the query `mir_borrowck`.
#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_session;
extern crate tikv_jemalloc_sys as _; // replaces malloc, as in the official rustc

mod dladdr;
mod realpath;

use std::ffi::{c_int, c_void};
use std::io::Write;
use std::process::ExitCode;

use rustc_driver::compiler_entrypoint;
use rustc_session::config::{ErrorOutputType, Polonius};
use rustc_session::EarlyDiagCtxt;

/// The official compiler with another borrow checker.
#[derive(Default)]
struct Verified {
    /// Whether no code is generated, as in `cargo check`.
    only_checks: bool,
}

impl rustc_driver::Callbacks for Verified {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        self.only_checks = !config.opts.output_types.should_codegen();
        config.opts.trimmed_def_paths = true; // rustc's own main does this too
        if let Polonius::Off = config.opts.unstable_opts.polonius {
            config.opts.unstable_opts.polonius = Polonius::Legacy;
        }
        config.override_queries = Some(|_, providers| vp_borrowck::provide(&mut providers.queries));
    }
}

fn main() -> ExitCode {
    let early_dcx = EarlyDiagCtxt::new(ErrorOutputType::default());
    rustc_driver::init_rustc_env_logger(&early_dcx);
    rustc_driver::install_ice_hook("none, this is a modified compiler", |_| ());
    rustc_driver::install_ctrlc_handler();
    let args = rustc_driver::args::raw_args(&early_dcx);
    let mut compiler = Verified::default();
    let code = rustc_driver::catch_with_exit_code(|| compiler_entrypoint(&args, &mut compiler));
    if compiler.only_checks && !cfg!(counting) {
        match code {
            ExitCode::SUCCESS => leave(0),
            ExitCode::FAILURE => leave(1),
            _ => (),
        }
    }
    code
}

/// Ends the program without the destructors of its libraries. Most of them belong to LLVM, which has done nothing.
fn leave(code: c_int) -> ! {
    extern "C" {
        fn fflush(file: *mut c_void) -> c_int;
        fn _exit(code: c_int) -> !;
    }
    let _ = std::io::stdout().flush();
    // SAFETY: null means all files of the C library. Then everything is written.
    unsafe {
        fflush(std::ptr::null_mut());
        _exit(code)
    }
}
