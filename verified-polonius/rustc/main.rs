//! vp-rustc: the official compiler, except that a patched copy of its crate `rustc_borrowck`
//! answers the query `mir_borrowck`.
#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_session;
extern crate tikv_jemalloc_sys as _; // replaces malloc, as in the official rustc

use rustc_driver::compiler_entrypoint;
use rustc_session::config::{ErrorOutputType, Polonius};
use rustc_session::EarlyDiagCtxt;

struct Verified;

impl rustc_driver::Callbacks for Verified {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        config.opts.trimmed_def_paths = true; // rustc's own main does this too
        if let Polonius::Off = config.opts.unstable_opts.polonius {
            config.opts.unstable_opts.polonius = Polonius::Legacy;
        }
        config.override_queries = Some(|_, providers| vp_borrowck::provide(&mut providers.queries));
    }
}

fn main() -> std::process::ExitCode {
    let early_dcx = EarlyDiagCtxt::new(ErrorOutputType::default());
    rustc_driver::init_rustc_env_logger(&early_dcx);
    rustc_driver::install_ice_hook("none, this is a modified compiler", |_| ());
    rustc_driver::install_ctrlc_handler();
    let args = rustc_driver::args::raw_args(&early_dcx);
    rustc_driver::catch_with_exit_code(|| compiler_entrypoint(&args, &mut Verified))
}
