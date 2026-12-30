//! `vph`: the baseline harness.
//!
//! * [`format`]  - fact bundles (`*.vpb`) and the plain `u32` atoms the official engine runs on
//! * [`dump`]    - reading rustc's `-Znll-facts` text dumps, rebuilding rustc's integer ids
//! * [`results`] - result files (`*.res`): writing, reading, comparing
//! * [`cli`]     - the tiny argument parser and CSV helpers shared by the binaries
//!
//! The formats are specified in `docs/FORMAT.md`.

pub mod cli;
pub mod dump;
pub mod format;
pub mod results;
