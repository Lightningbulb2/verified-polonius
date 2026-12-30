//! The result file of `docs/FORMAT.md` section 2.

use crate::oracle::Answer;
use std::fmt::Write as _;

/// Appends the block of one function.
pub fn write_block(out: &mut String, index: usize, name: &str, answer: &Answer) {
    writeln!(out, "F {index} {name}").unwrap();
    for (point, loan) in &answer.errors {
        writeln!(out, "E {point} {loan}").unwrap();
    }
    for (point, origin1, origin2) in &answer.subset_errors {
        writeln!(out, "S {point} {origin1} {origin2}").unwrap();
    }
    for (point, path) in &answer.move_errors {
        writeln!(out, "M {point} {path}").unwrap();
    }
}
