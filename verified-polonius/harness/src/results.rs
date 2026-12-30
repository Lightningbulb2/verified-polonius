//! Result files (`docs/FORMAT.md`, section 2).

use std::fmt::Write as _;
use std::io::{self, BufRead, Write};

use polonius_engine::Output;

use crate::format::VpFacts;

/// The errors of one function, sorted and without duplicates.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FnResult {
    /// (point, loan)
    pub errors: Vec<(u32, u32)>,
    /// (point, origin1, origin2)
    pub subset_errors: Vec<(u32, u32, u32)>,
    /// (point, path)
    pub move_errors: Vec<(u32, u32)>,
}

impl FnResult {
    pub fn from_output(output: &Output<VpFacts>) -> Self {
        let mut result = FnResult::default();
        for (point, loans) in &output.errors {
            result.errors.extend(loans.iter().map(|loan| (point.0, loan.0)));
        }
        for (point, pairs) in &output.subset_errors {
            result.subset_errors.extend(pairs.iter().map(|(o1, o2)| (point.0, o1.0, o2.0)));
        }
        for (point, paths) in &output.move_errors {
            result.move_errors.extend(paths.iter().map(|path| (point.0, path.0)));
        }
        result.normalize();
        result
    }

    fn normalize(&mut self) {
        self.errors.sort_unstable();
        self.errors.dedup();
        self.subset_errors.sort_unstable();
        self.subset_errors.dedup();
        self.move_errors.sort_unstable();
        self.move_errors.dedup();
    }

    /// The `E`, `S` and `M` lines.
    pub fn to_lines(&self) -> String {
        let mut text = String::new();
        for (point, loan) in &self.errors {
            writeln!(text, "E {point} {loan}").unwrap();
        }
        for (point, origin1, origin2) in &self.subset_errors {
            writeln!(text, "S {point} {origin1} {origin2}").unwrap();
        }
        for (point, path) in &self.move_errors {
            writeln!(text, "M {point} {path}").unwrap();
        }
        text
    }

    /// Adds one `E`, `S` or `M` line; false if it is not one of those.
    pub fn add_line(&mut self, line: &str) -> bool {
        let mut fields = line.split(' ');
        let tag = fields.next();
        let Some(numbers) = fields.map(|n| n.parse().ok()).collect::<Option<Vec<u32>>>() else {
            return false;
        };
        match (tag, &numbers[..]) {
            (Some("E"), &[point, loan]) => self.errors.push((point, loan)),
            (Some("S"), &[point, origin1, origin2]) => {
                self.subset_errors.push((point, origin1, origin2))
            }
            (Some("M"), &[point, path]) => self.move_errors.push((point, path)),
            _ => return false,
        }
        true
    }

    /// Whether every list is strictly increasing, as the format demands.
    pub fn is_normalized(&self) -> bool {
        self.errors.windows(2).all(|w| w[0] < w[1])
            && self.subset_errors.windows(2).all(|w| w[0] < w[1])
            && self.move_errors.windows(2).all(|w| w[0] < w[1])
    }

    pub fn is_empty(&self) -> bool {
        self.errors.is_empty() && self.subset_errors.is_empty() && self.move_errors.is_empty()
    }
}

/// What happened to one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Done(FnResult),
    /// `X <reason>`
    Skipped(String),
}

/// One block of a result file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub index: usize,
    pub name: String,
    pub outcome: Outcome,
}

impl Record {
    pub fn write(&self, out: &mut impl Write) -> io::Result<()> {
        writeln!(out, "F {} {}", self.index, self.name)?;
        match &self.outcome {
            Outcome::Done(result) => out.write_all(result.to_lines().as_bytes()),
            Outcome::Skipped(reason) => writeln!(out, "X {reason}"),
        }
    }
}

/// Reads a whole result file.
pub fn read_results(input: impl BufRead) -> io::Result<Vec<Record>> {
    let bad = |n: usize, what: &str| {
        io::Error::new(io::ErrorKind::InvalidData, format!("line {}: {what}", n + 1))
    };
    let mut records: Vec<Record> = Vec::new();
    for (n, line) in input.lines().enumerate() {
        let line = line?;
        if let Some(rest) = line.strip_prefix("F ") {
            let (index, name) = rest.split_once(' ').ok_or_else(|| bad(n, "F without a name"))?;
            let index = index.parse().map_err(|_| bad(n, "F without a function index"))?;
            let outcome = Outcome::Done(FnResult::default());
            records.push(Record { index, name: name.to_string(), outcome });
            continue;
        }
        let record = records.last_mut().ok_or_else(|| bad(n, "expected an F line first"))?;
        let understood = match (&mut record.outcome, line.strip_prefix("X ")) {
            (Outcome::Done(result), Some(reason)) if result.is_empty() => {
                record.outcome = Outcome::Skipped(reason.to_string());
                true
            }
            (Outcome::Done(result), None) => result.add_line(&line),
            _ => false,
        };
        if !understood {
            return Err(bad(n, &format!("unexpected line {line:?}")));
        }
    }
    Ok(records)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        let text = "F 0 a/b c\nE 1 2\nE 1 10\nS 0 3 4\nM 7 1\nF 1 empty\nF 2 slow\nX timeout\n";
        let records = read_results(text.as_bytes()).unwrap();
        let mut again = Vec::new();
        for r in &records {
            r.write(&mut again).unwrap();
        }
        assert_eq!(again, text.as_bytes());
        assert_eq!(records[0].name, "a/b c");
        assert_eq!(records[2].outcome, Outcome::Skipped("timeout".into()));
        assert!(matches!(&records[0].outcome, Outcome::Done(r) if r.is_normalized()));
    }

    #[test]
    fn malformed_files_are_rejected() {
        for text in ["E 1 2\n", "F 0 a\nE 1\n", "F 0 a\nQ 1 2\n", "F 0 a\nE 1 2\nX timeout\n", "F x a\n"] {
            assert!(read_results(text.as_bytes()).is_err(), "{text:?}");
        }
    }
}
