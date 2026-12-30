//! Runs the three official algorithms and the oracle on one function and names every way in which
//! they differ from the official Naive algorithm.

use crate::engine;
use crate::facts::Facts;
use crate::oracle::{self, Answer};
use polonius_engine::Algorithm;
use std::collections::BTreeSet;

pub struct Comparison {
    pub naive: Result<Answer, String>,
    pub oracle: Answer,
    pub opt: Result<Answer, String>,
    pub hybrid: Result<Answer, String>,
}

pub fn compare(f: &Facts) -> Comparison {
    let facts = engine::to_all_facts(f);
    Comparison {
        naive: engine::run(&facts, Algorithm::Naive),
        oracle: oracle::evaluate(f),
        opt: engine::run(&facts, Algorithm::DatafrogOpt),
        hybrid: engine::run(&facts, Algorithm::Hybrid),
    }
}

impl Comparison {
    /// One entry per kind of disagreement, for example "Hybrid misses subset_errors".
    pub fn disagreements(&self) -> Vec<String> {
        let naive = match &self.naive {
            Ok(naive) => naive,
            Err(_) => return vec!["Naive panics".to_string()],
        };
        let mut out = differences("oracle", naive, &self.oracle);
        for (who, answer) in [("DatafrogOpt", &self.opt), ("Hybrid", &self.hybrid)] {
            match answer {
                Ok(answer) => out.extend(differences(who, naive, answer)),
                Err(_) => out.push(format!("{who} panics")),
            }
        }
        out
    }
}

/// How `other` differs from the reference answer.
pub fn differences(who: &str, reference: &Answer, other: &Answer) -> Vec<String> {
    fn kind<T: Ord>(
        out: &mut Vec<String>,
        who: &str,
        what: &str,
        reference: &BTreeSet<T>,
        other: &BTreeSet<T>,
    ) {
        if reference.difference(other).next().is_some() {
            out.push(format!("{who} misses {what}"));
        }
        if other.difference(reference).next().is_some() {
            out.push(format!("{who} invents {what}"));
        }
    }
    let mut out = Vec::new();
    kind(&mut out, who, "errors", &reference.errors, &other.errors);
    kind(&mut out, who, "subset_errors", &reference.subset_errors, &other.subset_errors);
    kind(&mut out, who, "move_errors", &reference.move_errors, &other.move_errors);
    out
}
