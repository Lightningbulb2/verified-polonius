//! Which branches of the checker's C code ran, as reported by `vpraw-cov`.

use std::collections::BTreeMap;
use std::path::Path;

/// `vpraw-cov.map`: what each branch is.
pub struct Map {
    pub branches: Vec<Branch>,
}

pub struct Branch {
    /// The beginning of a function?
    pub entry: bool,
    /// C name, for example `lp_vp_VP_Exact_run_x3f`.
    pub function: String,
    /// `File.c:line`
    pub place: String,
}

impl Branch {
    /// Code of the checker itself, not a helper of the Lean runtime that was inlined into it.
    pub fn own(&self) -> bool {
        !self.place.starts_with("lean.h")
    }
}

impl Map {
    pub fn read(path: &Path) -> Result<Map, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut branches = Vec::new();
        for line in text.lines() {
            let [_, kind, function, place] = line.split_whitespace().collect::<Vec<_>>()[..] else {
                return Err(format!("{}: unexpected line {line}", path.display()));
            };
            branches.push(Branch {
                entry: kind == "f",
                function: function.to_string(),
                place: place.to_string(),
            });
        }
        Ok(Map { branches })
    }

    /// The branch at the beginning of a function.
    pub fn entry(&self, function: &str) -> Option<usize> {
        self.branches.iter().position(|b| b.entry && b.function == function)
    }
}

/// The union over many functions: bit `n` of `seen[b]` says that branch `b` once had count class `n`.
#[derive(Clone, Default)]
pub struct Seen {
    seen: Vec<u16>,
}

impl Seen {
    /// Returns how many (branch, count class) pairs are new.
    pub fn add(&mut self, coverage: &[u8]) -> usize {
        self.seen.resize(coverage.len().max(self.seen.len()), 0);
        let mut new = 0;
        for (seen, &class) in self.seen.iter_mut().zip(coverage) {
            let bit = 1 << class;
            if class != 0 && *seen & bit == 0 {
                *seen |= bit;
                new += 1;
            }
        }
        new
    }

    pub fn merge(&mut self, other: &Seen) {
        self.seen.resize(other.seen.len().max(self.seen.len()), 0);
        for (seen, other) in self.seen.iter_mut().zip(&other.seen) {
            *seen |= other;
        }
    }

    pub fn is_empty(&self) -> bool {
        self.seen.is_empty()
    }

    pub fn covered(&self, branch: usize) -> bool {
        self.seen.get(branch).is_some_and(|s| *s != 0)
    }

    /// Branches of the checker's own code: how many ran, how many there are.
    pub fn count(&self, map: &Map) -> (usize, usize) {
        let own: Vec<usize> = (0..map.branches.len()).filter(|&b| map.branches[b].own()).collect();
        (own.iter().filter(|&&b| self.covered(b)).count(), own.len())
    }

    /// The branches of its own code that never ran, by function.
    pub fn missed<'a>(&self, map: &'a Map) -> BTreeMap<&'a str, Vec<&'a str>> {
        let mut out: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (b, branch) in map.branches.iter().enumerate() {
            if branch.own() && !self.covered(b) {
                out.entry(&branch.function).or_default().push(&branch.place);
            }
        }
        out
    }
}
