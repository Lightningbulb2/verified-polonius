//! What the Lean checker is given: tables of bytes. Unlike [`Facts`] this may be malformed, with ids
//! that are out of range and bytes after the last whole row.

use crate::facts::{parse_rows, Dom, Facts, RELATIONS};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Input {
    /// The whole rows. Ids may be anything.
    pub f: Facts,
    /// `(relation, bytes)`: an incomplete row at the end of a table.
    pub tails: Vec<(usize, Vec<u8>)>,
}

impl From<Facts> for Input {
    fn from(f: Facts) -> Input {
        Input { f, tails: Vec::new() }
    }
}

impl Input {
    /// `Facts.WF` of `lean/VP/Spec.lean`: every id is below its count. `placeholder` does not matter,
    /// because the rules never read it.
    pub fn well_formed(&self) -> bool {
        RELATIONS.iter().enumerate().all(|(r, (name, columns))| {
            *name == "placeholder"
                || self
                    .f
                    .words(r)
                    .iter()
                    .enumerate()
                    .all(|(i, &word)| word < self.f.count(columns[i % columns.len()]))
        })
    }

    /// The request that `vpraw` reads.
    pub fn request(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for dom in [Dom::Point, Dom::Origin, Dom::Loan, Dom::Var, Dom::Path] {
            out.extend(self.f.count(dom).to_le_bytes());
        }
        for r in 0..RELATIONS.len() {
            let mut table: Vec<u8> =
                self.f.words(r).into_iter().flat_map(|w| w.to_le_bytes()).collect();
            for (relation, bytes) in &self.tails {
                if *relation == r {
                    table.extend(bytes);
                }
            }
            out.extend((table.len() as u32).to_le_bytes());
            out.extend(table);
        }
        out
    }

    /// Readable form, understood by [`Input::parse`]: that of `Facts`, and `tail` lines.
    pub fn to_text(&self) -> String {
        let text = self.f.to_text();
        let mut out = text.strip_suffix("end\n").unwrap().to_string();
        for (r, bytes) in &self.tails {
            let bytes: Vec<String> = bytes.iter().map(|b| format!("{b:02x}")).collect();
            out += &format!("  tail {} {}\n", RELATIONS[*r].0, bytes.join(" "));
        }
        out + "end\n"
    }

    pub fn parse(text: &str) -> Result<Vec<Input>, String> {
        Ok(parse_rows(text)?.into_iter().map(|(f, tails)| Input { f, tails }).collect())
    }
}
