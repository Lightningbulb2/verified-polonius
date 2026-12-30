//! The input facts of one function, and the two ways of storing them:
//! the binary bundle of `docs/FORMAT.md` section 1, and a readable text form used for reproducers.

use std::fmt::Write as _;

pub type Point = u32;
pub type Origin = u32;
pub type Loan = u32;
pub type Var = u32;
pub type Path = u32;

/// The first word of a bundle with the first 18 relations, and of one with all 19.
pub const MAGIC: u32 = 0x3142_5056;
pub const MAGIC_COMPACT: u32 = 0x3242_5056;

/// Which id space a column belongs to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dom {
    Point,
    Origin,
    Loan,
    Var,
    Path,
}

pub const DOMS: [Dom; 5] = [Dom::Point, Dom::Origin, Dom::Loan, Dom::Var, Dom::Path];

/// A tuple that can be written as a row of words.
pub trait Row: Copy {
    fn push_to(self, out: &mut Vec<u32>);
    fn from_words(words: &[u32]) -> Self;
}

impl Row for u32 {
    fn push_to(self, out: &mut Vec<u32>) {
        out.push(self);
    }
    fn from_words(w: &[u32]) -> Self {
        w[0]
    }
}

impl Row for (u32, u32) {
    fn push_to(self, out: &mut Vec<u32>) {
        out.extend([self.0, self.1]);
    }
    fn from_words(w: &[u32]) -> Self {
        (w[0], w[1])
    }
}

impl Row for (u32, u32, u32) {
    fn push_to(self, out: &mut Vec<u32>) {
        out.extend([self.0, self.1, self.2]);
    }
    fn from_words(w: &[u32]) -> Self {
        (w[0], w[1], w[2])
    }
}

macro_rules! facts_table {
    ($( $field:ident : $ty:ty = [$($dom:ident),*] ;)*) => {
        /// The facts of one function. Field order and column order are those of the bundle format,
        /// and of `polonius_engine::AllFacts`, which has no `subset_everywhere`.
        #[derive(Clone, Debug, Default, PartialEq, Eq)]
        pub struct Facts {
            pub name: String,
            pub n_points: u32,
            pub n_origins: u32,
            pub n_loans: u32,
            pub n_vars: u32,
            pub n_paths: u32,
            $( pub $field: Vec<$ty>, )*
        }

        /// Name and column types of every relation, in bundle order.
        pub const RELATIONS: &[(&str, &[Dom])] =
            &[ $( (stringify!($field), &[$(Dom::$dom),*]) ),* ];

        #[allow(unused_assignments)]
        impl Facts {
            /// All words of relation number `r`, row by row.
            pub fn words(&self, r: usize) -> Vec<u32> {
                let mut out = Vec::new();
                let mut i = 0;
                $(
                    if r == i {
                        for &row in &self.$field { row.push_to(&mut out); }
                    }
                    i += 1;
                )*
                out
            }

            /// Replaces relation number `r`.
            pub fn set_words(&mut self, r: usize, words: &[u32]) {
                let mut i = 0;
                $(
                    if r == i {
                        self.$field = words
                            .chunks_exact(RELATIONS[r].1.len())
                            .map(<$ty as Row>::from_words)
                            .collect();
                    }
                    i += 1;
                )*
            }
        }
    };
}

facts_table! {
    loan_issued_at: (Origin, Loan, Point) = [Origin, Loan, Point];
    universal_region: Origin = [Origin];
    cfg_edge: (Point, Point) = [Point, Point];
    loan_killed_at: (Loan, Point) = [Loan, Point];
    subset_base: (Origin, Origin, Point) = [Origin, Origin, Point];
    loan_invalidated_at: (Point, Loan) = [Point, Loan];
    var_used_at: (Var, Point) = [Var, Point];
    var_defined_at: (Var, Point) = [Var, Point];
    var_dropped_at: (Var, Point) = [Var, Point];
    use_of_var_derefs_origin: (Var, Origin) = [Var, Origin];
    drop_of_var_derefs_origin: (Var, Origin) = [Var, Origin];
    child_path: (Path, Path) = [Path, Path];
    path_is_var: (Path, Var) = [Path, Var];
    path_assigned_at_base: (Path, Point) = [Path, Point];
    path_moved_at_base: (Path, Point) = [Path, Point];
    path_accessed_at_base: (Path, Point) = [Path, Point];
    known_placeholder_subset: (Origin, Origin) = [Origin, Origin];
    placeholder: (Origin, Loan) = [Origin, Loan];
    // A pair stands for one row of `subset_base` at every point.
    subset_everywhere: (Origin, Origin) = [Origin, Origin];
}

/// The number of relations in a bundle that begins with this word.
pub fn relations_in(magic: u32) -> Option<usize> {
    match magic {
        MAGIC => Some(RELATIONS.len() - 1),
        MAGIC_COMPACT => Some(RELATIONS.len()),
        _ => None,
    }
}

impl Facts {
    pub fn count(&self, dom: Dom) -> u32 {
        match dom {
            Dom::Point => self.n_points,
            Dom::Origin => self.n_origins,
            Dom::Loan => self.n_loans,
            Dom::Var => self.n_vars,
            Dom::Path => self.n_paths,
        }
    }

    pub fn count_mut(&mut self, dom: Dom) -> &mut u32 {
        match dom {
            Dom::Point => &mut self.n_points,
            Dom::Origin => &mut self.n_origins,
            Dom::Loan => &mut self.n_loans,
            Dom::Var => &mut self.n_vars,
            Dom::Path => &mut self.n_paths,
        }
    }

    /// `subset_base` with a row for every point in place of each pair of `subset_everywhere`.
    pub fn all_subsets(&self) -> Vec<(Origin, Origin, Point)> {
        let mut rows = self.subset_base.clone();
        for &(a, b) in &self.subset_everywhere {
            rows.extend((0..self.n_points).map(|p| (a, b, p)));
        }
        rows
    }

    /// Total number of tuples.
    pub fn n_tuples(&self) -> usize {
        (0..RELATIONS.len()).map(|r| self.words(r).len() / RELATIONS[r].1.len()).sum()
    }

    /// Checks the promise of the format: every id used is smaller than its count.
    pub fn validate(&self) -> Result<(), String> {
        for (r, (name, columns)) in RELATIONS.iter().enumerate() {
            for (i, word) in self.words(r).into_iter().enumerate() {
                let dom = columns[i % columns.len()];
                if word >= self.count(dom) {
                    return Err(format!(
                        "function `{}`: {name} tuple {} uses {dom:?} {word}, but there are only {}",
                        self.name,
                        i / columns.len(),
                        self.count(dom)
                    ));
                }
            }
        }
        Ok(())
    }

    /// Readable form, understood by [`parse_text`].
    pub fn to_text(&self) -> String {
        let mut s = String::new();
        writeln!(
            s,
            "function {} points={} origins={} loans={} vars={} paths={}",
            self.name, self.n_points, self.n_origins, self.n_loans, self.n_vars, self.n_paths
        )
        .unwrap();
        for (r, (name, columns)) in RELATIONS.iter().enumerate() {
            for row in self.words(r).chunks_exact(columns.len()) {
                let row: Vec<String> = row.iter().map(|w| w.to_string()).collect();
                writeln!(s, "  {name}({})", row.join(", ")).unwrap();
            }
        }
        s.push_str("end\n");
        s
    }
}

/// Parses any number of functions in the form printed by [`Facts::to_text`].
/// Blank lines, and everything after `#`, are ignored.
pub fn parse_text(text: &str) -> Result<Vec<Facts>, String> {
    let mut out = Vec::new();
    for (f, tails) in parse_rows(text)? {
        f.validate()?;
        if !tails.is_empty() {
            return Err(format!("function `{}` has incomplete rows", f.name));
        }
        out.push(f);
    }
    Ok(out)
}

/// The same without checking ids, and with the incomplete rows (`tail` lines) of `Input::to_text`.
#[allow(clippy::type_complexity)]
pub fn parse_rows(text: &str) -> Result<Vec<(Facts, Vec<(usize, Vec<u8>)>)>, String> {
    let mut out = Vec::new();
    let mut tails = Vec::new();
    let mut open: Option<Facts> = None;
    for (n, line) in text.lines().enumerate() {
        let line = line.split('#').next().unwrap().trim();
        let err = |what: &str| Err(format!("line {}: {what}: {line}", n + 1));
        if line.is_empty() {
            continue;
        } else if let Some(rest) = line.strip_prefix("function ") {
            if open.is_some() {
                return err("missing `end` before");
            }
            let mut words = rest.split_whitespace();
            let mut f = Facts { name: words.next().unwrap_or("").to_string(), ..Facts::default() };
            for word in words {
                let Some((key, value)) = word.split_once('=') else { return err("bad header") };
                let Ok(value) = value.parse() else { return err("bad number in header") };
                match key {
                    "points" => f.n_points = value,
                    "origins" => f.n_origins = value,
                    "loans" => f.n_loans = value,
                    "vars" => f.n_vars = value,
                    "paths" => f.n_paths = value,
                    _ => return err("unknown count"),
                }
            }
            open = Some(f);
        } else if line == "end" {
            match open.take() {
                Some(f) => out.push((f, std::mem::take(&mut tails))),
                None => return err("`end` without a function"),
            }
        } else if let Some(rest) = line.strip_prefix("tail ") {
            let mut words = rest.split_whitespace();
            let r = words.next().and_then(|w| RELATIONS.iter().position(|(n, _)| *n == w));
            let bytes = words.map(|w| u8::from_str_radix(w, 16)).collect::<Result<Vec<u8>, _>>();
            let (Some(r), Ok(bytes)) = (r, bytes) else { return err("bad tail") };
            tails.push((r, bytes));
        } else {
            let Some(f) = open.as_mut() else { return err("tuple outside a function") };
            let Some((name, rest)) = line.split_once('(') else { return err("expected name(ids)") };
            let Some(rest) = rest.strip_suffix(')') else { return err("missing `)`") };
            let Some(r) = RELATIONS.iter().position(|(n, _)| *n == name.trim()) else {
                return err("unknown relation");
            };
            let row: Result<Vec<u32>, _> = rest.split(',').map(|w| w.trim().parse()).collect();
            let Ok(row) = row else { return err("bad number") };
            if row.len() != RELATIONS[r].1.len() {
                return err("wrong number of columns");
            }
            let mut words = f.words(r);
            words.extend(row);
            f.set_words(r, &words);
        }
    }
    if open.is_some() {
        return Err("missing `end` at the end of the text".to_string());
    }
    Ok(out)
}

/// Appends one function with its first `relations` relations to a bundle under construction.
fn write_function(out: &mut Vec<u32>, f: &Facts, relations: usize) {
    let name = f.name.as_bytes();
    out.push(name.len() as u32);
    for chunk in name.chunks(4) {
        let mut word = [0u8; 4];
        word[..chunk.len()].copy_from_slice(chunk);
        out.push(u32::from_le_bytes(word));
    }
    out.extend([f.n_points, f.n_origins, f.n_loans, f.n_vars, f.n_paths]);
    for (r, (_, columns)) in RELATIONS[..relations].iter().enumerate() {
        let words = f.words(r);
        out.push((words.len() / columns.len()) as u32);
        out.extend(words);
    }
}

/// Encodes a whole bundle, in the compact format if a function needs it.
pub fn write_bundle(functions: &[Facts]) -> Vec<u8> {
    let compact = functions.iter().any(|f| !f.subset_everywhere.is_empty());
    let magic = if compact { MAGIC_COMPACT } else { MAGIC };
    let mut words = vec![magic, functions.len() as u32];
    for f in functions {
        write_function(&mut words, f, relations_in(magic).unwrap());
    }
    words.into_iter().flat_map(|w| w.to_le_bytes()).collect()
}

struct Words<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Words<'_> {
    fn next(&mut self) -> Result<u32, String> {
        let Some(chunk) = self.bytes.get(4 * self.at..4 * self.at + 4) else {
            return Err(format!("bundle ends in the middle of a function (word {})", self.at));
        };
        self.at += 1;
        Ok(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]))
    }

    fn take(&mut self, n: usize) -> Result<Vec<u32>, String> {
        // Do not trust `n` for the allocation: a damaged length must give an error, not an abort.
        let mut out = Vec::with_capacity(n.min(1 << 20));
        for _ in 0..n {
            out.push(self.next()?);
        }
        Ok(out)
    }
}

/// Decodes and validates a bundle.
pub fn read_bundle(bytes: &[u8]) -> Result<Vec<Facts>, String> {
    if bytes.len() % 4 != 0 {
        return Err("bundle length is not a multiple of 4 bytes".to_string());
    }
    let mut words = Words { bytes, at: 0 };
    let relations = relations_in(words.next()?).ok_or("bad magic number")?;
    let n_functions = words.next()?;
    let mut out = Vec::new();
    for _ in 0..n_functions {
        let mut f = Facts::default();
        let name_len = words.next()? as usize;
        let name: Vec<u8> =
            words.take(name_len.div_ceil(4))?.into_iter().flat_map(|w| w.to_le_bytes()).collect();
        f.name = String::from_utf8(name[..name_len].to_vec()).map_err(|e| e.to_string())?;
        for dom in [Dom::Point, Dom::Origin, Dom::Loan, Dom::Var, Dom::Path] {
            *f.count_mut(dom) = words.next()?;
        }
        for (r, (_, columns)) in RELATIONS[..relations].iter().enumerate() {
            let n = words.next()? as usize;
            let row = words.take(n * columns.len())?;
            f.set_words(r, &row);
        }
        f.validate()?;
        out.push(f);
    }
    if 4 * words.at != bytes.len() {
        return Err(format!("{} unread bytes after the last function", bytes.len() - 4 * words.at));
    }
    Ok(out)
}
