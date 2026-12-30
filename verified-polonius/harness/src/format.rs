//! Fact bundles (`docs/FORMAT.md`, section 1) and the atoms used to run `polonius_engine` on them.

use std::fmt;
use std::io::{self, BufRead, Read, Seek, SeekFrom, Write};

use polonius_engine::{AllFacts, Atom, FactTypes};

/// `"VPB1"` read as a little-endian word: a bundle without the last relation.
pub const MAGIC: u32 = 0x3142_5056;
/// `"VPB2"`: a bundle in the compact form, with all relations.
pub const MAGIC_COMPACT: u32 = 0x3242_5056;

/// Relation names (also the file names of rustc's dump) and arities, in bundle order. The last one is
/// not part of `AllFacts`; see [`FnFacts::everywhere`].
pub const RELATIONS: [(&str, usize); 19] = [
    ("loan_issued_at", 3),
    ("universal_region", 1),
    ("cfg_edge", 2),
    ("loan_killed_at", 2),
    ("subset_base", 3),
    ("loan_invalidated_at", 2),
    ("var_used_at", 2),
    ("var_defined_at", 2),
    ("var_dropped_at", 2),
    ("use_of_var_derefs_origin", 2),
    ("drop_of_var_derefs_origin", 2),
    ("child_path", 2),
    ("path_is_var", 2),
    ("path_assigned_at_base", 2),
    ("path_moved_at_base", 2),
    ("path_accessed_at_base", 2),
    ("known_placeholder_subset", 2),
    ("placeholder", 2),
    ("subset_everywhere", 2),
];

macro_rules! atoms {
    ($($(#[$doc:meta])* $name:ident, $kind:expr, $prefix:literal;)*) => {$(
        $(#[$doc])*
        ///
        /// Same representation as rustc's own index types: a bare `u32`.
        #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(transparent)]
        pub struct $name(pub u32);

        impl From<usize> for $name {
            #[inline]
            fn from(index: usize) -> Self {
                debug_assert!(index <= u32::MAX as usize);
                $name(index as u32)
            }
        }
        impl From<$name> for usize {
            #[inline]
            fn from(atom: $name) -> usize {
                atom.0 as usize
            }
        }
        impl Atom for $name {
            #[inline]
            fn index(self) -> usize {
                self.0 as usize
            }
        }
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!($prefix, "{}"), self.0)
            }
        }
        impl Id for $name {
            const KIND: Kind = $kind;
            #[inline]
            fn raw(self) -> u32 {
                self.0
            }
            #[inline]
            fn from_raw(raw: u32) -> Self {
                $name(raw)
            }
        }
    )*};
}

/// Which id space a column belongs to.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Point = 0,
    Origin = 1,
    Loan = 2,
    Variable = 3,
    Path = 4,
}

/// Conversion between an atom and its bundle word.
pub trait Id: Copy {
    const KIND: Kind;
    fn raw(self) -> u32;
    fn from_raw(raw: u32) -> Self;
}

atoms! {
    /// A region variable, `'?12` in rustc's dump.
    Origin, Kind::Origin, "'?";
    /// A borrow (or a placeholder's loan), `bw3`.
    Loan, Kind::Loan, "bw";
    /// A `LocationIndex`: `Start(bbB[S])` or `Mid(bbB[S])`.
    Point, Kind::Point, "p";
    /// A MIR local, `_7`.
    Variable, Kind::Variable, "_";
    /// A move path, `mp5`.
    Path, Kind::Path, "mp";
}

/// The `FactTypes` instance everything in this crate runs on.
#[derive(Copy, Clone, Debug, Default)]
pub struct VpFacts;

impl FactTypes for VpFacts {
    type Origin = Origin;
    type Loan = Loan;
    type Point = Point;
    type Variable = Variable;
    type Path = Path;
}

/// `polonius_engine::AllFacts` over plain `u32` atoms.
pub type Facts = AllFacts<VpFacts>;

/// A tuple of a relation, as a fixed number of bundle words.
pub trait Row: Copy {
    const ARITY: usize;
    /// The id space of each column.
    fn kinds() -> Vec<Kind>;
    fn from_words(words: &[u32]) -> Self;
    fn put(self, out: &mut Vec<u32>);
}

impl Row for Origin {
    const ARITY: usize = 1;
    fn kinds() -> Vec<Kind> {
        vec![Origin::KIND]
    }
    fn from_words(words: &[u32]) -> Self {
        Origin(words[0])
    }
    fn put(self, out: &mut Vec<u32>) {
        out.push(self.0);
    }
}

impl<A: Id, B: Id> Row for (A, B) {
    const ARITY: usize = 2;
    fn kinds() -> Vec<Kind> {
        vec![A::KIND, B::KIND]
    }
    fn from_words(words: &[u32]) -> Self {
        (A::from_raw(words[0]), B::from_raw(words[1]))
    }
    fn put(self, out: &mut Vec<u32>) {
        out.extend([self.0.raw(), self.1.raw()]);
    }
}

impl<A: Id, B: Id, C: Id> Row for (A, B, C) {
    const ARITY: usize = 3;
    fn kinds() -> Vec<Kind> {
        vec![A::KIND, B::KIND, C::KIND]
    }
    fn from_words(words: &[u32]) -> Self {
        (A::from_raw(words[0]), B::from_raw(words[1]), C::from_raw(words[2]))
    }
    fn put(self, out: &mut Vec<u32>) {
        out.extend([self.0.raw(), self.1.raw(), self.2.raw()]);
    }
}

/// Runs `$body` once per relation of `AllFacts`, in bundle order, with `$index` bound to the relation's position
/// in [`RELATIONS`] and `$rel` to `&facts.<relation>` (`ref`) or `&mut facts.<relation>` (`mut`).
#[macro_export]
macro_rules! for_each_relation {
    (ref $facts:expr, |$index:ident, $rel:ident| $body:expr) => {
        $crate::for_each_relation!(@all ref, $facts, $index, $rel, $body)
    };
    (mut $facts:expr, |$index:ident, $rel:ident| $body:expr) => {
        $crate::for_each_relation!(@all mut, $facts, $index, $rel, $body)
    };
    (@all $mode:tt, $facts:expr, $index:ident, $rel:ident, $body:expr) => {
        $crate::for_each_relation!(@go $mode, $facts, $index, $rel, $body,
            0 loan_issued_at, 1 universal_region, 2 cfg_edge, 3 loan_killed_at, 4 subset_base,
            5 loan_invalidated_at, 6 var_used_at, 7 var_defined_at, 8 var_dropped_at,
            9 use_of_var_derefs_origin, 10 drop_of_var_derefs_origin, 11 child_path,
            12 path_is_var, 13 path_assigned_at_base, 14 path_moved_at_base,
            15 path_accessed_at_base, 16 known_placeholder_subset, 17 placeholder)
    };
    (@go $mode:tt, $facts:expr, $index:ident, $rel:ident, $body:expr, $($i:literal $field:ident),*) => {$({
        #[allow(unused_variables)]
        let $index: usize = $i;
        let $rel = $crate::for_each_relation!(@borrow $mode, $facts.$field);
        $body
    })*};
    (@borrow ref, $place:expr) => { &$place };
    (@borrow mut, $place:expr) => { &mut $place };
}

/// Everything a bundle stores about one function.
#[derive(Clone, Debug, Default)]
pub struct FnFacts {
    pub name: String,
    pub counts: Counts,
    pub facts: Facts,
    /// `subset_everywhere`: a pair `(a, b)` stands for the row `(a, b, p)` of `subset_base` at every
    /// point `p`. Only bundles in the compact form have any.
    pub everywhere: Vec<(Origin, Origin)>,
}

/// Sizes of the five id spaces: every id used in the facts is below its count.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub points: u32,
    pub origins: u32,
    pub loans: u32,
    pub vars: u32,
    pub paths: u32,
}

impl Counts {
    pub fn of(&self, kind: Kind) -> u32 {
        match kind {
            Kind::Point => self.points,
            Kind::Origin => self.origins,
            Kind::Loan => self.loans,
            Kind::Variable => self.vars,
            Kind::Path => self.paths,
        }
    }
}

impl FnFacts {
    /// Number of tuples in each relation, in bundle order.
    pub fn relation_lens(&self) -> [usize; 19] {
        let mut lens = [0; 19];
        for_each_relation!(ref self.facts, |i, rel| lens[i] = rel.len());
        lens[18] = self.everywhere.len();
        lens
    }

    /// Turns into the compact form: rows `(a, b, 0), (a, b, 1), ..` of `subset_base` that follow each
    /// other and cover all points become the pair `(a, b)`. That is how rustc writes a constraint that
    /// holds everywhere.
    pub fn compact(&mut self) {
        let points = self.counts.points as usize;
        let rows = std::mem::take(&mut self.facts.subset_base);
        let mut at = 0;
        while at < rows.len() {
            let (a, b, _) = rows[at];
            let run = rows[at..].iter().take(points).zip(0..).take_while(|(&row, p)| row == (a, b, Point(*p)));
            if run.count() == points {
                self.everywhere.push((a, b));
                at += points;
            } else {
                self.facts.subset_base.push(rows[at]);
                at += 1;
            }
        }
    }

    /// Turns into the form that the official engine reads: writes out what `everywhere` stands for.
    pub fn expand(&mut self) {
        for (a, b) in std::mem::take(&mut self.everywhere) {
            self.facts.subset_base.extend((0..self.counts.points).map(|p| (a, b, Point(p))));
        }
    }

    /// Total number of input tuples.
    pub fn tuples(&self) -> usize {
        self.relation_lens().iter().sum()
    }

    /// Checks that every id is below its count, naming the first offender.
    pub fn check_ranges(&self) -> Result<(), String> {
        let mut result = Ok(());
        for_each_relation!(ref self.facts, |i, rel| {
            if result.is_ok() {
                result = check_rows(RELATIONS[i].0, rel, &self.counts);
            }
        });
        result.and_then(|()| check_rows(RELATIONS[18].0, &self.everywhere, &self.counts))
    }
}

fn check_rows<R: Row>(relation: &str, rows: &[R], counts: &Counts) -> Result<(), String> {
    let kinds = R::kinds();
    let mut words = Vec::with_capacity(3);
    for (n, row) in rows.iter().enumerate() {
        words.clear();
        row.put(&mut words);
        for (kind, &word) in kinds.iter().zip(&words) {
            if word >= counts.of(*kind) {
                let max = counts.of(*kind);
                return Err(format!("{relation} row {n}: {kind:?} id {word} is not below {max}"));
            }
        }
    }
    Ok(())
}

fn bad(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

fn read_word(input: &mut impl Read) -> io::Result<u32> {
    let mut bytes = [0; 4];
    input.read_exact(&mut bytes)?;
    Ok(u32::from_le_bytes(bytes))
}

fn read_words(input: &mut impl Read, count: usize) -> io::Result<Vec<u32>> {
    // Grow as data arrives, so a corrupt length cannot ask for an absurd allocation up front.
    const STEP: usize = 1 << 20;
    let mut words = Vec::with_capacity(count.min(STEP));
    let mut bytes = Vec::new();
    while words.len() < count {
        let step = (count - words.len()).min(STEP);
        bytes.resize(step * 4, 0);
        input.read_exact(&mut bytes)?;
        words.extend(bytes.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])));
    }
    Ok(words)
}

/// Name, id counts, relation sizes and position of one function, read without loading its tuples.
#[derive(Clone, Debug)]
pub struct FnEntry {
    pub index: usize,
    pub name: String,
    pub counts: Counts,
    pub lens: [usize; 19],
    /// Byte offset of the function's `nameLen` word.
    pub offset: u64,
}

impl FnEntry {
    pub fn tuples(&self) -> usize {
        self.lens.iter().sum()
    }
}

/// Sequential reader for a bundle.
pub struct BundleReader<R> {
    input: R,
    compact: bool,
    fns: usize,
    next: usize,
}

impl<R: BufRead + Seek> BundleReader<R> {
    /// Checks the header; the reader is then positioned at function 0.
    pub fn new(mut input: R) -> io::Result<Self> {
        let compact = match read_word(&mut input)? {
            MAGIC => false,
            MAGIC_COMPACT => true,
            _ => return Err(bad("not a fact bundle (bad magic number)")),
        };
        let fns = read_word(&mut input)? as usize;
        Ok(BundleReader { input, compact, fns, next: 0 })
    }

    /// Is the bundle in the compact form?
    pub fn is_compact(&self) -> bool {
        self.compact
    }

    /// Number of functions in the bundle.
    pub fn len(&self) -> usize {
        self.fns
    }

    pub fn is_empty(&self) -> bool {
        self.fns == 0
    }

    /// Repositions the reader on function `index`, whose [`FnEntry::offset`] is `offset`.
    pub fn seek_to(&mut self, index: usize, offset: u64) -> io::Result<()> {
        self.input.seek(SeekFrom::Start(offset))?;
        self.next = index;
        Ok(())
    }

    fn read_header(&mut self) -> io::Result<(String, Counts)> {
        let len = read_word(&mut self.input)? as usize;
        let mut bytes = Vec::with_capacity(len + 4);
        for word in read_words(&mut self.input, len.div_ceil(4))? {
            bytes.extend(word.to_le_bytes());
        }
        if bytes[len..].iter().any(|&b| b != 0) {
            return Err(bad("function name is not padded with zero bytes"));
        }
        bytes.truncate(len);
        let name = String::from_utf8(bytes).map_err(|_| bad("function name is not UTF-8"))?;
        let c = read_words(&mut self.input, 5)?;
        let counts = Counts { points: c[0], origins: c[1], loans: c[2], vars: c[3], paths: c[4] };
        Ok((name, counts))
    }

    fn read_rows<T: Row>(&mut self) -> io::Result<Vec<T>> {
        let rows = read_word(&mut self.input)? as usize;
        let words = read_words(&mut self.input, rows * T::ARITY)?;
        Ok(words.chunks_exact(T::ARITY).map(T::from_words).collect())
    }

    /// Reads the next function, or `None` after the last one. Ids are range-checked.
    pub fn next_fn(&mut self) -> io::Result<Option<FnFacts>> {
        if self.next == self.fns {
            return Ok(None);
        }
        let (name, counts) = self.read_header()?;
        let mut function = FnFacts { name, counts, ..FnFacts::default() };
        for_each_relation!(mut function.facts, |i, rel| *rel = self.read_rows()?);
        if self.compact {
            function.everywhere = self.read_rows()?;
        }
        function
            .check_ranges()
            .map_err(|e| bad(format!("function {} ({}): {e}", self.next, function.name)))?;
        self.next += 1;
        Ok(Some(function))
    }

    /// Scans the rest of the bundle, skipping over the tuples.
    pub fn entries(&mut self) -> io::Result<Vec<FnEntry>> {
        let mut entries = Vec::with_capacity(self.fns - self.next);
        while self.next < self.fns {
            let offset = self.input.stream_position()?;
            let (name, counts) = self.read_header()?;
            let mut lens = [0; 19];
            let relations = if self.compact { 19 } else { 18 };
            for (len, (_, arity)) in lens.iter_mut().zip(RELATIONS).take(relations) {
                *len = read_word(&mut self.input)? as usize;
                self.input.seek_relative((*len * arity * 4) as i64)?;
            }
            entries.push(FnEntry { index: self.next, name, counts, lens, offset });
            self.next += 1;
        }
        // Seeking past the end succeeds, so make sure the last function is really there.
        let here = self.input.stream_position()?;
        let end = self.input.seek(SeekFrom::End(0))?;
        if here != end {
            return Err(bad(format!("bundle should end at byte {here} but is {end} bytes long")));
        }
        Ok(entries)
    }
}

/// Opens a bundle file for reading.
pub fn open_bundle(path: &str) -> io::Result<BundleReader<io::BufReader<std::fs::File>>> {
    let file = std::fs::File::open(path)?;
    BundleReader::new(io::BufReader::with_capacity(1 << 16, file))
}

/// Writes a bundle; the function count is filled in by [`BundleWriter::finish`].
pub struct BundleWriter<W: Write + Seek> {
    output: W,
    compact: bool,
    fns: u32,
}

/// The words of one function in a bundle, which is in the compact form or not.
pub fn encode(function: &FnFacts, compact: bool) -> Vec<u8> {
    assert!(compact || function.everywhere.is_empty(), "only the compact form has `subset_everywhere`");
    let mut words = Vec::with_capacity(64 + 3 * function.tuples());
    let name = function.name.as_bytes();
    words.push(name.len() as u32);
    for chunk in name.chunks(4) {
        let mut bytes = [0; 4];
        bytes[..chunk.len()].copy_from_slice(chunk);
        words.push(u32::from_le_bytes(bytes));
    }
    let c = function.counts;
    words.extend([c.points, c.origins, c.loans, c.vars, c.paths]);
    for_each_relation!(ref function.facts, |i, rel| {
        words.push(rel.len() as u32);
        for row in rel {
            row.put(&mut words);
        }
    });
    if compact {
        words.push(function.everywhere.len() as u32);
        for &row in &function.everywhere {
            row.put(&mut words);
        }
    }
    words.into_iter().flat_map(u32::to_le_bytes).collect()
}

impl<W: Write + Seek> BundleWriter<W> {
    pub fn new(mut output: W, compact: bool) -> io::Result<Self> {
        output.write_all(&if compact { MAGIC_COMPACT } else { MAGIC }.to_le_bytes())?;
        output.write_all(&0u32.to_le_bytes())?;
        Ok(BundleWriter { output, compact, fns: 0 })
    }

    pub fn push(&mut self, function: &FnFacts) -> io::Result<()> {
        self.push_encoded(&encode(function, self.compact))
    }

    /// Appends a function already serialised by [`encode`] in the form of this bundle.
    pub fn push_encoded(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.fns += 1;
        self.output.write_all(bytes)
    }

    /// Writes the function count and returns it.
    pub fn finish(mut self) -> io::Result<u32> {
        self.output.seek(SeekFrom::Start(4))?;
        self.output.write_all(&self.fns.to_le_bytes())?;
        self.output.flush()?;
        Ok(self.fns)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn sample(name: &str) -> FnFacts {
        let mut facts = Facts::default();
        facts.loan_issued_at = vec![(Origin(3), Loan(0), Point(1)), (Origin(2), Loan(1), Point(3))];
        facts.universal_region = vec![Origin(0), Origin(1)];
        facts.cfg_edge = vec![(Point(0), Point(1)), (Point(1), Point(2)), (Point(2), Point(3))];
        facts.path_is_var = vec![(Path(0), Variable(0))];
        facts.var_used_at = vec![(Variable(0), Point(2)), (Variable(0), Point(2))];
        let counts = Counts { points: 4, origins: 4, loans: 2, vars: 1, paths: 1 };
        FnFacts { name: name.to_string(), counts, facts, everywhere: Vec::new() }
    }

    fn write(functions: &[FnFacts], compact: bool) -> Vec<u8> {
        let mut bytes = Cursor::new(Vec::new());
        let mut writer = BundleWriter::new(&mut bytes, compact).unwrap();
        for f in functions {
            writer.push(f).unwrap();
        }
        writer.finish().unwrap();
        bytes.into_inner()
    }

    #[test]
    fn round_trip_keeps_names_order_and_duplicates() {
        let mut functions =
            [sample(""), sample("abc"), sample("abcd"), sample("crate/é-{closure#0}")];
        for (compact, magic) in [(false, b"VPB1"), (true, b"VPB2")] {
            let bytes = write(&functions, compact);
            assert_eq!(&bytes[..4], magic);
            let mut reader = BundleReader::new(Cursor::new(&bytes)).unwrap();
            assert_eq!((reader.len(), reader.is_compact()), (4, compact));
            for f in &functions {
                let got = reader.next_fn().unwrap().unwrap();
                assert_eq!((&got.name, got.counts, &got.everywhere), (&f.name, f.counts, &f.everywhere));
                assert_eq!(encode(&got, true), encode(f, true));
            }
            assert!(reader.next_fn().unwrap().is_none());
            // This table is for the compact form only.
            functions[1].everywhere = vec![(Origin(3), Origin(0)), (Origin(1), Origin(1))];
        }
    }

    #[test]
    fn entries_point_at_their_functions() {
        let mut functions = [sample("one"), sample("three!!"), sample("x")];
        for compact in [false, true] {
            let bytes = write(&functions, compact);
            let mut reader = BundleReader::new(Cursor::new(&bytes)).unwrap();
            let entries = reader.entries().unwrap();
            assert_eq!(entries.len(), 3);
            for e in entries.iter().rev() {
                reader.seek_to(e.index, e.offset).unwrap();
                let got = reader.next_fn().unwrap().unwrap();
                assert_eq!((&got.name, got.tuples()), (&e.name, e.tuples()));
            }
            functions[0].everywhere = vec![(Origin(3), Origin(0))];
        }
    }

    #[test]
    fn the_two_forms_hold_the_same_rows() {
        let row = |a, b, p| (Origin(a), Origin(b), Point(p));
        let run = |a, b| (0..4).map(move |p| row(a, b, p));
        let mut f = sample("runs");
        let base = &mut f.facts.subset_base;
        base.extend(run(0, 1)); // a whole run
        base.extend(run(0, 1).skip(1)); // not from the start
        base.extend(run(2, 3).take(3)); // not to the end
        base.extend(run(2, 0)); // two whole runs without a gap
        base.extend(run(2, 0));
        base.extend(run(3, 1).take(2).chain(run(1, 3).skip(2))); // the origins change
        base.push(row(1, 1, 0)); // the table ends inside a run
        let mut rows = base.clone();

        f.compact();
        assert_eq!(f.everywhere, [(0, 1), (2, 0), (2, 0)].map(|(a, b)| (Origin(a), Origin(b))));
        assert_eq!(f.facts.subset_base.len(), 3 + 3 + 4 + 1);
        f.expand();
        assert!(f.everywhere.is_empty());
        rows.sort();
        f.facts.subset_base.sort();
        assert_eq!(f.facts.subset_base, rows);
    }

    #[test]
    fn out_of_range_and_truncated_input_is_rejected() {
        let mut f = sample("bad");
        f.counts.points = 3;
        let bytes = write(&[f], false);
        assert!(BundleReader::new(Cursor::new(&bytes)).unwrap().next_fn().is_err());
        let mut f = sample("bad");
        f.everywhere = vec![(Origin(0), Origin(4))];
        let bytes = write(&[f], true);
        assert!(BundleReader::new(Cursor::new(&bytes)).unwrap().next_fn().is_err());
        let bytes = write(&[sample("short")], false);
        let cut = &bytes[..bytes.len() - 4];
        assert!(BundleReader::new(Cursor::new(cut)).unwrap().next_fn().is_err());
        assert!(BundleReader::new(Cursor::new(cut)).unwrap().entries().is_err());
    }
}
