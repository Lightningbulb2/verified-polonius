//! A Polonius borrow checker whose answers are proved (in Lean 4) to be exactly the errors
//! defined by the reference rules of `polonius-engine`.
//!
//! [`check`] takes the same [`AllFacts`] as the official engine. [`check_compact`] takes them in a
//! compact form, in which a relation between origins that holds everywhere is one pair instead of a
//! row for every point. That both forms have the same errors is proved too. [`Tables::check_both`]
//! leaves out the loan errors that rustc's `-Zpolonius=next` would not report. This file is trusted
//! glue: it copies the fact vectors into byte tables and reads the answer back.

use polonius_engine::{AllFacts, Atom, FactTypes};
use std::rc::Rc;
use std::sync::Once;

#[repr(C)]
struct Obj {
    _private: [u8; 0],
}

extern "C" {
    fn vp_init() -> i32;
    fn vp_thread_start();
    fn vp_thread_end();
    fn vp_table(bytes: usize) -> *mut Obj;
    fn vp_data(o: *mut Obj) -> *mut u8;
    fn vp_len(o: *mut Obj) -> usize;
    fn vp_drop(o: *mut Obj);
    fn vp_run(n: *const u32, t: *const *mut Obj) -> *mut Obj;
    fn vp_run_both(
        n: *const u32,
        t: *const *mut Obj,
        forward_only: *mut Obj,
        backward_only: *mut Obj,
    ) -> *mut Obj;
    fn vp_drop_tables(t: *const *mut Obj);
    fn vp_quick(table: *mut [u32; 2], n: usize, conditions: u8) -> u8;
}

/// All errors of one function. Rows may repeat and come in no particular order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Errors {
    /// `(loan, point)`: an access at `point` conflicts with the live `loan`.
    pub loan: Vec<(u32, u32)>,
    /// `(origin1, origin2, point)`: an undeclared relation between universal origins.
    pub subset: Vec<(u32, u32, u32)>,
    /// `(path, point)`: use of a possibly moved or uninitialised path.
    pub moves: Vec<(u32, u32)>,
}

/// Every id must be below the count of its kind. The checker verifies this itself: counts that are
/// too small lead to [`Malformed`], never to a wrong answer. Counts that are too large only cost
/// time and memory.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub points: u32,
    pub origins: u32,
    pub loans: u32,
    pub vars: u32,
    pub paths: u32,
}

/// Some id is not below its count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;

impl std::fmt::Display for Malformed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("a fact mentions an id that is not below its count")
    }
}

impl std::error::Error for Malformed {}

fn word<A: Atom>(a: A) -> u32 {
    u32::try_from(a.index()).expect("ids fit in u32")
}

/// Runs `$body` for every relation in the order of docs/FORMAT.md, with `$rows` bound to its rows
/// (`$f` is a reference, and `$rows` one of the same kind) and `$split` to a function that turns a row
/// into words; `$kinds` names the count of each column.
macro_rules! each_relation {
    ($f:expr, |$rows:ident, $split:ident, $kinds:ident| $body:expr) => {
        each_relation!(@one $f, $rows, $split, $kinds, $body, [
            loan_issued_at(o origins, l loans, p points)
            universal_region(o origins)
            cfg_edge(p points, q points)
            loan_killed_at(l loans, p points)
            subset_base(a origins, b origins, p points)
            loan_invalidated_at(p points, l loans)
            var_used_at(v vars, p points)
            var_defined_at(v vars, p points)
            var_dropped_at(v vars, p points)
            use_of_var_derefs_origin(v vars, o origins)
            drop_of_var_derefs_origin(v vars, o origins)
            child_path(c paths, m paths)
            path_is_var(m paths, v vars)
            path_assigned_at_base(m paths, p points)
            path_moved_at_base(m paths, p points)
            path_accessed_at_base(m paths, p points)
            known_placeholder_subset(a origins, b origins)
            placeholder(o origins, l loans)
        ])
    };
    (@one $f:expr, $rows:ident, $split:ident, $kinds:ident, $body:expr,
        [$($rel:ident($($x:ident $kind:ident),*))*]) => {{$({
        let AllFacts { $rel: $rows, .. } = $f;
        #[allow(unused_parens)]
        let $split = |($($x),*)| [$(word($x)),*];
        #[allow(unused_variables)]
        let $kinds: &[fn(&mut Counts) -> &mut u32] = &[$(|n| &mut n.$kind),*];
        $body
    })*}};
}

impl Counts {
    /// The smallest counts that fit these facts, for callers that do not know better.
    pub fn of<T: FactTypes>(f: &AllFacts<T>) -> Counts {
        let mut n = Counts::default();
        each_relation!(f, |rows, split, kinds| for &row in rows {
            for (id, kind) in split(row).into_iter().zip(kinds) {
                let count = kind(&mut n);
                *count = (*count).max(id.saturating_add(1));
            }
        });
        n
    }

    /// The same for the compact form. `points` is the number of points of the function: those that no
    /// fact mentions matter too, because "everywhere" is also there.
    pub fn of_compact<T: FactTypes>(
        f: &AllFacts<T>,
        everywhere: &[(T::Origin, T::Origin)],
        points: u32,
    ) -> Counts {
        let mut n = Counts::of(f);
        n.points = n.points.max(points);
        for &(a, b) in everywhere {
            n.origins = n.origins.max(word(a).max(word(b)).saturating_add(1));
        }
        n
    }
}

/// Copies rows into a fresh table.
fn table<R: Copy, const N: usize>(rows: &[R], split: impl Fn(R) -> [u32; N]) -> *mut Obj {
    // SAFETY: the table has room for exactly rows.len() rows, and nobody else sees it yet.
    unsafe {
        let table = vp_table(rows.len() * N * 4);
        let out = vp_data(table).cast::<[[u8; 4]; N]>();
        for (i, &row) in rows.iter().enumerate() {
            out.add(i).write(split(row).map(u32::to_le_bytes));
        }
        table
    }
}

/// The same, but frees the rows on the way, piece by piece from the end: some functions have hundreds
/// of megabytes, which should not be there twice.
fn table_from<R: Copy, const N: usize>(mut rows: Vec<R>, split: impl Fn(R) -> [u32; N]) -> *mut Obj {
    // SAFETY: as above.
    unsafe {
        let table = vp_table(rows.len() * N * 4);
        let out = vp_data(table).cast::<[[u8; 4]; N]>();
        while !rows.is_empty() {
            let kept = rows.len().saturating_sub(1 << 22);
            for (i, &row) in rows.iter().enumerate().skip(kept) {
                out.add(i).write(split(row).map(u32::to_le_bytes));
            }
            rows.truncate(kept);
            rows.shrink_to_fit();
        }
        table
    }
}

/// Keeps Lean's runtime informed about a thread that uses it.
struct Thread {
    /// The thread that started the runtime is registered already.
    first: bool,
}

impl Thread {
    fn start() -> Thread {
        static RUNTIME: Once = Once::new();
        let mut first = false;
        RUNTIME.call_once(|| {
            // SAFETY: called once, before any other Lean function.
            assert_eq!(unsafe { vp_init() }, 0, "Lean runtime failed to start");
            first = true;
        });
        if !first {
            // SAFETY: the runtime is up, and this is the first use on this thread.
            unsafe { vp_thread_start() };
        }
        Thread { first }
    }
}

impl Drop for Thread {
    fn drop(&mut self) {
        if !self.first {
            // SAFETY: undoes vp_thread_start; whoever has a Lean object also has the thread's `Rc`.
            unsafe { vp_thread_end() };
        }
    }
}

thread_local!(static THREAD: Rc<Thread> = Rc::new(Thread::start()));

/// Checks one function body. May be called from any thread.
pub fn check<T: FactTypes>(f: &AllFacts<T>, n: Counts) -> Result<Errors, Malformed> {
    Tables::new(f, n).check()
}

/// The same for the compact form, see [`Tables::from_compact`].
pub fn check_compact<T: FactTypes>(
    f: AllFacts<T>,
    everywhere: Vec<(T::Origin, T::Origin)>,
    n: Counts,
) -> Result<Errors, Malformed> {
    Tables::from_compact(f, everywhere, n).check()
}

/// In which direction loans move with an origin. Origins in neither list move in both.
#[derive(Clone, Debug, Default)]
pub struct Directions<O> {
    /// Origins that occur only in covariant positions.
    pub forward_only: Vec<O>,
    /// Origins that occur only in contravariant positions.
    pub backward_only: Vec<O>,
}

/// The facts of one function body, ready for the checker.
pub struct Tables {
    /// In the order of docs/FORMAT.md.
    tables: [*mut Obj; 19],
    counts: [u32; 5],
    _thread: Rc<Thread>,
}

impl Tables {
    pub fn new<T: FactTypes>(f: &AllFacts<T>, n: Counts) -> Tables {
        let thread = THREAD.with(Rc::clone);
        let mut tables = Vec::with_capacity(19);
        each_relation!(f, |rows, split, kinds| tables.push(table(rows, split)));
        tables.push(table(&[], |(a, b): (u32, u32)| [a, b]));
        Tables::with(tables, n, thread)
    }

    /// The compact form: a pair `(origin1, origin2)` of `everywhere` stands for the rows
    /// `(origin1, origin2, point)` of `subset_base` with every `point` below `n.points`. Rows of
    /// `f.subset_base` itself count as well.
    pub fn from_compact<T: FactTypes>(
        mut f: AllFacts<T>,
        everywhere: Vec<(T::Origin, T::Origin)>,
        n: Counts,
    ) -> Tables {
        let thread = THREAD.with(Rc::clone);
        let mut tables = Vec::with_capacity(19);
        each_relation!(&mut f, |rows, split, kinds| {
            tables.push(table_from(std::mem::take(rows), split))
        });
        tables.push(table_from(everywhere, |(a, b)| [word(a), word(b)]));
        Tables::with(tables, n, thread)
    }

    fn with(tables: Vec<*mut Obj>, n: Counts, thread: Rc<Thread>) -> Tables {
        let tables = tables.try_into().expect("19 tables");
        Tables { tables, counts: [n.points, n.origins, n.loans, n.vars, n.paths], _thread: thread }
    }

    /// The errors that the rules of `polonius-engine` define.
    pub fn check(&self) -> Result<Errors, Malformed> {
        // SAFETY: 5 counts and 19 tables, which stay ours.
        unsafe { decode(vp_run(self.counts.as_ptr(), self.tables.as_ptr())) }
    }

    /// The same, but without the loan errors that the rules of rustc's `-Zpolonius=next` do not have
    /// (lean/VP/Alpha.lean).
    pub fn check_both<O: Atom>(&self, directions: &Directions<O>) -> Result<Errors, Malformed> {
        let forward_only = table(&directions.forward_only, |o| [word(o)]);
        let backward_only = table(&directions.backward_only, |o| [word(o)]);
        // SAFETY: as above; the ownership of the other two tables passes to Lean.
        unsafe {
            let n = self.counts.as_ptr();
            decode(vp_run_both(n, self.tables.as_ptr(), forward_only, backward_only))
        }
    }
}

impl Drop for Tables {
    fn drop(&mut self) {
        // SAFETY: the tables are ours, and nobody uses them any more.
        unsafe { vp_drop_tables(self.tables.as_ptr()) }
    }
}

/// `accept` needs room for this many pairs of words in front of the outline.
pub const SPARE: usize = 3;

/// The quick check. If it returns `true`, the function that the outline describes has neither loan errors
/// nor subset errors; if it returns `false`, that means nothing. With `conditions`, there may be subset errors
/// after a `true`, but only such that the outline lists as conditions. lean/VP/Outline.lean says what an
/// outline consists of, what has to be true of it (`Describes`), and what a `Condition` is.
///
/// The words of the outline start after `SPARE` pairs of words, which are overwritten. It is not copied, because the
/// outline of a large function can have hundreds of megabytes.
pub fn accept(table: &mut [[u32; 2]], conditions: bool) -> bool {
    #[cfg(target_endian = "big")]
    compile_error!("the words of an outline are little-endian");
    let start = table.as_mut_ptr();
    assert!(table.len() >= SPARE && start.cast::<u64>().is_aligned());
    // SAFETY: the table is large enough and aligned, and nobody else uses it. Afterwards Lean has no reference to it.
    // Its runtime need not be up, because the code of the quick check refers to nothing that has to be
    // initialized; rustc/build.sh makes sure of that.
    unsafe { vp_quick(start, 2 * (table.len() - SPARE), conditions.into()) != 0 }
}

/// Reads the checker's result.
///
/// # Safety
/// `result` must come from the checker; it is freed here.
unsafe fn decode(result: *mut Obj) -> Result<Errors, Malformed> {
    // SAFETY: a byte table is one block of `vp_len` bytes, and it is ours until vp_drop.
    unsafe {
        let errors = read(std::slice::from_raw_parts(vp_data(result), vp_len(result)));
        vp_drop(result);
        errors
    }
}

fn read(bytes: &[u8]) -> Result<Errors, Malformed> {
    let mut words = bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()));
    let mut next = || words.next().expect("complete result");
    if next() != 0 {
        return Err(Malformed);
    }
    let mut e = Errors::default();
    for _ in 0..next() {
        e.loan.push((next(), next()));
    }
    for _ in 0..next() {
        e.subset.push((next(), next(), next()));
    }
    for _ in 0..next() {
        e.moves.push((next(), next()));
    }
    Ok(e)
}
