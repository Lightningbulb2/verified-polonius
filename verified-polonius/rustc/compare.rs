//! Only for testing, in the compiler that `build.sh --compare` makes. Whatever vp-rustc does in a new, faster way
//! is also done in the old one here, and it is an internal compiler error if the results do not fit together.
//!
//! * `quick_check`: if the quick check accepts a function, the exact checker must not find an error in it, except
//!   * with the loans that are left open. With facts only about these, it has to find the same errors as with all
//!     facts.
//!   * for the conditions that the creator of a closure has to fulfil. And these have to be complete: whatever is a
//!     `Condition` according to the outline must follow from the list that rustc passes on.
//! * `QuickVisit`: if `visit_without_errors` is satisfied, the usual visit must not report anything, and must
//!   find the same variables that need their `mut`.
//!
//! With `VP_DUMP=DIR`, the outlines of all functions and the facts that they describe go to files in this folder, for
//! `outlinetest`. It finds out whether every outline really describes its function, which is what the proof assumes.

use std::fs::File;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::LazyLock;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::SystemTime;

use rustc_abi::FieldIdx;
use rustc_data_structures::fx::FxIndexSet;
use rustc_middle::mir::{Local, LocalKind};
use rustc_middle::ty::RegionVid;
use smallvec::SmallVec;
use verified_polonius::{Counts, Tables};

use crate::polonius::legacy::{Everywhere, PoloniusFacts, PoloniusLocationTable};
use crate::region_infer::quick::{Conditions, Function};
use crate::{BorrowIndex, MirBorrowckCtxt};

/// What `Function::check` has before it asks the quick check.
pub(crate) struct Described {
    /// From the pair with number `SPARE` on.
    pub(crate) outline: Vec<[u32; 2]>,
    pub(crate) conditions: Conditions,
    pub(crate) has_region_error: bool,
    pub(crate) open: Vec<BorrowIndex>,
}

/// The same facts, but only about the loans that are `wanted`.
fn only(facts: &PoloniusFacts, wanted: impl Fn(BorrowIndex) -> bool) -> PoloniusFacts {
    let mut facts = facts.clone();
    facts.loan_issued_at.retain(|&(_, loan, _)| wanted(loan));
    facts.loan_killed_at.retain(|&(loan, _)| wanted(loan));
    facts.loan_invalidated_at.retain(|&(_, loan)| wanted(loan));
    facts
}

pub(crate) fn quick_check(
    function: &Function<'_, '_>,
    facts: PoloniusFacts,
    everywhere: Everywhere,
    location_table: &PoloniusLocationTable,
) {
    let name = function.tcx.def_path_debug_str(function.body.source.def_id());
    // `None` if it was clear already while the outline was made that the function is not accepted.
    let described = function.outline();
    let open = described.as_ref().map_or_else(Vec::new, |it| it.open.clone());
    let is_open = |loan| open.contains(&loan);
    let points = location_table.all_points().count() as u32;
    let counts = Counts::of_compact(&facts, &everywhere, points);
    if let Some(dir) = std::env::var_os("VP_DUMP") {
        let outline = described.as_ref().map(|it| words(&it.outline));
        let facts = only(&facts, |loan| !is_open(loan));
        dump(Path::new(&dir), &name, outline, &facts, &everywhere, counts);
    }
    let tables = |facts| Tables::from_compact(facts, everywhere.clone(), counts);
    // Only the rules of `polonius-engine`: those are what the quick check has to agree with.
    let errors = tables(facts.clone()).check().unwrap();
    let Some(Described { mut outline, conditions, has_region_error, .. }) = described else { return };
    if !verified_polonius::accept(&mut outline, has_region_error || !conditions.is_empty()) {
        return;
    }
    assert!(
        errors.loan.iter().all(|&(loan, _)| is_open(BorrowIndex::from_u32(loan))),
        "the quick check accepts {name}, which has loan errors"
    );
    if has_region_error || !open.is_empty() {
        let universal_regions = function.regioncx.universal_regions();
        let directions = crate::verified::directions(function.tcx, function.body, universal_regions);
        let errors = |facts| {
            let mut errors = tables(facts).check_both(&directions).unwrap();
            errors.loan.sort_unstable();
            errors.loan.dedup();
            errors.subset.sort_unstable();
            errors.subset.dedup();
            (errors.loan, errors.subset)
        };
        let of_open = errors(only(&facts, is_open));
        assert!(of_open == errors(facts), "{name}: other errors if only {open:?} are open");
    }
    if has_region_error {
        return;
    }
    if conditions.is_empty() {
        assert!(errors.subset.is_empty(), "the quick check accepts {name}, which has subset errors");
        return;
    }
    let outline = words(&outline);
    let fulfilled = fulfilled(function, conditions);
    let count = fulfilled.len();
    for (a, b, _) in errors.subset {
        assert!(is_condition(outline, a, b), "{name}: '?{a}: '?{b} is not in the outline");
    }
    for (a, b) in (0..count).flat_map(|a| (0..count).map(move |b| (a, b))) {
        let is_fulfilled = fulfilled[a][b / 64] >> (b % 64) & 1 != 0;
        assert!(
            is_fulfilled || !is_condition(outline, a as u32, b as u32),
            "{name}: '?{a}: '?{b} does not follow from the conditions"
        );
    }
}

/// The words of an outline.
fn words(outline: &[[u32; 2]]) -> &[u32] {
    outline[verified_polonius::SPARE..].as_flattened()
}

/// `Condition` of lean/VP/Outline.lean. Universal region number `a` is region `a`.
fn is_condition(outline: &[u32], a: u32, b: u32) -> bool {
    let start = |table: usize| outline[2 * table];
    let words = if b < 32 {
        [start(1) + 4 * a + 1, start(2) + 2 * a + 1]
    } else {
        let row = (start(11) + b / 32 * 2) as usize;
        [outline[row] + a, outline[row + 1] + a]
    };
    let [ends, known] = words.map(|it| outline[it as usize] >> (b % 32) & 1 != 0);
    ends && !known
}

/// Which universal regions (as bits) each of them outlives if the `conditions` are fulfilled.
fn fulfilled(function: &Function<'_, '_>, conditions: Conditions) -> Vec<Vec<u64>> {
    let relations = &function.regioncx.universal_region_relations;
    let count = relations.universal_regions.len();
    let mut found = vec![vec![0; count.div_ceil(64)]; count];
    for (a, b) in (0..count).flat_map(|a| (0..count).map(move |b| (a, b))) {
        let is_known = relations.outlives(RegionVid::from_usize(a), RegionVid::from_usize(b));
        found[a][b / 64] |= u64::from(is_known) << (b % 64);
    }
    for (a, b) in conditions {
        found[a.index()][b.index() / 64] |= 1 << (b.index() % 64);
    }
    for middle in 0..count {
        let of_middle = found[middle].clone();
        for of_region in &mut found {
            if of_region[middle / 64] >> (middle % 64) & 1 != 0 {
                of_region.iter_mut().zip(&of_middle).for_each(|(a, b)| *a |= b);
            }
        }
    }
    found
}

/// Appends the function to NAME.vpb and NAME.vpo, or only to NAME.other.vpb if it has no outline. NAME is
/// another one in every process.
fn dump(
    dir: &Path,
    name: &str,
    outline: Option<&[u32]>,
    facts: &PoloniusFacts,
    everywhere: &Everywhere,
    counts: Counts,
) {
    static FUNCTIONS: [AtomicU32; 2] = [AtomicU32::new(0), AtomicU32::new(0)];
    // The number of a process may have been that of an earlier one.
    static NAME: LazyLock<String> = LazyLock::new(|| {
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap();
        format!("{}-{}", now.as_nanos(), std::process::id())
    });
    let write = |ending: &str, head: &[u32], words: &[u32]| {
        let bytes = |words: &[u32]| words.iter().flat_map(|it| it.to_le_bytes()).collect::<Vec<u8>>();
        let path = dir.join(format!("{}.{ending}", *NAME));
        let file = File::options().write(true).create(true).open(path).unwrap();
        let end = file.metadata().unwrap().len().max(4 * head.len() as u64);
        file.write_all_at(&bytes(words), end).unwrap();
        file.write_all_at(&bytes(head), 0).unwrap();
    };
    let functions = 1 + FUNCTIONS[usize::from(outline.is_none())].fetch_add(1, Ordering::Relaxed);
    let head = [u32::from_le_bytes(*b"VPB2"), functions];
    let words = to_words(name, facts, everywhere, counts);
    if let Some(outline) = outline {
        write("vpb", &head, &words);
        write("vpo", &[], &[&[outline.len() as u32], outline].concat());
    } else {
        write("other.vpb", &head, &words);
    }
}

/// One function in the format of docs/FORMAT.md.
fn to_words(name: &str, facts: &PoloniusFacts, everywhere: &Everywhere, counts: Counts) -> Vec<u32> {
    let mut words = vec![name.len() as u32];
    for bytes in name.as_bytes().chunks(4) {
        let mut word = [0; 4];
        word[..bytes.len()].copy_from_slice(bytes);
        words.push(u32::from_le_bytes(word));
    }
    words.extend([counts.points, counts.origins, counts.loans, counts.vars, counts.paths]);
    macro_rules! relation {
        ($rows:expr, |$row:pat_param| $columns:expr) => {
            words.push($rows.len() as u32);
            for $row in $rows.iter() {
                words.extend($columns.map(|it: usize| it as u32));
            }
        };
    }
    relation!(facts.loan_issued_at, |(a, b, c)| [a.index(), b.index(), c.index()]);
    relation!(facts.universal_region, |a| [a.index()]);
    relation!(facts.cfg_edge, |(a, b)| [a.index(), b.index()]);
    relation!(facts.loan_killed_at, |(a, b)| [a.index(), b.index()]);
    relation!(facts.subset_base, |(a, b, c)| [a.index(), b.index(), c.index()]);
    relation!(facts.loan_invalidated_at, |(a, b)| [a.index(), b.index()]);
    relation!(facts.var_used_at, |(a, b)| [a.index(), b.index()]);
    relation!(facts.var_defined_at, |(a, b)| [a.index(), b.index()]);
    relation!(facts.var_dropped_at, |(a, b)| [a.index(), b.index()]);
    relation!(facts.use_of_var_derefs_origin, |(a, b)| [a.index(), b.index()]);
    relation!(facts.drop_of_var_derefs_origin, |(a, b)| [a.index(), b.index()]);
    relation!(facts.child_path, |(a, b)| [a.index(), b.index()]);
    relation!(facts.path_is_var, |(a, b)| [a.index(), b.index()]);
    relation!(facts.path_assigned_at_base, |(a, b)| [a.index(), b.index()]);
    relation!(facts.path_moved_at_base, |(a, b)| [a.index(), b.index()]);
    relation!(facts.path_accessed_at_base, |(a, b)| [a.index(), b.index()]);
    relation!(facts.known_placeholder_subset, |(a, b)| [a.index(), b.index()]);
    relation!(facts.placeholder, |(a, b)| [a.index(), b.index()]);
    relation!(everywhere, |(a, b)| [a.index(), b.index()]);
    words
}

/// What is known after `visit_without_errors`.
pub(crate) struct QuickVisit {
    is_satisfied: bool,
    used_mut: FxIndexSet<Local>,
    used_mut_upvars: SmallVec<[FieldIdx; 8]>,
    errors: (usize, usize, bool),
}

fn errors(mbcx: &MirBorrowckCtxt<'_, '_, '_>) -> (usize, usize, bool) {
    let dcx = mbcx.infcx.tcx.dcx();
    (mbcx.diags_buffer.len(), dcx.err_count(), dcx.has_errors_or_delayed_bugs().is_some())
}

impl QuickVisit {
    pub(crate) fn new(mbcx: &mut MirBorrowckCtxt<'_, '_, '_>, is_satisfied: bool) -> Self {
        QuickVisit {
            is_satisfied,
            used_mut: std::mem::take(&mut mbcx.used_mut),
            used_mut_upvars: std::mem::take(&mut mbcx.used_mut_upvars),
            errors: errors(mbcx),
        }
    }

    /// Compares with the results of the usual visit.
    pub(crate) fn compare(self, mbcx: &MirBorrowckCtxt<'_, '_, '_>) {
        if !self.is_satisfied {
            assert!(self.used_mut.is_empty() && self.used_mut_upvars.is_empty());
            return;
        }
        let body = mbcx.body;
        let name = mbcx.infcx.tcx.def_path_debug_str(body.source.def_id());

        let errors = errors(mbcx);
        assert!(
            errors == self.errors && mbcx.move_errors.is_empty(),
            "{name}: only the usual visit reports something: {:?} -> {errors:?}, {} move errors",
            self.errors,
            mbcx.move_errors.len(),
        );

        // Temporaries may only be missing if they do not matter, which is if there is no variable
        // left that could be reported.
        let nothing_unused =
            body.mut_vars_and_args_iter().all(|local| self.used_mut.contains(&local));
        let is_irrelevant = |local: Local| {
            nothing_unused
                && body.local_kind(local) == LocalKind::Temp
                && !body.local_decls[local].is_user_variable()
        };
        let is_same = self.used_mut.iter().all(|local| mbcx.used_mut.contains(local))
            && mbcx
                .used_mut
                .iter()
                .all(|&local| self.used_mut.contains(&local) || is_irrelevant(local));
        assert!(
            is_same,
            "{name}: used_mut is {:?}, not {:?}",
            self.used_mut, mbcx.used_mut
        );

        let upvars = |fields: &[FieldIdx]| {
            let mut fields = fields.to_vec();
            fields.sort_unstable();
            fields.dedup();
            fields
        };
        assert_eq!(
            upvars(&self.used_mut_upvars),
            upvars(&mbcx.used_mut_upvars),
            "{name}: used_mut_upvars"
        );
    }
}
