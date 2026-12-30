//! Only for testing, in the compiler that `build.sh --compare` makes. Whatever vp-rustc does in a new, faster way
//! is also done in the old one here, and it is an internal compiler error if the results do not fit together.
//!
//! * `decide`: if the quick check accepts a function, the exact checker must not find an error in it, except
//!   * those that the quick check suspects. Then vp-rustc has to find the same errors as the exact checker with all
//!     facts.
//!   * for the conditions that the creator of a closure has to fulfil. And these have to be complete: whatever is a
//!     `Condition` according to the outline must follow from the list that rustc passes on.
//! * `compare_parts`: with facts only about a part of a function, the exact checker has to find the same errors of some
//!   loans, and in an excerpt no other ones, also if nobody suspects anything.
//! * `QuickVisit`: if `visit_except_loans` is satisfied and Polonius finds no illegal access, the usual visit must not
//!   report anything, and must find the same variables that need their `mut`.
//!
//! With `VP_DUMP=DIR`, the outlines of all functions and the facts that they describe go to files in this folder, for
//! `outlinetest`. It finds out whether every outline really describes its function, which is what the proof assumes.

use std::fs::File;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::{LazyLock, Mutex};
use std::time::SystemTime;

use rustc_abi::FieldIdx;
use rustc_data_structures::fx::FxIndexSet;
use rustc_middle::mir::{Local, LocalKind};
use rustc_middle::ty::RegionVid;
use rustc_mir_dataflow::points::PointIndex;
use smallvec::SmallVec;
use verified_polonius::{Counts, Tables};

use crate::polonius::legacy::{
    Accesses, Everywhere, Part, PoloniusFacts, PoloniusLocationTable, PoloniusOutput, emit_facts,
};
use crate::region_infer::quick::{Conditions, Function, Loans, Suspect};
use crate::{BorrowIndex, MirBorrowckCtxt};

/// What `Function::check` has before it asks the quick check.
pub(crate) struct Described {
    /// From the pair with number `SPARE` on.
    pub(crate) outline: Vec<[u32; 2]>,
    pub(crate) conditions: Conditions,
    pub(crate) has_region_error: bool,
    pub(crate) suspects: Vec<Suspect>,
    pub(crate) relations: Conditions,
}

/// Illegal accesses, and pairs of universal regions without a declared relation; both in order.
#[derive(PartialEq, Debug)]
struct Errors {
    loan: Vec<(u32, u32)>,
    subset: Vec<(u32, u32)>,
}

impl Errors {
    fn new(loan: impl IntoIterator<Item = (u32, u32)>, subset: impl IntoIterator<Item = (u32, u32)>) -> Self {
        let mut errors = Errors { loan: loan.into_iter().collect(), subset: subset.into_iter().collect() };
        errors.loan.sort_unstable();
        errors.loan.dedup();
        errors.subset.sort_unstable();
        errors.subset.dedup();
        errors
    }

    fn of(output: &PoloniusOutput) -> Self {
        let loan = output.errors.iter().flat_map(|(point, loans)| loans.iter().map(|it| (it.as_u32(), point.as_u32())));
        let pairs = output.subset_errors.values().flatten();
        Self::new(loan, pairs.map(|&(a, b)| (a.index() as u32, b.index() as u32)))
    }

    fn is_in(&self, other: &Self) -> bool {
        self.loan.iter().all(|it| other.loan.binary_search(it).is_ok())
            && self.subset.iter().all(|it| other.subset.binary_search(it).is_ok())
    }
}

pub(crate) fn decide(
    function: &Function<'_, '_>,
    location_table: &PoloniusLocationTable,
) -> (PoloniusOutput, Conditions) {
    let mut facts = PoloniusFacts::default();
    facts.drop_of_var_derefs_origin = function.drops.to_vec();
    let mut everywhere = Some(Vec::new());
    emit_facts(
        &mut facts,
        &mut everywhere,
        function.tcx,
        location_table,
        function.body,
        function.borrow_set,
        &Part::everything(function.borrow_set.len()),
        function.move_data,
        function.regioncx,
        function.subsets,
    );
    let everywhere = everywhere.unwrap();
    let points = location_table.all_points().count() as u32;
    let counts = Counts::of_compact(&facts, &everywhere, points);
    let directions =
        crate::verified::directions(function.tcx, function.body, &facts, function.regioncx.universal_regions());
    let tables = Tables::from_compact(facts.clone(), everywhere.clone(), counts);
    let all = tables.check_both(&directions).unwrap();
    let all = Errors::new(all.loan, all.subset.into_iter().map(|(a, b, _)| (a, b)));
    compare_parts(function, location_table, &facts, &all);

    quick_check(function, facts, everywhere, counts);
    let (output, conditions) = function.decide(location_table);
    let name = || function.tcx.def_path_debug_str(function.body.source.def_id());
    if conditions.is_empty() {
        let found = Errors::of(&output);
        assert!(found == all, "{}: {found:?} instead of {all:?}", name());
    }
    (output, conditions)
}

/// Takes some of the loans, as if the quick check had suspected something about them. `all` are the errors according to
/// the exact checker with all `facts`.
fn compare_parts(
    function: &Function<'_, '_>,
    location_table: &PoloniusLocationTable,
    facts: &PoloniusFacts,
    all: &Errors,
) {
    let Function { tcx, body, regioncx, borrow_set, move_data, subsets, drops, .. } = *function;
    let name = || function.tcx.def_path_debug_str(body.source.def_id());
    let num_points = location_table.all_points().count();
    let mut loans = Loans::new_empty(borrow_set.len());
    let is_taken = |it: &BorrowIndex| it.index() % 4 == num_points / 2 % 4;
    (0..borrow_set.len()).map(BorrowIndex::from_usize).filter(is_taken).for_each(|it| _ = loans.insert(it));
    let mut suspects = Vec::new();
    for loan in loans.iter().take(3) {
        let conflicts = facts.loan_invalidated_at.iter().filter(|it| it.1 == loan);
        let mut accesses: Vec<_> = conflicts.map(|it| it.0.as_u32() / 2).collect();
        accesses.sort_unstable();
        accesses.dedup();
        accesses.truncate(4);
        suspects.push(Suspect { loan, accesses, scope: vec![[0, num_points as u32 / 2 - 1]] });
    }

    let with_universals = num_points / 2 % 3 == 0;
    let is_wanted = |&(loan, _): &(u32, u32)| loans.contains(BorrowIndex::from_u32(loan));
    let wanted = Errors {
        loan: all.loan.iter().copied().filter(is_wanted).collect(),
        subset: if with_universals { all.subset.clone() } else { Vec::new() },
    };
    let part =
        Part::new(tcx, body, regioncx, borrow_set, move_data, loans.clone(), None, with_universals, subsets, drops);
    let mut found = Errors::of(&function.check_exactly(location_table, &part));
    if !with_universals {
        // Nobody asks for these. But they have to be right, too.
        assert!(found.is_in(all), "{}: {found:?} in a part, but {all:?}", name());
        found.subset.clear();
    }
    assert!(found == wanted, "{}: {found:?} in a part instead of {wanted:?}", name());

    // The same if the question is only about some accesses.
    let location_map = regioncx.liveness_constraints().location_map();
    let location = |access: u32| location_map.to_location(PointIndex::from_u32(access));
    let mut accesses = Accesses::default();
    for suspect in &suspects {
        accesses.extend(suspect.accesses.iter().step_by(2).map(|&it| (suspect.loan, location(it))));
    }
    let is_asked = |loan, point: u32| accesses.contains(&(BorrowIndex::from_u32(loan), location(point / 2)));
    let wanted: Vec<_> = all.loan.iter().copied().filter(|it| is_asked(it.0, it.1)).collect();
    let some = Some(accesses.clone());
    let part = Part::new(tcx, body, regioncx, borrow_set, move_data, loans.clone(), some, false, subsets, drops);
    let found = Errors::of(&function.check_exactly(location_table, &part)).loan;
    assert!(found == wanted, "{}: {found:?} for some accesses instead of {wanted:?}", name());

    let graph = regioncx.constraints.graph(regioncx.definitions.len());
    let suspects: Vec<_> = suspects.iter().map(|it| (it, it.accesses.clone())).collect();
    for few_regions in [true, false] {
        let excerpt = Part::of_accesses(body, regioncx, borrow_set, &graph, &suspects, subsets, few_regions);
        let found = Errors::of(&function.check_exactly(location_table, &excerpt));
        assert!(found.is_in(all), "{}: {found:?} in an excerpt, but {all:?}", name());
    }
    let regions = regioncx.universal_regions().len();
    let relations = (0..regions.min(8)).map(|i| (i * 5 % regions, (i * 3 + num_points) % regions));
    let relations = relations.map(|(a, b)| (RegionVid::from_usize(a), RegionVid::from_usize(b)));
    let relations: Conditions = relations.filter(|(a, b)| a != b).collect();
    if let Some(excerpt) = Part::of_relations(body, regioncx, borrow_set.len(), subsets, &relations) {
        let found = Errors::of(&function.check_exactly(location_table, &excerpt));
        assert!(found.is_in(all), "{}: {found:?} in an excerpt, but {all:?}", name());
    }
}

fn quick_check(function: &Function<'_, '_>, facts: PoloniusFacts, everywhere: Everywhere, counts: Counts) {
    let name = function.tcx.def_path_debug_str(function.body.source.def_id());
    // `None` if it was clear already while the outline was made that the function is not accepted.
    let described = function.outline();
    let is_suspect = |loan: u32, point: u32| {
        let suspects = described.iter().flat_map(|it| &it.suspects);
        let mut of_loan = suspects.filter(|it| it.loan.as_u32() == loan);
        of_loan.any(|it| it.accesses.iter().any(|access| 2 * access == point))
    };
    if let Some(dir) = std::env::var_os("VP_DUMP") {
        let outline = described.as_ref().map(|it| words(&it.outline));
        // The outline does not have the conflicts that the quick check suspects to be errors.
        let mut facts = facts.clone();
        facts.loan_invalidated_at.retain(|&(point, loan)| !is_suspect(loan.as_u32(), point.as_u32()));
        dump(Path::new(&dir), &name, outline, &facts, &everywhere, counts);
    }
    // Only the rules of `polonius-engine`: those are what the quick check has to agree with.
    let errors = Tables::from_compact(facts, everywhere, counts).check().unwrap();
    let is_right = errors.loan.iter().all(|&(loan, point)| is_suspect(loan, point));
    let Some(Described { mut outline, conditions, has_region_error, relations, .. }) = described else { return };
    if !verified_polonius::accept(&mut outline, has_region_error || !conditions.is_empty()) {
        return;
    }
    assert!(is_right, "the quick check accepts {name}, which has other loan errors");
    let is_suspect = |a, b| relations.iter().any(|it| (it.0.as_u32(), it.1.as_u32()) == (a, b));
    if has_region_error {
        let is_right = errors.subset.iter().all(|&(a, b, _)| is_suspect(a, b));
        assert!(is_right, "the quick check accepts {name}, which has other subset errors");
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
    // How many functions the files have. Locked while one is added, because rustc may have several threads.
    static FUNCTIONS: Mutex<[u32; 2]> = Mutex::new([0; 2]);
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
    let words = to_words(name, facts, everywhere, counts);
    let mut all_functions = FUNCTIONS.lock().unwrap();
    let functions = &mut all_functions[usize::from(outline.is_none())];
    *functions += 1;
    let head = [u32::from_le_bytes(*b"VPB2"), *functions];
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

/// What is known after `visit_except_loans`.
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
