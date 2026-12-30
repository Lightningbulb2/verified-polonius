//! The quick check, which accepts most functions without any facts for Polonius.
//!
//! Once the regions are inferred, rustc knows for each region where it matters. The quick check compares that
//! with the rest of the function, in one pass. It gets an outline of the function, a list of numbers:
//! `lean/VP/Outline.lean` of the project verified-polonius says what they mean. If the answer is yes, then
//! Polonius finds no error in this function. This is proved. If it is no, that means nothing.
//!
//! In a closure, the answer may also depend on *conditions*: if its creator fulfils them, there is no error. They
//! say that one universal region outlives another. The creator has to fulfil what Polonius asks for, and this may
//! be more: see `BorrowCheckRootCtxt::do_mir_borrowck` for what happens if it does not.
//!
//! If the answer is no, the quick check names its *suspects*: the loans that may be in conflict with something, and
//! the relations between universal regions that the function may need without having them. The exact checker only gets
//! facts about these, from an excerpt or a part of the function. That this is enough is proved, too, in
//! `lean/VP/Excerpt.lean` and `lean/VP/Part.lean`.
//!
//! What the outline says about constraints, loans, conflicts, uses of variables and control flow has to be
//! true and complete. Where regions matter and where variables are live are only claims: the check looks for
//! mistakes there.

use std::cell::RefCell;
use std::ops::Range;

use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_index::interval::IntervalSet;
use rustc_middle::mir::{BasicBlock, Body, Local};
use rustc_middle::ty::{RegionVid, TyCtxt, TypeVisitableExt};
use rustc_mir_dataflow::move_paths::{InitKind, InitLocation};
use rustc_mir_dataflow::points::PointIndex;

use super::region_context::RegionInferenceContextInner;
use crate::BorrowIndex;
use crate::borrow_set::BorrowSet;
use crate::constraints::ConstraintSccIndex;
use crate::lazy_move_data::LazyMoveData;
use crate::live::LiveRegions;
use crate::polonius::legacy::{
    Access, PoloniusRegionVid, Subset, for_each_access, is_killed, overwritten_place,
};
use crate::renumber::LocalRegions;
use crate::type_check::liveness::LocalUseMap;

/// All that the outline of a function is made from.
pub(crate) struct Function<'a, 'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    pub(crate) body: &'a Body<'tcx>,
    pub(crate) borrow_set: &'a BorrowSet<'tcx>,
    pub(crate) regioncx: &'a RegionInferenceContextInner<'tcx>,
    /// Relations between regions that no constraint says.
    pub(crate) subsets: &'a [Subset],
    pub(crate) local_regions: &'a LocalRegions,
    pub(crate) local_use_map: &'a LocalUseMap,
    pub(crate) move_data: &'a LazyMoveData<'a, 'tcx>,
    /// Which regions the destructor of a variable may use. In order, without duplicates.
    pub(crate) drops: &'a [(Local, PoloniusRegionVid)],
    /// Whether this is a closure whose creator may get conditions that Polonius would not ask for.
    pub(crate) may_have_conditions: bool,
}

/// These universal regions have to outlive those. What else has to follows from that.
pub(crate) type Conditions = Vec<(RegionVid, RegionVid)>;

/// Accesses to a borrowed place that are illegal if the loan is live there.
pub(crate) struct Suspect {
    pub(crate) loan: BorrowIndex,
    /// The locations of the accesses.
    pub(crate) accesses: Vec<u32>,
    /// Where the loan may get to: intervals of locations, in order.
    pub(crate) scope: Vec<[u32; 2]>,
}

/// Some of the loans of a function.
pub(crate) type Loans = DenseBitSet<BorrowIndex>;

/// What the quick check says about a function.
pub(crate) enum Answer {
    /// Polonius finds no error, or only such that these conditions are not known to hold.
    Accepted(Conditions),
    /// If Polonius finds errors, then only among these: accesses to borrowed places, and relations between universal
    /// regions that are not known to hold.
    Suspicious(Vec<Suspect>, Conditions),
    /// Nobody knows.
    Unknown,
}

impl<'tcx> Function<'_, 'tcx> {
    /// Asks the quick check.
    pub(crate) fn check(&self) -> Answer {
        // Not borrowed for the whole time: queries may lead to another function.
        let mut outline = OUTLINE.take();
        let mut is_described = outline.describe(self, false).is_some();
        let is_suspicious = outline.has_region_error || !outline.open.is_empty();
        if is_described && is_suspicious && !outline.is_precise && !outline.suspects.is_empty() {
            // Now somebody wants to know exactly what is missing.
            is_described = outline.describe(self, true).is_some();
        }
        let may_have_conditions =
            if is_suspicious { !outline.suspects.is_empty() } else { !outline.conditions.is_empty() };
        let answer =
            if !is_described || !verified_polonius::accept(&mut outline.spans, may_have_conditions) {
                Answer::Unknown
            } else if is_suspicious {
                Answer::Suspicious(std::mem::take(&mut outline.open), std::mem::take(&mut outline.suspects))
            } else {
                Answer::Accepted(std::mem::take(&mut outline.conditions))
            };
        if outline.spans.capacity() < 1 << 19 {
            OUTLINE.set(outline);
        }
        answer
    }
}

/// Does this for each of the pairs again and again, back and forth, until nothing is new.
pub(crate) fn repeat<T>(pairs: impl DoubleEndedIterator<Item = T> + Clone, mut add: impl FnMut(T) -> bool) {
    while pairs.clone().rev().fold(false, |new, it| add(it) | new)
        && pairs.clone().fold(false, |new, it| add(it) | new)
    {}
}

thread_local!(static OUTLINE: RefCell<Outline> = RefCell::default());

/// The tables of an outline, in the order of its first words.
#[derive(Clone, Copy)]
enum Table {
    Edges,
    Regions,
    Universals,
    Loans,
    Holders,
    Spans,
    Locations,
    Blocks,
    Predecessors,
    Successors,
    BlockOf,
    Groups,
}

const NUM_TABLES: usize = Table::Groups as usize + 1;

/// How many pairs of words come before the intervals: `accept` needs some, and then the outline starts with two
/// words for each table.
const FIRST: usize = verified_polonius::SPARE + NUM_TABLES;

/// If there are more accesses than this to look at for a loan, we find out first where the loan gets to.
const MANY: usize = 64;

/// This stands for all variables.
const NO_LOCAL: u32 = u32::MAX;

/// By this number we put in order what happens to variables.
fn position(local: u32, point: u32) -> u64 {
    u64::from(local) << 32 | u64::from(point)
}

/// What we claim about the regions of an SCC: a row of `Table::Regions`.
#[derive(Clone, Copy, Default)]
struct Claim {
    /// `LOAN` etc.
    flags: u32,
    /// The universal regions that they outlive, as bits. Only the first 32.
    ends: u32,
    /// Whether they outlive any universal region.
    has_ends: bool,
    /// If a loan may get there, but they do not matter everywhere: where they do.
    spans: Rows,
}

/// A loan may get there.
const LOAN: u32 = 1;
/// The regions matter at all points.
const EVERYWHERE: u32 = 2;
/// The SCC consists of the region of a loan and nothing else. This is not a part of the outline.
const ALONE: u32 = 4;

/// Some consecutive rows of `Table::Spans` or `Table::Locations`: the first, and one past the last.
#[derive(Clone, Copy, Default)]
struct Rows(u32, u32);

/// These rows of `Outline::spans`.
fn part(spans: &[[u32; 2]], rows: Rows) -> &[[u32; 2]] {
    &spans[FIRST..][rows.0 as usize..rows.1 as usize]
}

/// Those of the accesses that are in these intervals. Everything is in order.
fn within<'a, T>(
    accesses: [&'a [(u64, T)]; 2],
    spans: &'a [[u32; 2]],
) -> impl Iterator<Item = &'a (u64, T)> {
    accesses.into_iter().flat_map(move |mut accesses| {
        let mut spans = spans;
        std::iter::from_fn(move || {
            loop {
                let (access, rest) = accesses.split_first()?;
                let point = access.0 as u32;
                if spans.first()?[1] < point {
                    spans = &spans[spans.partition_point(|it| it[1] < point)..];
                }
                let first = spans.first()?[0];
                if first <= point {
                    accesses = rest;
                    return Some(access);
                }
                accesses = &accesses[accesses.partition_point(|it| (it.0 as u32) < first)..];
            }
        })
    })
}

/// What the outline says about the variable of a holder.
#[derive(Clone, Copy, Default)]
struct Life {
    /// Where it is live, where it is used (or dropped), and where it is defined.
    live: Rows,
    uses: Rows,
    defs: Rows,
    /// Only for drops, and only if it matters: where the variable may hold a value, where it or a part of it
    /// gets one, and where all of it is moved out.
    full: Rows,
    fills: Rows,
    moves: Rows,
}

impl Life {
    /// A holder with the regions from `first` on, up to but not including `end`.
    fn holder(self, first: RegionVid, end: RegionVid) -> [u32; 14] {
        let Life { live, uses, defs, full, fills, moves } = self;
        let mut row = [first.as_u32(), end.as_u32(), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        for (cells, rows) in row[2..].chunks_mut(2).zip([live, uses, defs, full, fills, moves]) {
            cells.copy_from_slice(&[rows.0, rows.1]);
        }
        row
    }
}

/// The outline of a function while it is written. There is one for each thread, to allocate less.
#[derive(Default)]
struct Outline {
    /// `Table::Spans`, from the pair with number `FIRST` on. In a large function that is nearly everything. So it stays
    /// where it is, and `join` makes this the whole outline.
    spans: Vec<[u32; 2]>,
    /// The other tables. Two of them are added only at the end.
    words: Vec<u32>,
    locations: Vec<u32>,
    groups: Vec<[u32; 2]>,
    /// For each table: where it starts in `words`, and how many rows it has.
    tables: [[u32; 2]; NUM_TABLES],
    claims: IndexVec<ConstraintSccIndex, Claim>,
    /// 32 of the universal regions that each SCC outlives, see `find_ends`.
    ends: IndexVec<ConstraintSccIndex, u32>,
    conditions: Conditions,
    /// Whether a universal region has to outlive another one, but this is not known and cannot be a condition.
    has_region_error: bool,
    /// Whether to leave out what only follows from `'static` outliving everything.
    is_precise: bool,
    /// Then these are the `ends` of each region, and those in the first group.
    precise_ends: IndexVec<RegionVid, u32>,
    first_precise_ends: IndexVec<RegionVid, u32>,
    /// All relations between universal regions that are not known, with those that follow from others.
    suspects: Conditions,
    /// The suspected loans.
    open: Vec<Suspect>,
    /// How many regions each SCC has.
    members: IndexVec<ConstraintSccIndex, u32>,
    /// Where the regions of loans matter.
    loan_spans: Vec<[u32; 2]>,
    successors: Vec<u32>,
    /// Where the regions of an SCC have to matter although rustc says no: see `describe`.
    more_spans: Vec<(ConstraintSccIndex, [u32; 2])>,
    walk: Walk,
}

/// Follows a variable along the control flow, in one direction.
#[derive(Default)]
struct Walk {
    /// What has been found. The intervals may overlap.
    spans: Vec<[u32; 2]>,
    /// From where to go on.
    stack: Vec<PointIndex>,
    /// The blocks that were on the stack from one of their ends on.
    seen: Option<DenseBitSet<BasicBlock>>,
    blocks: Vec<BasicBlock>,
}

impl Walk {
    fn start(&mut self, num_blocks: usize) {
        self.spans.clear();
        self.stack.clear();
        let seen = self.seen.get_or_insert_with(|| DenseBitSet::new_empty(0));
        if seen.domain_size() < num_blocks {
            *seen = DenseBitSet::new_empty(num_blocks);
        }
        for block in self.blocks.drain(..) {
            seen.remove(block);
        }
    }

    /// Whether it gets to `block` for the first time, from one of its ends.
    fn enter(&mut self, block: BasicBlock) -> bool {
        let is_new = self.seen.as_mut().is_some_and(|it| it.insert(block));
        if is_new {
            self.blocks.push(block);
        }
        is_new
    }

    /// Goes on at `point`, the start or the end of `block`, but only once.
    fn go(&mut self, block: BasicBlock, point: PointIndex) {
        if self.enter(block) {
            self.stack.push(point);
        }
    }
}

impl Outline {
    /// Returns `None` if it is clear that the answer would be no.
    fn describe(&mut self, f: &Function<'_, '_>, is_precise: bool) -> Option<()> {
        self.is_precise = is_precise;
        self.more_spans.clear();
        self.write(f)?;
        if !self.more_spans.is_empty() {
            // * A region is a part of `impl Trait` that matters only by the rule in `live.rs`.
            // * Of a variable with a drop, one part after the other is moved out. rustc knows that this drop does
            //   nothing, but the check knows only about moves of the whole variable.
            // So we claim that the regions matter there, too. Often no loan minds.
            self.more_spans.sort_unstable();
            self.write(f)?;
        }
        Some(())
    }

    fn write(&mut self, f: &Function<'_, '_>) -> Option<()> {
        self.words.clear();
        self.spans.clear();
        self.spans.resize(FIRST, [0; 2]);
        // `useFrom` is never 0. And see `add_loans`: at this location there is nothing.
        self.locations.clear();
        self.locations.push(f.regioncx.liveness_constraints.location_map().num_points() as u32);
        self.groups.clear();
        self.tables = [[0; 2]; NUM_TABLES];
        self.has_region_error = false;
        self.open.clear();

        self.add_constraints(f);
        let start = self.words.len();
        self.add_universals(f);
        if self.has_region_error && !self.is_precise {
            // The same as in `check`.
            self.words.truncate(start);
            self.groups.clear();
            self.is_precise = true;
            self.add_universals(f);
        }
        if f.borrow_set.len() == 0 {
            self.add_regions(f);
        } else {
            self.find_loans(f);
            self.find_spans(f);
            self.add_regions(f);
            self.add_loans(f);
            self.add_holders(f)?;
            self.add_blocks(f);
            let start = self.words.len();
            self.words.extend_from_slice(&self.locations);
            self.finish(Table::Locations, start, 1);
        }
        self.join()
    }

    /// All words from `start` on are the rows of `table`.
    fn finish(&mut self, table: Table, start: usize, columns: usize) {
        let rows = (self.words.len() - start) / columns;
        self.tables[table as usize] = [start as u32, rows as u32];
    }

    /// Adds the other tables to the intervals.
    fn join(&mut self) -> Option<()> {
        let num_spans = self.spans.len() - FIRST;
        // All positions in the outline have to fit into a word.
        u32::try_from(2 * self.spans.len() + self.words.len() + 2 * self.groups.len() + 1).ok()?;
        // The outline does not start with the first pair, but with this one.
        let first = verified_polonius::SPARE;
        let offset = 2 * (self.spans.len() - first) as u32;
        // `groups` has positions in `words`.
        let start = self.words.len();
        self.words.extend(self.groups.as_flattened().iter().map(|it| it + offset));
        self.finish(Table::Groups, start, 2);
        if !self.words.len().is_multiple_of(2) {
            self.words.push(0);
        }
        self.spans.extend_from_slice(self.words.as_chunks().0);
        for (pair, [start, rows]) in self.spans[first..FIRST].iter_mut().zip(self.tables) {
            *pair = [start + offset, rows];
        }
        self.spans[first + Table::Spans as usize] = [2 * NUM_TABLES as u32, num_spans as u32];
        Some(())
    }

    fn add_constraints(&mut self, f: &Function<'_, '_>) {
        let start = self.words.len();
        let constraints = f.regioncx.constraints.outlives();
        self.words.extend(constraints.iter().flat_map(|c| [c.sup.as_u32(), c.sub.as_u32()]));
        self.words.extend(f.subsets.iter().flat_map(|&(sup, sub, _)| [sup.as_u32(), sub.as_u32()]));
        self.finish(Table::Edges, start, 2);
    }

    /// Finds out which universal regions each region outlives. Looks only at `group`: at most 32 of them, in order.
    fn find_ends(&mut self, f: &Function<'_, '_>, group: Range<u32>) {
        let sccs = &f.regioncx.constraint_sccs;
        let found = &mut self.ends;
        found.raw.clear();
        found.resize(sccs.num_sccs(), 0);
        let mut all = 0;
        for region in group.clone() {
            let end = 1 << (region - group.start);
            found[sccs.scc(RegionVid::from_u32(region))] |= end;
            all |= end;
        }
        // Every region is a successor of this one.
        let static_scc = sccs.scc(f.regioncx.universal_regions().fr_static);
        found[static_scc] = all;
        loop {
            for scc in sccs.all_sccs() {
                if scc == static_scc {
                    continue;
                }
                let successors = sccs.successors(scc).iter();
                found[scc] |= successors.fold(0, |ends, &it| ends | found[it]);
            }
            let mut done = true;
            for &(sup, sub, _) in f.subsets {
                let ends = found[sccs.scc(sub)];
                let sup = &mut found[sccs.scc(sup)];
                done &= *sup | ends == *sup;
                *sup |= ends;
            }
            if done {
                break;
            }
        }

        // Now region by region: those that have to outlive `'static` are all in its SCC, but nothing says that they
        // have to outlive each other.
        if self.is_precise {
            self.precise_ends.raw.clear();
            self.precise_ends.resize(f.regioncx.definitions.len(), 0);
            for region in group.clone() {
                self.precise_ends[RegionVid::from_u32(region)] = 1 << (region - group.start);
            }
            let constraints = f.regioncx.constraints.outlives().iter().map(|it| (it.sup, it.sub));
            let subsets = f.subsets.iter().map(|it| (it.0, it.1));
            repeat(constraints.chain(subsets), |(sup, sub)| {
                let ends = self.precise_ends[sub];
                let sup = &mut self.precise_ends[sup];
                let is_new = ends & !*sup != 0;
                *sup |= ends;
                is_new
            });
        }
    }

    /// Adds the universal regions, and what is known about them. This starts the `claims`.
    fn add_universals(&mut self, f: &Function<'_, '_>) {
        let sccs = &f.regioncx.constraint_sccs;
        self.conditions.clear();
        self.suspects.clear();
        self.claims.raw.clear();
        self.claims.resize(sccs.num_sccs(), Claim::default());
        let all = 0..f.regioncx.universal_regions().len() as u32;
        self.find_ends(f, 0..all.end.min(32));
        self.first_precise_ends.clone_from(&self.precise_ends);
        for (claim, &ends) in self.claims.iter_mut().zip(&self.ends) {
            claim.ends = ends;
            claim.has_ends = ends != 0;
        }
        let start = self.words.len();
        for region in all.clone() {
            let known = self.known(f, RegionVid::from_u32(region), 0);
            self.words.extend([region, known]);
        }
        self.finish(Table::Universals, start, 2);
        if all.end <= 32 {
            return;
        }

        self.groups.push([0; 2]); // not used
        for start in all.clone().step_by(32).skip(1) {
            self.find_ends(f, start..all.end.min(start + 32));
            for (claim, &ends) in self.claims.iter_mut().zip(&self.ends) {
                claim.has_ends |= ends != 0;
            }
            let ends_at = self.words.len() as u32;
            let mut words = std::mem::take(&mut self.words);
            words.extend(f.regioncx.regions().map(|region| self.ends_of(f, region)));
            self.words = words;
            let known_at = self.words.len() as u32;
            for region in all.clone() {
                let known = self.known(f, RegionVid::from_u32(region), start);
                self.words.push(known);
            }
            self.groups.push([ends_at, known_at]);
        }
        self.conditions.sort_unstable();
    }

    /// Which of the universal regions in the last group `region` has to outlive.
    fn ends_of(&self, f: &Function<'_, '_>, region: RegionVid) -> u32 {
        if self.is_precise {
            self.precise_ends[region]
        } else {
            self.ends[f.regioncx.constraint_sccs.scc(region)]
        }
    }

    /// Which of the universal regions in `self.ends` is `region` known to outlive? Bit 0 is for the one with number
    /// `start`. The others become conditions. If that is impossible, it is an error.
    fn known(&mut self, f: &Function<'_, '_>, region: RegionVid, start: u32) -> u32 {
        let relations = &f.regioncx.universal_region_relations;
        let sccs = &f.regioncx.constraint_sccs;
        let scc = sccs.scc(region);
        let mut known = self.ends_of(f, region);
        let mut ends = known;
        while ends != 0 {
            let end = ends.trailing_zeros();
            ends &= ends - 1;
            let other = RegionVid::from_u32(start + end);
            if relations.outlives(region, other) {
                continue;
            }
            known &= !(1 << end);
            self.suspects.push((region, other));
            if !f.may_have_conditions {
                self.has_region_error = true;
                continue;
            }
            // Regions of the same SCC outlive each other. So one of each SCC is enough for the relations between
            // SCCs, and the others need only a relation to this one, in both directions.
            let other_scc = sccs.scc(other);
            let is_first = f.regioncx.scc_representative(scc) == region;
            let is_other_first = f.regioncx.scc_representative(other_scc) == other;
            let is_enough =
                if scc == other_scc { is_first || is_other_first } else { is_first && is_other_first };
            if !is_enough {
                continue; // it follows from the others
            }
            if relations.non_local_lower_bounds(region).is_empty() {
                self.has_region_error = true; // the creator knows nothing about `region`
                continue;
            }
            self.conditions.push((region, other));
        }
        known
    }

    /// Finds out which regions a loan may get into.
    fn find_loans(&mut self, f: &Function<'_, '_>) {
        let sccs = &f.regioncx.constraint_sccs;
        let claims = &mut self.claims;
        self.members.raw.clear();
        self.members.resize(sccs.num_sccs(), 0);
        for region in f.regioncx.regions() {
            self.members[sccs.scc(region)] += 1;
        }
        for borrow in f.borrow_set.iter() {
            let scc = sccs.scc(borrow.region);
            claims[scc].flags = if self.members[scc] == 1 { LOAN | ALONE } else { LOAN };
        }
        // These are live everywhere, also if it is the region of a loan.
        for &region in f.regioncx.liveness_constraints.without_variable() {
            claims[sccs.scc(region)].flags &= !ALONE;
        }
        let static_scc = sccs.scc(f.regioncx.universal_regions().fr_static);
        loop {
            for scc in claims.indices().rev() {
                if claims[scc].flags & LOAN == 0 {
                    continue;
                }
                if scc == static_scc {
                    // The graph has an edge from `'static` to every region, but no loan gets there that way.
                    for constraint in f.regioncx.constraints.outlives() {
                        if sccs.scc(constraint.sup) == scc {
                            claims[sccs.scc(constraint.sub)].flags |= LOAN;
                        }
                    }
                } else {
                    for &successor in sccs.successors(scc) {
                        claims[successor].flags |= LOAN;
                    }
                }
            }
            let mut done = true;
            for &(sup, sub, _) in f.subsets {
                let sup = claims[sccs.scc(sup)].flags & LOAN;
                let sub = &mut claims[sccs.scc(sub)].flags;
                done &= *sub | sup == *sub;
                *sub |= sup;
            }
            if done {
                break;
            }
        }
    }

    /// Finds out where the regions matter that a loan may get into.
    fn find_spans(&mut self, f: &Function<'_, '_>) {
        let sccs = &f.regioncx.constraint_sccs;
        let num_points = f.regioncx.liveness_constraints.location_map().num_points();
        for scc in sccs.all_sccs() {
            let claim = self.claims[scc];
            if claim.flags & LOAN == 0 {
                continue;
            }
            let mut flags = LOAN;
            let mut spans = Rows::default();
            if claim.has_ends {
                flags |= EVERYWHERE;
            } else if claim.flags & ALONE != 0 {
                // rustc adds the location of the loan, but the region of a loan does not matter before
                // anything contains it. For `&mut` that would be a conflict of the loan with itself.
                let successors = sccs.successors(scc);
                if let &[successor] = successors {
                    flags |= self.claims[successor].flags;
                    spans = self.claims[successor].spans;
                } else {
                    let mut union = IntervalSet::new(num_points);
                    for &successor in successors {
                        let successor = self.claims[successor];
                        flags |= successor.flags;
                        for &[first, last] in self.rows(successor.spans) {
                            union.insert_range(PointIndex::from_u32(first)..=PointIndex::from_u32(last));
                        }
                    }
                    if flags & EVERYWHERE == 0 {
                        spans = self.add_spans(Some(&union));
                    }
                }
            } else {
                let points = f.regioncx.scc_values.points(scc);
                spans = if self.more_spans.is_empty() {
                    // Often they matter where those of a successor do.
                    let mut successors = sccs.successors(scc).iter().map(|&it| self.claims[it].spans);
                    match points.and_then(|it| successors.find(|&spans| self.are(spans, it))) {
                        Some(spans) => spans,
                        None => self.add_spans(points),
                    }
                } else {
                    let points = self.with_more_spans(f, scc, points);
                    self.add_spans(Some(&points))
                };
                if let [[0, last]] = *self.rows(spans)
                    && last as usize == num_points - 1
                {
                    flags |= EVERYWHERE;
                    spans = Rows::default();
                }
            }
            self.claims[scc] = Claim { flags, spans, ..claim };
        }
    }

    /// Adds the `more_spans` of the SCC, and those that its successors have got.
    fn with_more_spans(
        &self,
        f: &Function<'_, '_>,
        scc: ConstraintSccIndex,
        points: Option<&IntervalSet<PointIndex>>,
    ) -> IntervalSet<PointIndex> {
        let num_points = f.regioncx.liveness_constraints.location_map().num_points();
        let mut points = points.cloned().unwrap_or_else(|| IntervalSet::new(num_points));
        let mut insert = |[first, last]: [u32; 2]| {
            points.insert_range(PointIndex::from_u32(first)..=PointIndex::from_u32(last));
        };
        let first = self.more_spans.partition_point(|it| it.0 < scc);
        for &(_, span) in self.more_spans[first..].iter().take_while(|it| it.0 == scc) {
            insert(span);
        }
        for &successor in f.regioncx.constraint_sccs.successors(scc) {
            let claim = self.claims[successor];
            if claim.flags & EVERYWHERE != 0 {
                insert([0, num_points as u32 - 1]);
            }
            for &span in self.rows(claim.spans) {
                insert(span);
            }
        }
        points
    }

    fn rows(&self, rows: Rows) -> &[[u32; 2]] {
        part(&self.spans, rows)
    }

    /// All intervals from `start` on.
    fn rows_from(&self, start: usize) -> Rows {
        Rows((start - FIRST) as u32, (self.spans.len() - FIRST) as u32)
    }

    fn add_spans(&mut self, points: Option<&IntervalSet<PointIndex>>) -> Rows {
        let start = self.spans.len();
        if let Some(points) = points {
            let spans = points.iter_intervals();
            self.spans.extend(spans.map(|it| [it.start.as_u32(), it.last.as_u32()]));
        }
        self.rows_from(start)
    }

    /// Whether these intervals are the `points`.
    fn are(&self, spans: Rows, points: &IntervalSet<PointIndex>) -> bool {
        let points = points.iter_intervals().map(|it| [it.start.as_u32(), it.last.as_u32()]);
        self.rows(spans).iter().copied().eq(points)
    }

    fn add_regions(&mut self, f: &Function<'_, '_>) {
        let start = self.words.len();
        let sccs = &f.regioncx.constraint_sccs;
        self.words.extend(f.regioncx.regions().flat_map(|region| {
            let Claim { flags, mut ends, spans, .. } = self.claims[sccs.scc(region)];
            if self.is_precise {
                ends = self.first_precise_ends[region];
            }
            [flags, ends, spans.0, spans.1]
        }));
        self.finish(Table::Regions, start, 4);
    }

    /// Whether one of these intervals contains the interval from `first` to `last`.
    fn covers(&self, spans: Rows, [first, last]: [u32; 2]) -> bool {
        let spans = self.rows(spans);
        let next = spans.partition_point(|it| it[0] <= first);
        next != 0 && last <= spans[next - 1][1]
    }

    fn add_loans<'tcx>(&mut self, f: &Function<'_, 'tcx>) {
        let start = self.words.len();
        let sccs = &f.regioncx.constraint_sccs;
        let location_map = f.regioncx.liveness_constraints.location_map();
        let point = |location| location_map.point_from_location(location).as_u32();
        for borrow in f.borrow_set.iter() {
            let location = point(borrow.reserve_location);
            self.words.extend([borrow.region.as_u32(), location, 0, 0, 0, 0, 0, 0]);
        }
        self.finish(Table::Loans, start, 8);

        // Everything that may conflict with loans, by variable, and in the order of the locations.
        let accesses = self.accesses(f);
        let accesses_to = |local| {
            let accesses = &accesses[accesses.partition_point(|it| it.0 < position(local, 0))..];
            &accesses[..accesses.partition_point(|it| it.0 <= position(local, u32::MAX))]
        };
        let everywhere = [[0, location_map.num_points() as u32 - 1]];
        for (loan, borrow) in f.borrow_set.iter_enumerated() {
            let to_local = accesses_to(borrow.borrowed_place.local.as_u32());
            let candidates = [to_local, accesses_to(NO_LOCAL)];
            // A conflict is of interest only where the region of the loan matters.
            let claim = self.claims[sccs.scc(borrow.region)];
            let mut spans =
                if claim.flags & EVERYWHERE != 0 { &everywhere } else { part(&self.spans, claim.spans) };
            // And only where the loan gets to. But mostly, it takes longer to find that out.
            let mut scope = None;
            if to_local.len() > MANY && within(candidates, spans).nth(MANY).is_some() {
                let found = scope.insert(self.add_scope(f, loan, to_local));
                spans = part(&self.spans, found.0);
            }
            let conflicts = within(candidates, spans)
                .filter(|it| it.1.conflicts_with(f.tcx, f.body, f.borrow_set, loan, false))
                .map(|it| it.0 as u32);
            let first = self.locations.len() as u32;
            self.locations.extend(conflicts);
            let mut conflicts = Rows(first, self.locations.len() as u32);
            let is_empty = conflicts.0 == conflicts.1;
            if is_empty && scope.is_none() {
                continue;
            }
            let (scope, kills) = scope.unwrap_or_else(|| self.add_scope(f, loan, to_local));
            // The outline does not have those in the scope. So if the quick check accepts it, there are no others.
            let mut suspects = Vec::new();
            let mut end = conflicts.0;
            for i in conflicts.0..conflicts.1 {
                let location = self.locations[i as usize];
                if self.covers(scope, [location, location]) {
                    suspects.push(location);
                } else {
                    self.locations[end as usize] = location;
                    end += 1;
                }
            }
            if !suspects.is_empty() {
                let scope = self.rows(scope).to_vec();
                self.open.push(Suspect { loan, accesses: suspects, scope });
                conflicts.1 = end;
            }
            if conflicts.0 == conflicts.1 {
                // If nothing is listed, nobody verifies the scope. This is the location where there is nothing.
                conflicts = Rows(0, 1);
            }
            let row = start + 8 * loan.index();
            self.words[row + 2..row + 8]
                .copy_from_slice(&[scope.0, scope.1, conflicts.0, conflicts.1, kills.0, kills.1]);
        }
    }

    /// Everything that may conflict with loans at a location where their regions matter, each with its `position`.
    /// Those that may conflict with loans of all variables come last.
    fn accesses<'tcx>(&mut self, f: &Function<'_, 'tcx>) -> Vec<(u64, Access<'tcx>)> {
        // To look at a location for nothing takes less time than to put very many intervals in order.
        let location_map = f.regioncx.liveness_constraints.location_map();
        let num_points = location_map.num_points();
        let mut spans = std::mem::take(&mut self.loan_spans);
        spans.clear();
        for borrow in f.borrow_set.iter() {
            let claim = self.claims[f.regioncx.constraint_sccs.scc(borrow.region)];
            spans.extend_from_slice(self.rows(claim.spans));
            if claim.flags & EVERYWHERE != 0 || spans.len() > num_points {
                spans.clear();
                spans.push([0, num_points as u32 - 1]);
                break;
            }
        }
        spans.sort_unstable();
        let mut next = 0;
        let locations = spans.iter().flat_map(|&[first, last]| {
            let points = first.max(next)..last + 1;
            next = next.max(last + 1);
            points.map(|it| location_map.to_location(PointIndex::from_u32(it)))
        });
        let mut accesses = Vec::new();
        for_each_access(f.tcx, f.body, f.borrow_set, f.borrow_set.iter(), false, locations, |access| {
            let point = location_map.point_from_location(access.location).as_u32();
            let local = access.local().map_or(NO_LOCAL, Local::as_u32);
            accesses.push((position(local, point), access));
        });
        accesses.sort_unstable_by_key(|it| it.0);
        self.loan_spans = spans;
        accesses
    }

    fn listed(&self, rows: Rows) -> &[u32] {
        &self.locations[rows.0 as usize..rows.1 as usize]
    }

    fn add_locations(&mut self, locations: impl Iterator<Item = u32>) -> Rows {
        let start = self.locations.len() as u32;
        self.locations.extend(locations);
        Rows(start, self.locations.len() as u32)
    }

    /// Finds out where a loan gets to, and where it is killed on the way. `accesses` are those to its variable.
    fn add_scope<'tcx>(
        &mut self,
        f: &Function<'_, 'tcx>,
        loan: BorrowIndex,
        accesses: &[(u64, Access<'tcx>)],
    ) -> (Rows, Rows) {
        let location_map = f.regioncx.liveness_constraints.location_map();
        let borrow = &f.borrow_set[loan];
        let claim = self.claims[f.regioncx.constraint_sccs.scc(borrow.region)];
        let everywhere = [[0, location_map.num_points() as u32 - 1]];
        let spans =
            if claim.flags & EVERYWHERE != 0 { &everywhere } else { part(&self.spans, claim.spans) };
        let is_killed_at = |location| {
            overwritten_place(f.body, location).is_some_and(|place| {
                place.local == borrow.borrowed_place.local && is_killed(f.tcx, f.body, borrow, place)
            })
        };

        let walk = &mut self.walk;
        walk.start(f.body.basic_blocks.len());
        let first_kill = self.locations.len() as u32;
        let issued = location_map.point_from_location(borrow.reserve_location);
        if is_killed_at(borrow.reserve_location) {
            self.locations.push(issued.as_u32());
        } else {
            walk.stack.push(issued + 1); // a loan is made by a statement, and there is another one after it
        }
        while let Some(first) = walk.stack.pop() {
            let mut block = location_map.to_location(first).block;
            let first = first.as_u32();
            let next = spans.partition_point(|it| it[0] <= first);
            let Some(&[_, end]) = spans[..next].last().filter(|it| first <= it[1]) else { continue };
            // The loan goes on until the region does not matter any more, or it is killed, or control flows
            // somewhere else.
            let mut accesses = &accesses[accesses.partition_point(|it| (it.0 as u32) < first)..];
            let last = loop {
                let last_of_block = location_map.terminator(block).as_u32();
                let last = end.min(last_of_block);
                let mut killed = None;
                while let Some((access, rest)) = accesses.split_first()
                    && access.0 as u32 <= last
                    && killed.is_none()
                {
                    killed = is_killed_at(access.1.location).then_some(access.0 as u32);
                    accesses = rest;
                }
                if let Some(killed) = killed {
                    self.locations.push(killed);
                    break killed;
                }
                if last != last_of_block {
                    break last;
                }
                let next = block + 1;
                let mut goes_on = false;
                for successor in f.body.basic_blocks[block].terminator().successors() {
                    if successor == next && last < end {
                        goes_on |= walk.enter(next);
                    } else {
                        walk.go(successor, location_map.entry_point(successor));
                    }
                }
                if !goes_on {
                    break last;
                }
                block = next;
            };
            walk.spans.push([first, last]);
        }
        self.locations[first_kill as usize..].sort_unstable();
        let kills = Rows(first_kill, self.locations.len() as u32);
        (self.add_found(), kills)
    }

    /// Whether a loan may get into a region, and it does not matter everywhere.
    fn is_limited(&self, scc: ConstraintSccIndex) -> bool {
        self.claims[scc].flags & (LOAN | EVERYWHERE) == LOAN
    }

    /// Each region of a variable needs a holder. A loan does not get into most of them, or they matter
    /// everywhere: then a holder is enough that says nothing.
    fn add_holders(&mut self, f: &Function<'_, '_>) -> Option<()> {
        let start = self.words.len();
        let sccs = &f.regioncx.constraint_sccs;

        // These are the regions from `first` on until the next one that needs more.
        let mut first = RegionVid::ZERO;
        // The regions below `covered` that need more have it already.
        let mut covered = first;
        let mut local = Local::ZERO;
        let last_local = f.local_regions.last_index()?;
        let mut live_regions = None;
        for region in f.regioncx.regions() {
            if !self.is_limited(sccs.scc(region)) {
                continue;
            }
            if first < region {
                self.words.extend(Life::default().holder(first, region));
            }
            first = region + 1;
            if region < covered {
                continue;
            }
            while local < last_local && f.local_regions[local + 1] <= region {
                local += 1;
                live_regions = None;
            }
            if local == last_local || region < f.local_regions[local] {
                continue; // no variable has it
            }
            let ty = f.body.local_decls[local].ty;
            if !ty.has_aliases() {
                covered = f.local_regions[local + 1];
            } else {
                // Some of its regions don't matter.
                let live_regions = live_regions.get_or_insert_with(|| {
                    let mut found = Vec::new();
                    LiveRegions::new(f.tcx)
                        .for_each(ty, |region| found.push(f.regioncx.to_region_vid(region)));
                    found
                });
                if !live_regions.contains(&region) {
                    continue;
                }
                covered = region + 1;
            }
            let life = self.add_life(f, local, region)?;
            self.words.extend(life.holder(region, covered));
            if ty.has_aliases() {
                self.need_spans(sccs.scc(region), life.live);
            }
        }
        let end = f.regioncx.definitions.next_index();
        if first < end {
            self.words.extend(Life::default().holder(first, end));
        }

        // All regions of a variable with a destructor have the same life. One holder has as many as it can.
        let mut last_life = None;
        let mut holder: Option<(Life, RegionVid, RegionVid)> = None;
        for &(local, region) in f.drops {
            let region = RegionVid::from(region);
            if !self.is_limited(sccs.scc(region)) {
                continue;
            }
            let life = match last_life {
                Some((it, life)) if it == local => {
                    if let Some((_, _, end)) = &mut holder
                        && *end == region
                    {
                        *end = region + 1;
                        continue;
                    }
                    life
                }
                _ => {
                    let life = self.add_drop_life(f, local)?;
                    last_life = Some((local, life));
                    life
                }
            };
            if let Some((life, first, end)) = holder.replace((life, region, region + 1)) {
                self.words.extend(life.holder(first, end));
            }
        }
        if let Some((life, first, end)) = holder {
            self.words.extend(life.holder(first, end));
        }
        self.finish(Table::Holders, start, 14);

        // In the facts one more variable has these, and it is used everywhere. That adds nothing to a region
        // that matters everywhere already or has no loan. If there is another one, the exact check decides.
        let mut without_variable = f.regioncx.liveness_constraints.without_variable().iter();
        if without_variable.any(|&region| self.is_limited(sccs.scc(region))) { None } else { Some(()) }
    }

    /// The regions of this SCC have to matter in all of these `spans`.
    fn need_spans(&mut self, scc: ConstraintSccIndex, spans: Rows) {
        for i in spans.0..spans.1 {
            let span = self.spans[FIRST + i as usize];
            if !self.covers(self.claims[scc].spans, span) {
                self.more_spans.push((scc, span));
            }
        }
    }

    /// The regions that the destructor of this variable may use.
    fn drops<'a>(f: &Function<'a, '_>, local: Local) -> &'a [(Local, PoloniusRegionVid)] {
        let first = f.drops.partition_point(|it| it.0 < local);
        let drops = &f.drops[first..];
        &drops[..drops.partition_point(|it| it.0 == local)]
    }

    /// Where `local` is live because it is used later. `region` is one of its regions.
    fn add_life(&mut self, f: &Function<'_, '_>, local: Local, region: RegionVid) -> Option<Life> {
        if !f.local_use_map.covers(local) {
            return None;
        }
        let uses = self.add_locations(f.local_use_map.uses(local).map(|it| it.as_u32()));
        let defs = self.add_definitions(f, local);
        // rustc has found out where this region is live because of the variable. That includes its drops. And there is
        // nothing if the region is a part of `impl Trait` that matters only by the rule in `live.rs`.
        let points = f.regioncx.liveness_constraints.point_liveness(region);
        let is_known = points.is_some_and(|it| !it.is_empty());
        let live = if is_known && Self::drops(f, local).is_empty() {
            self.add_spans(points)
        } else {
            let life = Life { uses, defs, ..Life::default() };
            self.find_live(f, life, None, |_, _| true);
            self.add_found()
        };
        Some(Life { live, uses, defs, ..Life::default() })
    }

    /// Where `local` is live because it is dropped later.
    fn add_drop_life(&mut self, f: &Function<'_, '_>, local: Local) -> Option<Life> {
        if !f.local_use_map.covers(local) {
            return None;
        }
        let sccs = &f.regioncx.constraint_sccs;
        let uses = self.add_locations(f.local_use_map.drops(local).map(|it| it.as_u32()));
        let defs = self.add_definitions(f, local);
        let mut life = Life { uses, defs, ..Life::default() };
        let mut limited: Vec<_> = Self::drops(f, local)
            .iter()
            .map(|it| sccs.scc(it.1.into()))
            .filter(|&it| self.is_limited(it))
            .collect();
        limited.sort_unstable();
        limited.dedup();

        // Often it is enough to go back from the drops to the definitions.
        let matters_there = |outline: &Outline, span| {
            limited.iter().all(|&it| outline.covers(outline.claims[it].spans, span))
        };
        if self.find_live(f, life, None, matters_there) {
            life.live = self.add_found();
            return Some(life);
        }

        // Otherwise it is moved out before some of the drops, as before every `await`. They do nothing.
        self.add_fills(f, local, &mut life);
        self.find_full(f, life);
        life.full = self.add_found();
        self.find_live(f, life, Some(life.full), |_, _| true);
        life.live = self.add_found();
        for scc in limited {
            self.need_spans(scc, life.live);
        }
        Some(life)
    }

    fn add_definitions(&mut self, f: &Function<'_, '_>, local: Local) -> Rows {
        let defs = self.add_locations(f.local_use_map.defs(local).map(|it| it.as_u32()));
        // The use map has the last one first.
        self.locations[defs.0 as usize..].reverse();
        debug_assert!(self.listed(defs).is_sorted());
        defs
    }

    /// Adds the locations where `local` or a part of it gets a value, and those where all of it is moved out.
    /// This has to agree with `emit_move_facts`.
    fn add_fills(&mut self, f: &Function<'_, '_>, local: Local, life: &mut Life) {
        let location_map = f.regioncx.liveness_constraints.location_map();
        let point = |location| location_map.point_from_location(location).as_u32();
        let start = self.locations.len();
        let Some(path) = f.move_data.rev_lookup.find_local(local) else {
            // It never has one.
            life.fills = Rows(start as u32, start as u32);
            return;
        };
        // A value that comes in the middle of a statement is there afterwards, even if the same statement moves
        // the old one out. The other values come before the first statement of a block.
        let mut at_start = Vec::new();
        let mut paths = vec![path];
        while let Some(path) = paths.pop() {
            paths.extend(f.move_data.move_paths[path].children(&f.move_data.move_paths).map(|it| it.0));
            for &init in &f.move_data.init_path_map[path] {
                let init = f.move_data.inits[init];
                let InitLocation::Statement(location) = init.location else {
                    at_start.push(0); // an argument
                    continue;
                };
                let data = &f.body.basic_blocks[location.block];
                if init.kind == InitKind::NonPanicPathOnly
                    && location.statement_index == data.statements.len()
                {
                    for block in data.terminator().successors() {
                        if !f.body.basic_blocks[block].is_cleanup {
                            at_start.push(location_map.entry_point(block).as_u32());
                        }
                    }
                } else {
                    self.locations.push(point(location));
                }
            }
        }
        self.locations[start..].sort_unstable();
        let filled = start..self.locations.len();
        self.locations.extend(at_start);
        life.fills = Rows(start as u32, self.locations.len() as u32);

        let start = self.locations.len();
        for &moved in &f.move_data.move_out_path_map[path] {
            let point = point(f.move_data.move_outs[moved].source);
            // If the same statement also puts something in, then the variable holds this afterwards.
            if self.locations[filled.clone()].binary_search(&point).is_err() {
                self.locations.push(point);
            }
        }
        self.locations[start..].sort_unstable();
        life.moves = Rows(start as u32, self.locations.len() as u32);
    }

    /// Finds out where a variable is live: before the `uses` of `life`, back to its `defs`. If it may hold
    /// something only in `full`, then nothing else counts. Gives up and returns `false` if `is_fine` does so for
    /// one of the intervals.
    fn find_live(
        &mut self,
        f: &Function<'_, '_>,
        life: Life,
        full: Option<Rows>,
        is_fine: impl Fn(&Outline, [u32; 2]) -> bool,
    ) -> bool {
        let location_map = f.regioncx.liveness_constraints.location_map();
        let predecessors = f.body.basic_blocks.predecessors();
        let mut walk = std::mem::take(&mut self.walk);
        walk.start(f.body.basic_blocks.len());
        let defs = self.listed(life.defs);
        let moves = self.listed(life.moves);
        // Of these ascending locations, the last one before `last`.
        let before = |list: &[u32], last| list[..list.partition_point(|&it| it < last)].last().copied();
        // The interval of `full` that contains `point`.
        let full_around = |full: Rows, point| {
            let spans = self.rows(full);
            let next = spans.partition_point(|it| it[0] <= point);
            spans[..next].last().filter(|it| point <= it[1])
        };
        walk.stack.extend(self.listed(life.uses).iter().map(|&it| PointIndex::from_u32(it)));
        let mut found = true;
        while let Some(last) = walk.stack.pop() {
            let block_start = location_map.to_block_start(last).as_u32();
            let last = last.as_u32();
            let mut start = block_start;
            if let Some(full) = full {
                let Some(span) = full_around(full, last) else { continue };
                start = start.max(span[0]);
                if let Some(moved) = before(moves, last) {
                    start = start.max(moved + 1);
                }
            }
            if let Some(def) = before(defs, last) {
                start = start.max(def + 1);
            }
            if !is_fine(self, [start, last]) {
                found = false;
                break;
            }
            walk.spans.push([start, last]);
            if start != block_start {
                continue;
            }
            let block = location_map.to_location(PointIndex::from_u32(start)).block;
            for &block in &predecessors[block] {
                let end = location_map.terminator(block);
                if defs.binary_search(&end.as_u32()).is_err()
                    && moves.binary_search(&end.as_u32()).is_err()
                {
                    walk.go(block, end);
                }
            }
        }
        self.walk = walk;
        found
    }

    /// Finds out where a variable may hold something: from the `fills` of `life` on, until it is moved out.
    fn find_full(&mut self, f: &Function<'_, '_>, life: Life) {
        let location_map = f.regioncx.liveness_constraints.location_map();
        let mut walk = std::mem::take(&mut self.walk);
        walk.start(f.body.basic_blocks.len());
        let moves = self.listed(life.moves);
        walk.stack.extend(self.listed(life.fills).iter().map(|&it| PointIndex::from_u32(it)));
        while let Some(first) = walk.stack.pop() {
            let block = location_map.to_location(first).block;
            let end = location_map.terminator(block).as_u32();
            let first = first.as_u32();
            let moved = moves.get(moves.partition_point(|&it| it < first)).filter(|&&it| it <= end);
            walk.spans.push([first, *moved.unwrap_or(&end)]);
            if moved.is_none() {
                for block in f.body.basic_blocks[block].terminator().successors() {
                    walk.go(block, location_map.entry_point(block));
                }
            }
        }
        self.walk = walk;
    }

    /// Adds what the walk has found.
    fn add_found(&mut self) -> Rows {
        let start = self.spans.len();
        self.walk.spans.sort(); // many of them are in order already
        for &span in &self.walk.spans {
            match self.spans[start..].last_mut() {
                Some(last) if span[0] <= last[1] + 1 => last[1] = last[1].max(span[1]),
                _ => self.spans.push(span),
            }
        }
        self.rows_from(start)
    }

    fn add_blocks(&mut self, f: &Function<'_, '_>) {
        let blocks = &f.body.basic_blocks;
        let predecessors = blocks.predecessors();
        let start = self.words.len();
        self.successors.clear();
        let mut row = [0; 3];
        for (block, data) in blocks.iter_enumerated() {
            self.words.extend_from_slice(&row);
            self.successors.extend(data.terminator().successors().map(|it| it.as_u32()));
            row[0] += data.statements.len() as u32 + 1;
            row[1] += predecessors[block].len() as u32;
            row[2] = self.successors.len() as u32;
        }
        self.words.extend_from_slice(&row);
        self.finish(Table::Blocks, start, 3);

        let start = self.words.len();
        self.words.extend(predecessors.iter().flatten().map(|it| it.as_u32()));
        self.finish(Table::Predecessors, start, 1);

        let start = self.words.len();
        self.words.extend_from_slice(&self.successors);
        self.finish(Table::Successors, start, 1);

        let start = self.words.len();
        for (block, data) in blocks.iter_enumerated() {
            let end = self.words.len() + data.statements.len() + 1;
            self.words.resize(end, block.as_u32());
        }
        self.finish(Table::BlockOf, start, 1);
    }
}
