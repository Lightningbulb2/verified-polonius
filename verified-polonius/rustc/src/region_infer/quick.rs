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
//! What the outline says about constraints, loans, conflicts, uses of variables and control flow has to be
//! true and complete. Where regions matter and where variables are live are only claims: the check looks for
//! mistakes there.

use std::cell::RefCell;
use std::ops::Range;

use rustc_index::IndexVec;
use rustc_index::interval::IntervalSet;
use rustc_middle::mir::{Body, Local};
use rustc_middle::ty::{RegionVid, TyCtxt, TypeVisitableExt};
use rustc_mir_dataflow::points::PointIndex;

use super::region_context::RegionInferenceContextInner;
use crate::BorrowIndex;
use crate::borrow_set::BorrowSet;
use crate::constraints::ConstraintSccIndex;
use crate::live::LiveRegions;
use crate::polonius::legacy::{
    PoloniusRegionVid, Subset, for_each_loan_invalidation, for_each_loan_kill,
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
    /// Which regions the destructor of a variable may use. Without duplicates.
    pub(crate) drops: &'a [(Local, PoloniusRegionVid)],
    /// Whether this is a closure whose creator may get conditions that Polonius would not ask for.
    pub(crate) may_have_conditions: bool,
}

/// These universal regions have to outlive those. What else has to follows from that.
pub(crate) type Conditions = Vec<(RegionVid, RegionVid)>;

impl<'tcx> Function<'_, 'tcx> {
    /// Asks the quick check. If it says yes, Polonius finds no error, or only such that these conditions are not
    /// known to hold.
    pub(crate) fn accept(&self) -> Option<Conditions> {
        // Not borrowed for the whole time: queries may lead to another function.
        let mut outline = OUTLINE.take();
        let accepted = outline.describe(self).is_some()
            && verified_polonius::accept(&outline.words, !outline.conditions.is_empty());
        let conditions = std::mem::take(&mut outline.conditions);
        if outline.words.capacity() < 1 << 20 {
            OUTLINE.set(outline);
        }
        accepted.then_some(conditions)
    }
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

/// The outline of a function while it is written. There is one for each thread, to allocate less.
#[derive(Default)]
struct Outline {
    /// The outline itself. Two tables are added only at the end.
    words: Vec<u32>,
    spans: Vec<[u32; 2]>,
    locations: Vec<u32>,
    claims: IndexVec<ConstraintSccIndex, Claim>,
    /// 32 of the universal regions that each SCC outlives, see `find_ends`.
    ends: IndexVec<ConstraintSccIndex, u32>,
    conditions: Conditions,
    /// How many regions each SCC has.
    members: IndexVec<ConstraintSccIndex, u32>,
    /// Where the regions of loans matter, and what we claim about them.
    loan_spans: Vec<[u32; 2]>,
    loan_claims: IndexVec<BorrowIndex, Claim>,
    conflicts: Vec<(BorrowIndex, u32)>,
    successors: Vec<u32>,
    /// Where the regions of an SCC have to matter although rustc says no: see `describe`.
    more_spans: Vec<(ConstraintSccIndex, [u32; 2])>,
}

impl Outline {
    /// Returns `None` if it is clear that the answer would be no.
    fn describe(&mut self, f: &Function<'_, '_>) -> Option<()> {
        self.more_spans.clear();
        self.write(f)?;
        if !self.more_spans.is_empty() {
            // * A variable has a drop where it is always moved out already, as after every `await`. rustc knows
            //   that this drop does nothing, but the check does not.
            // * A region is a part of `impl Trait` that matters only by the rule in `live.rs`.
            // So we claim that the regions matter there, too. Often no loan minds.
            self.write(f)?;
        }
        Some(())
    }

    fn write(&mut self, f: &Function<'_, '_>) -> Option<()> {
        self.words.clear();
        self.words.resize(2 * (Table::Groups as usize + 1), 0);
        self.spans.clear();
        self.locations.clear();
        self.locations.push(0); // `useFrom` is never 0

        self.add_constraints(f);
        self.add_universals(f)?;
        if f.borrow_set.len() == 0 {
            self.add_regions(f);
            return Some(());
        }
        self.find_loans(f);
        self.find_spans(f);
        self.add_regions(f);
        self.add_loans(f)?;
        self.add_holders(f)?;
        self.add_blocks(f);

        let start = self.words.len();
        self.words.extend_from_slice(self.spans.as_flattened());
        self.finish(Table::Spans, start, 2);
        let start = self.words.len();
        self.words.extend_from_slice(&self.locations);
        self.finish(Table::Locations, start, 1);
        Some(())
    }

    /// All words from `start` on are the rows of `table`.
    fn finish(&mut self, table: Table, start: usize, columns: usize) {
        let rows = (self.words.len() - start) / columns;
        self.words[2 * table as usize] = start as u32;
        self.words[2 * table as usize + 1] = rows as u32;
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
    }

    /// Adds the universal regions, and what is known about them. This starts the `claims`.
    fn add_universals(&mut self, f: &Function<'_, '_>) -> Option<()> {
        let sccs = &f.regioncx.constraint_sccs;
        self.conditions.clear();
        self.claims.raw.clear();
        self.claims.resize(sccs.num_sccs(), Claim::default());
        let all = 0..f.regioncx.universal_regions().len() as u32;
        self.find_ends(f, 0..all.end.min(32));
        for (claim, &ends) in self.claims.iter_mut().zip(&self.ends) {
            claim.ends = ends;
            claim.has_ends = ends != 0;
        }
        let start = self.words.len();
        for region in all.clone() {
            let known = self.known(f, RegionVid::from_u32(region), 0)?;
            self.words.extend([region, known]);
        }
        self.finish(Table::Universals, start, 2);
        if all.end <= 32 {
            return Some(());
        }

        // Row 0 is not used.
        let mut groups = vec![[0; 2]];
        for start in all.clone().step_by(32).skip(1) {
            self.find_ends(f, start..all.end.min(start + 32));
            for (claim, &ends) in self.claims.iter_mut().zip(&self.ends) {
                claim.has_ends |= ends != 0;
            }
            let ends_at = self.words.len() as u32;
            self.words.extend(f.regioncx.regions().map(|region| self.ends[sccs.scc(region)]));
            let known_at = self.words.len() as u32;
            for region in all.clone() {
                let known = self.known(f, RegionVid::from_u32(region), start)?;
                self.words.push(known);
            }
            groups.push([ends_at, known_at]);
        }
        let start = self.words.len();
        self.words.extend_from_slice(groups.as_flattened());
        self.finish(Table::Groups, start, 2);
        self.conditions.sort_unstable();
        Some(())
    }

    /// Which of the universal regions in `self.ends` is `region` known to outlive? Bit 0 is for the one with number
    /// `start`. The others become conditions, or `None` if that is impossible.
    fn known(&mut self, f: &Function<'_, '_>, region: RegionVid, start: u32) -> Option<u32> {
        let relations = &f.regioncx.universal_region_relations;
        let sccs = &f.regioncx.constraint_sccs;
        let scc = sccs.scc(region);
        let mut known = self.ends[scc];
        let mut ends = known;
        while ends != 0 {
            let end = ends.trailing_zeros();
            ends &= ends - 1;
            let other = RegionVid::from_u32(start + end);
            if relations.outlives(region, other) {
                continue;
            }
            if !f.may_have_conditions {
                return None;
            }
            known &= !(1 << end);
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
                return None; // the creator knows nothing about `region`
            }
            self.conditions.push((region, other));
        }
        Some(known)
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
                    self.add_spans(points)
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
        for &(_, span) in self.more_spans.iter().filter(|it| it.0 == scc) {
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
        &self.spans[rows.0 as usize..rows.1 as usize]
    }

    fn add_spans(&mut self, points: Option<&IntervalSet<PointIndex>>) -> Rows {
        let start = self.spans.len() as u32;
        if let Some(points) = points {
            let spans = points.iter_intervals();
            self.spans.extend(spans.map(|it| [it.start.as_u32(), it.last.as_u32()]));
        }
        Rows(start, self.spans.len() as u32)
    }

    fn add_regions(&mut self, f: &Function<'_, '_>) {
        let start = self.words.len();
        let sccs = &f.regioncx.constraint_sccs;
        self.words.extend(f.regioncx.regions().flat_map(|region| {
            let Claim { flags, ends, spans, .. } = self.claims[sccs.scc(region)];
            [flags, ends, spans.0, spans.1]
        }));
        self.finish(Table::Regions, start, 4);
    }

    /// Whether a region with this claim matters at `point`.
    fn matters(&self, claim: Claim, point: PointIndex) -> bool {
        let point = point.as_u32();
        claim.flags & EVERYWHERE != 0 || self.covers(claim.spans, [point, point])
    }

    /// Whether one of these intervals contains the interval from `first` to `last`.
    fn covers(&self, spans: Rows, [first, last]: [u32; 2]) -> bool {
        let spans = self.rows(spans);
        let next = spans.partition_point(|it| it[0] <= first);
        next != 0 && last <= spans[next - 1][1]
    }

    fn add_loans(&mut self, f: &Function<'_, '_>) -> Option<()> {
        let start = self.words.len();
        let sccs = &f.regioncx.constraint_sccs;
        let location_map = f.regioncx.liveness_constraints.location_map();
        for borrow in f.borrow_set.iter() {
            let location = location_map.point_from_location(borrow.reserve_location);
            self.words.extend([borrow.region.as_u32(), location.as_u32(), 0, 0, 0, 0, 0, 0]);
        }
        self.finish(Table::Loans, start, 8);

        // A conflict with a loan is of interest only where the region of the loan matters.
        let mut claims = std::mem::take(&mut self.loan_claims);
        claims.raw.clear();
        claims.raw.extend(f.borrow_set.iter().map(|it| self.claims[sccs.scc(it.region)]));
        let mut spans = std::mem::take(&mut self.loan_spans);
        spans.clear();
        if claims.iter().any(|it| it.flags & EVERYWHERE != 0) {
            spans.push([0, location_map.num_points() as u32 - 1]);
        } else {
            for claim in &claims {
                spans.extend_from_slice(self.rows(claim.spans));
            }
            spans.sort_unstable();
        }
        let mut next = 0;
        let locations = spans.iter().flat_map(|&[first, last]| {
            let points = first.max(next)..last + 1;
            next = next.max(last + 1);
            points.map(|it| location_map.to_location(PointIndex::from_u32(it)))
        });
        let mut conflicts = std::mem::take(&mut self.conflicts);
        conflicts.clear();
        for_each_loan_invalidation(
            f.tcx,
            f.body,
            f.borrow_set,
            locations,
            |loan, location| self.matters(claims[loan], location_map.point_from_location(location)),
            |loan, location| {
                conflicts.push((loan, location_map.point_from_location(location).as_u32()));
            },
        );
        conflicts.sort_unstable();
        for conflicts in conflicts.chunk_by(|a, b| a.0 == b.0) {
            let loan = conflicts[0].0;
            let conflicts = self.add_locations(conflicts.iter().map(|it| it.1));
            // Most of these loans do not get to any conflict. If this one does, maybe it is killed before.
            let mut kills = Rows::default();
            let mut scope = self.scope(f, loan, kills);
            if self.is_conflict_in(conflicts, &scope) {
                let start = self.locations.len() as u32;
                let locations = &mut self.locations;
                for_each_loan_kill(
                    f.tcx,
                    f.body,
                    f.borrow_set,
                    |it| it == loan,
                    |_, location| {
                        locations.push(location_map.point_from_location(location).as_u32());
                    },
                );
                kills = Rows(start, self.locations.len() as u32);
                scope = self.scope(f, loan, kills);
                if self.is_conflict_in(conflicts, &scope) {
                    return None;
                }
            }
            let scope = self.add_spans(Some(&scope));
            let row = start + 8 * loan.index();
            self.words[row + 2..row + 8]
                .copy_from_slice(&[scope.0, scope.1, conflicts.0, conflicts.1, kills.0, kills.1]);
        }
        self.conflicts = conflicts;
        self.loan_claims = claims;
        self.loan_spans = spans;
        Some(())
    }

    fn listed(&self, rows: Rows) -> &[u32] {
        &self.locations[rows.0 as usize..rows.1 as usize]
    }

    fn add_locations(&mut self, locations: impl Iterator<Item = u32>) -> Rows {
        let start = self.locations.len() as u32;
        self.locations.extend(locations);
        Rows(start, self.locations.len() as u32)
    }

    fn is_conflict_in(&self, conflicts: Rows, scope: &IntervalSet<PointIndex>) -> bool {
        self.listed(conflicts).iter().any(|&it| scope.contains(PointIndex::from_u32(it)))
    }

    /// Where a loan gets to, if it is killed at the locations `kills` (in ascending order).
    fn scope(&self, f: &Function<'_, '_>, loan: BorrowIndex, kills: Rows) -> IntervalSet<PointIndex> {
        let location_map = f.regioncx.liveness_constraints.location_map();
        let borrow = &f.borrow_set[loan];
        let claim = self.claims[f.regioncx.constraint_sccs.scc(borrow.region)];
        let everywhere = [[0, location_map.num_points() as u32 - 1]];
        let spans =
            if claim.flags & EVERYWHERE != 0 { &everywhere } else { self.rows(claim.spans) };
        let kills = self.listed(kills);
        let mut scope = IntervalSet::new(location_map.num_points());
        // The loan passes the statements from `first` to `last`, and enters the block from the start or
        // comes from the statement before.
        let mut stack = Vec::new();
        let leave = |last: PointIndex, stack: &mut Vec<PointIndex>| {
            if kills.binary_search(&last.as_u32()).is_ok() {
                return;
            }
            let block = location_map.to_location(last).block;
            if last == location_map.terminator(block) {
                let successors = f.body.basic_blocks[block].terminator().successors();
                stack.extend(successors.map(|it| location_map.entry_point(it)));
            } else {
                stack.push(last + 1);
            }
        };
        leave(location_map.point_from_location(borrow.reserve_location), &mut stack);
        while let Some(first) = stack.pop() {
            let next = spans.partition_point(|it| it[0] <= first.as_u32());
            if next == 0 || spans[next - 1][1] < first.as_u32() || scope.contains(first) {
                continue;
            }
            let block = location_map.to_location(first).block;
            let mut last = spans[next - 1][1].min(location_map.terminator(block).as_u32());
            if let Some(&kill) = kills.get(kills.partition_point(|&it| it < first.as_u32())) {
                last = last.min(kill);
            }
            let last = PointIndex::from_u32(last);
            scope.insert_range(first..=last);
            leave(last, &mut stack);
        }
        scope
    }

    /// Each region of a variable needs a holder. A loan does not get into most of them, or they matter
    /// everywhere: then a holder is enough that says nothing.
    fn add_holders(&mut self, f: &Function<'_, '_>) -> Option<()> {
        let start = self.words.len();
        let sccs = &f.regioncx.constraint_sccs;
        let needs_more = |outline: &Outline, region: RegionVid| {
            outline.claims[sccs.scc(region)].flags & (LOAN | EVERYWHERE) == LOAN
        };
        let holder = |regions: [RegionVid; 2], [live, uses, defs]: [Rows; 3]| {
            let [first, end] = regions;
            [first.as_u32(), end.as_u32(), live.0, live.1, uses.0, uses.1, defs.0, defs.1]
        };
        let nothing = [Rows::default(); 3];

        // These are the regions from `first` on until the next one that needs more.
        let mut first = RegionVid::ZERO;
        // The regions below `covered` that need more have it already.
        let mut covered = first;
        let mut local = Local::ZERO;
        let last_local = f.local_regions.last_index()?;
        let mut live_regions = None;
        for region in f.regioncx.regions() {
            if !needs_more(self, region) {
                continue;
            }
            if first < region {
                self.words.extend(holder([first, region], nothing));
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
            self.words.extend(holder([region, covered], life));
            if ty.has_aliases() {
                self.need_spans(sccs.scc(region), life[0]);
            }
        }
        let end = f.regioncx.definitions.next_index();
        if first < end {
            self.words.extend(holder([first, end], nothing));
        }

        for &(local, region) in f.drops {
            let region = region.into();
            if needs_more(self, region) {
                if !f.local_use_map.covers(local) {
                    return None;
                }
                let drops = self.add_locations(f.local_use_map.drops(local).map(|it| it.as_u32()));
                let defs = self.add_definitions(f, local);
                let live = self.live(f, drops, defs);
                let live = self.add_spans(Some(&live));
                self.words.extend(holder([region, region + 1], [live, drops, defs]));
                self.need_spans(sccs.scc(region), live);
            }
        }
        self.finish(Table::Holders, start, 8);

        // In the facts one more variable has these, and it is used everywhere. That adds nothing to a region
        // that matters everywhere already or has no loan. If there is another one, the exact check decides.
        let mut without_variable = f.regioncx.liveness_constraints.without_variable().iter();
        if without_variable.any(|&region| needs_more(self, region)) { None } else { Some(()) }
    }

    /// The regions of this SCC have to matter in all of these `spans`.
    fn need_spans(&mut self, scc: ConstraintSccIndex, spans: Rows) {
        for i in spans.0..spans.1 {
            let span = self.spans[i as usize];
            if !self.covers(self.claims[scc].spans, span) {
                self.more_spans.push((scc, span));
            }
        }
    }

    /// Where `local` is live because it is used later, where it is used, and where it is defined. `region` is
    /// one of its regions.
    fn add_life(&mut self, f: &Function<'_, '_>, local: Local, region: RegionVid) -> Option<[Rows; 3]> {
        if !f.local_use_map.covers(local) {
            return None;
        }
        let uses = self.add_locations(f.local_use_map.uses(local).map(|it| it.as_u32()));
        let defs = self.add_definitions(f, local);
        // rustc has found out where this region is live because of the variable. That includes its drops. And there is
        // nothing if the region is a part of `impl Trait` that matters only by the rule in `live.rs`.
        let points = f.regioncx.liveness_constraints.point_liveness(region);
        let is_known = points.is_some_and(|it| !it.is_empty());
        let live = if is_known && f.drops.iter().all(|it| it.0 != local) {
            self.add_spans(points)
        } else {
            let live = self.live(f, uses, defs);
            self.add_spans(Some(&live))
        };
        Some([live, uses, defs])
    }

    fn add_definitions(&mut self, f: &Function<'_, '_>, local: Local) -> Rows {
        let defs = self.add_locations(f.local_use_map.defs(local).map(|it| it.as_u32()));
        // The use map has the last one first.
        self.locations[defs.0 as usize..].reverse();
        debug_assert!(self.listed(defs).is_sorted());
        defs
    }

    /// Where a variable with these definitions (in ascending order) is live before `uses`.
    fn live(&self, f: &Function<'_, '_>, uses: Rows, defs: Rows) -> IntervalSet<PointIndex> {
        let location_map = f.regioncx.liveness_constraints.location_map();
        let predecessors = f.body.basic_blocks.predecessors();
        let defs = self.listed(defs);
        let mut live = IntervalSet::new(location_map.num_points());
        let mut stack: Vec<_> =
            self.listed(uses).iter().map(|&it| PointIndex::from_u32(it)).collect();
        while let Some(last) = stack.pop() {
            if live.contains(last) {
                continue;
            }
            let start = location_map.to_block_start(last);
            let before = defs.partition_point(|&it| it < last.as_u32());
            if let Some(&def) = defs[..before].last()
                && def >= start.as_u32()
            {
                live.insert_range(PointIndex::from_u32(def + 1)..=last);
                continue;
            }
            live.insert_range(start..=last);
            let block = location_map.to_location(start).block;
            let ends = predecessors[block].iter().map(|&it| location_map.terminator(it));
            stack.extend(ends.filter(|it| defs.binary_search(&it.as_u32()).is_err()));
        }
        live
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
