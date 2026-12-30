//! Excerpts: a few statements of a function that are probably enough to confirm what the quick check suspects.
//!
//! The quick check has already proved that nothing else is wrong. So if the exact checker finds everything that is
//! suspected in an excerpt, then nobody has to look at the rest of the function. Almost anything may be missing in an
//! excerpt, that can only hide errors; but at its points, it has to say what defines, moves, or kills something. See
//! `VP/Excerpt.lean`.

use std::collections::VecDeque;
use std::collections::hash_map::Entry;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_index::bit_set::DenseBitSet;
use rustc_index::{Idx, IndexVec};
use rustc_middle::mir::{BasicBlock, Body, Location};
use rustc_middle::ty::RegionVid;
use rustc_mir_dataflow::move_paths::{MoveData, MovePathIndex};
use rustc_mir_dataflow::points::{DenseLocationMap, PointIndex};

use super::part::{Part, Ranges};
use super::{Everywhere, LocationIndex, PoloniusFacts, Subset};
use crate::BorrowSet;
use crate::constraints::graph::NormalConstraintGraph;
use crate::region_infer::RegionInferenceContextInner;
use crate::region_infer::quick::{Conditions, Loans, Suspect};

/// How many edges or blocks to look at for one suspect before this gives up. The second attempt may take longer.
const TIME: usize = 500_000;

/// Not more facts than that for constraints that hold everywhere.
const MANY: usize = 100_000;

/// The way that a search took to `block`: from each block, where it came from, back to where nothing is known.
fn way_to(before: &FxHashMap<BasicBlock, BasicBlock>, mut block: BasicBlock) -> impl Iterator<Item = BasicBlock> {
    std::iter::from_fn(move || {
        block = *before.get(&block)?;
        Some(block)
    })
}

impl Ranges<'_, '_> {
    /// Adds a way from one place to another, if there is a short one.
    pub(super) fn add_way(&mut self, from: Location, to: Location) -> Option<()> {
        if from.block == to.block && from.statement_index <= to.statement_index {
            self.add(from.block, from.statement_index, to.statement_index + 1);
            return Some(());
        }
        let successors = |block: BasicBlock| self.body.basic_blocks[block].terminator().successors();
        let mut before = FxHashMap::default();
        let mut todo = vec![from.block];
        let mut next = 0;
        while !before.contains_key(&to.block) {
            let block = *todo.get(next).filter(|_| next < 1000)?;
            next += 1;
            for successor in successors(block) {
                before.entry(successor).or_insert_with(|| {
                    todo.push(successor);
                    block
                });
            }
        }
        self.add(from.block, from.statement_index, self.len(from.block));
        self.add(to.block, 0, to.statement_index + 1);
        let mut block = before[&to.block];
        while block != from.block {
            self.add(block, 0, self.len(block));
            block = before[&block];
        }
        Some(())
    }
}

/// A suspect, and those of its accesses that nobody has confirmed yet.
pub(crate) type Open<'a> = (&'a Suspect, Vec<u32>);

impl Part {
    /// An excerpt that is probably enough to confirm the relations that the quick check suspects to be undeclared:
    /// for each one, some constraints from which it follows, and the statements where they come from. There is nothing
    /// about destructors in it. This gives up if it takes too long.
    pub(crate) fn of_relations(
        body: &Body<'_>,
        regioncx: &RegionInferenceContextInner<'_>,
        num_loans: usize,
        subsets: &[Subset],
        suspects: &Conditions,
    ) -> Option<Self> {
        let constraints = regioncx.constraints.outlives();
        let constraint = |i: usize| {
            constraints.raw.get(i).map_or_else(
                || subsets[i - constraints.len()],
                |it| (it.sup, it.sub, it.locations),
            )
        };
        let all = 0..constraints.len() + subsets.len();
        // The constraints with the same region `sub` are `sorted[starts[sub]..starts[sub + 1]]`.
        let num_regions = regioncx.definitions.len();
        let mut starts = vec![0u32; num_regions + 2];
        all.clone().for_each(|i| starts[constraint(i).1.index() + 2] += 1);
        for i in 2..starts.len() {
            starts[i] += starts[i - 1];
        }
        let mut sorted = vec![0u32; all.end];
        for i in all {
            let next = &mut starts[constraint(i).1.index() + 1];
            sorted[*next as usize] = i as u32;
            *next += 1;
        }

        let mut order = IndexVec::from_elem(0, &body.basic_blocks);
        body.basic_blocks.reverse_postorder().iter().enumerate().for_each(|(i, &block)| order[block] = i);

        let mut suspects = suspects.clone();
        suspects.sort_unstable_by_key(|it| (it.1, it.0));
        let mut regions = DenseBitSet::new_empty(num_regions);
        let mut ranges = Ranges::new(body);
        ranges.add_location(Location::START); // for what holds everywhere
        let mut time = 100_000usize;
        for suspects in suspects.chunk_by(|a, b| a.1 == b.1) {
            let to = suspects[0].1;
            // Which constraint leads to `to`, from each region that has to outlive it.
            let mut next = FxHashMap::default();
            let mut todo = VecDeque::from([to]);
            let mut missing = suspects.iter().filter(|it| it.0 != to).count();
            while missing > 0 {
                let region = todo.pop_front()?.index();
                for &i in &sorted[starts[region] as usize..starts[region + 1] as usize] {
                    time = time.checked_sub(1)?;
                    let from = constraint(i as usize).0;
                    if from != to && !next.contains_key(&from) {
                        next.insert(from, i);
                        todo.push_back(from);
                        missing -= usize::from(suspects.binary_search_by_key(&from, |it| it.0).is_ok());
                    }
                }
            }
            for &(from, _) in suspects {
                let mut region = from;
                let mut locations = Vec::new();
                regions.insert(region);
                while region != to {
                    let constraint = constraint(next[&region] as usize);
                    locations.extend(constraint.2.from_location());
                    region = constraint.1;
                    regions.insert(region);
                }
                // A constraint still matters later on. So these may come in any order, but there has to be a way
                // through all of them.
                locations.sort_unstable_by_key(|it| (order[it.block], it.statement_index));
                locations.iter().for_each(|&it| ranges.add_location(it));
                locations.windows(2).try_for_each(|it| ranges.add_way(it[0], it[1]))?;
            }
        }
        let ranges = Some(ranges.finish());
        let loans = Loans::new_empty(num_loans);
        Some(Self { loans, regions: Some(regions), ranges, accesses: None, is_excerpt: true })
    }

    /// Makes the facts about an excerpt shorter; see below.
    pub(crate) fn shorten(
        &self,
        facts: &mut PoloniusFacts,
        everywhere: &mut Option<Everywhere>,
        body: &Body<'_>,
        move_data: &MoveData<'_>,
        points: &mut Vec<LocationIndex>,
    ) {
        if self.is_excerpt && let Some(everywhere) = everywhere {
            shorten(facts, everywhere, body, move_data, points);
        }
    }

    /// An excerpt that is probably enough to confirm that some accesses are illegal: for each one, a way from the loan
    /// to the access, and from there to where the regions that may hold the loan are used. With `few_regions`, it has
    /// as little as possible.
    pub(crate) fn of_accesses<'tcx>(
        body: &Body<'tcx>,
        regioncx: &RegionInferenceContextInner<'tcx>,
        borrow_set: &BorrowSet<'_>,
        graph: &NormalConstraintGraph,
        suspects: &[Open<'_>],
        subsets: &[Subset],
        few_regions: bool,
    ) -> Self {
        let mut loans = Loans::new_empty(borrow_set.len());
        let mut choice = Choice {
            body,
            regioncx,
            graph,
            few_regions,
            ranges: Ranges::new(body),
            on_the_way: DenseBitSet::new_empty(regioncx.definitions.len()),
            are_done: FxHashSet::default(),
        };
        for (suspect, open) in suspects {
            loans.insert(suspect.loan);
            let borrow = &borrow_set[suspect.loan];
            // If this takes too long, then something is missing, and the exact checker does not confirm everything.
            _ = choice.add(suspect, borrow.reserve_location, borrow.region, open);
            if !few_regions {
                for access in open.chunks(1) {
                    _ = choice.add(suspect, borrow.reserve_location, borrow.region, access);
                }
            }
        }
        let Choice { ranges, on_the_way, .. } = choice;
        let regions =
            if few_regions { on_the_way } else { Self::regions(regioncx, borrow_set, &loans, false, subsets) };
        Self { loans, regions: Some(regions), ranges: Some(ranges.finish()), accesses: None, is_excerpt: true }
    }
}

/// What to take into an excerpt about some accesses.
struct Choice<'a, 'tcx> {
    body: &'a Body<'tcx>,
    regioncx: &'a RegionInferenceContextInner<'tcx>,
    graph: &'a NormalConstraintGraph,
    few_regions: bool,
    ranges: Ranges<'a, 'tcx>,
    /// The regions on the way to where the loans matter. Nearly always, these are enough.
    on_the_way: DenseBitSet<RegionVid>,
    /// From the end of these blocks, there is already a way to where this region is used.
    are_done: FxHashSet<(RegionVid, BasicBlock)>,
}

impl Choice<'_, '_> {
    /// Adds what is needed for some accesses to what a loan borrows, which starts in this region. This gives up if it
    /// takes too long.
    fn add(&mut self, suspect: &Suspect, start: Location, region: RegionVid, accesses: &[u32]) -> Option<()> {
        let mut time = if self.few_regions { TIME } else { 4 * TIME };
        let liveness = self.regioncx.liveness_constraints();
        let location_map = liveness.location_map();
        let intervals = &suspect.scope;
        let mut scope = Scope { body: self.body, location_map, intervals, ways: FxHashMap::default() };
        self.ranges.add_location(start);
        // With only one access, it is worth while to find out from where control gets there.
        let mut leads_there = None;
        if let &[access] = accesses && !self.few_regions {
            let block = location_map.to_location(PointIndex::from_u32(access)).block;
            leads_there = Some(scope.search_back(block, &mut time)?);
        }
        let most = if leads_there.is_some() { 1000 } else { 100 };
        // Which regions the loan may get into, from where, and at which location.
        let mut regions = vec![(region, 0, None)];
        // The same for universal regions. These are live everywhere, so it stays there.
        let mut universals = Vec::new();
        let mut next = 0;
        let mut are_found = FxHashSet::from_iter([region]);
        while let Some(&(region, ..)) = regions.get(next).filter(|_| next < most) {
            for constraint in self.graph.outgoing_edges_from_graph(region, &self.regioncx.constraints) {
                let found = (constraint.sub, next, constraint.locations.from_location());
                if let (Some(location), Some(blocks)) = (found.2, &leads_there) && !blocks.contains(&location.block) {
                    continue;
                }
                if self.regioncx.universal_regions().is_universal_region(found.0) {
                    universals.push(found);
                } else if are_found.insert(found.0) {
                    regions.push(found);
                }
            }
            next += 1;
        }
        let back_from = |i: usize| {
            let mut next = Some(i);
            let regions = &regions;
            std::iter::from_fn(move || {
                let found = regions[next?];
                next = next.filter(|&i| i != 0).map(|_| found.1);
                Some(found)
            })
        };
        // The loan only gets into a region if control goes through the locations of the constraints first.
        let locations = |last: Option<Location>, from: usize| {
            let mut locations: Vec<_> = last.into_iter().chain(back_from(from).filter_map(|it| it.2)).collect();
            locations.reverse();
            locations
        };

        let mut routes = FxHashMap::default();
        // If there is a way through a universal region to the access, then that is all it takes.
        let mut open = Vec::new();
        for &access in accesses {
            let access = PointIndex::from_u32(access);
            let mut is_done = false;
            for (i, &(region, from, last)) in universals.iter().enumerate().take(8) {
                let route = match routes.entry(i) {
                    Entry::Occupied(it) => it.into_mut(),
                    Entry::Vacant(it) => {
                        it.insert(Route::new(&mut scope, start, &locations(last, from), true, &mut time)?)
                    }
                };
                if route.add_to(&mut scope, &mut self.ranges, location_map.to_location(access), &mut time)? {
                    self.on_the_way.insert(region);
                    back_from(from).for_each(|it| _ = self.on_the_way.insert(it.0));
                    is_done = true;
                    break;
                }
            }
            if !is_done || !self.few_regions {
                open.push(access);
            }
        }

        // Otherwise it has to be in a region that is live at the access.
        for &access in &open {
            let is_live = |i: &usize| liveness.is_live_at_point(regions[*i].0, access);
            let live = (0..regions.len()).filter(is_live).take(8);
            let mut targets: Vec<_> = live.map(|i| (universals.len() + i, i, None)).collect();
            if let Some(&(region, from, last)) = universals.first() {
                self.on_the_way.insert(region);
                targets.push((usize::MAX, from, last));
            } else if targets.is_empty() {
                targets.push((universals.len(), 0, None));
            }
            let access = location_map.to_location(access);
            for (i, from, last) in targets {
                back_from(from).for_each(|it| _ = self.on_the_way.insert(it.0));
                let route = match routes.entry(i) {
                    Entry::Occupied(it) => it.into_mut(),
                    Entry::Vacant(it) => {
                        it.insert(Route::new(&mut scope, start, &locations(last, from), false, &mut time)?)
                    }
                };
                if !route.add_to(&mut scope, &mut self.ranges, access, &mut time)? {
                    let direct = Route::new(&mut scope, start, &[], false, &mut time)?;
                    direct.add_to(&mut scope, &mut self.ranges, access, &mut time)?;
                }
            }
        }
        let successors = |block: BasicBlock| self.body.basic_blocks[block].terminator().successors();
        for access in open {
            let is_live = |i: &usize| liveness.is_live_at_point(regions[*i].0, access);
            for i in (0..regions.len()).filter(is_live).take(8) {
                let region = regions[i].0;
                let Some(live) = liveness.point_liveness(region) else { continue };
                // From here on, the region is live up to there. If that is the end of the block, it may go on.
                let end = |point: PointIndex| {
                    let last = location_map.terminator(location_map.to_location(point).block);
                    live.first_unset_in(point..=last).map_or(last, |it| PointIndex::from_u32(it.as_u32() - 1))
                };
                let goes_on = |block: BasicBlock| live.contains(location_map.entry_point(block));
                let mut before = FxHashMap::default();
                let mut todo = VecDeque::from([(location_map.to_location(access).block, access)]);
                let mut found = None;
                while let Some((block, point)) = todo.pop_front() {
                    time = time.checked_sub(1)?;
                    let end = location_map.to_location(end(point)).statement_index + 1;
                    let is_last = end < self.ranges.len(block) || !successors(block).any(goes_on);
                    if is_last || self.are_done.contains(&(region, block)) {
                        found = Some((block, end));
                        break;
                    }
                    for next in successors(block).filter(|&it| goes_on(it)) {
                        if !before.contains_key(&next) {
                            before.insert(next, block);
                            todo.push_back((next, location_map.entry_point(next)));
                        }
                    }
                }
                let Some((last, end)) = found else { continue };
                let access = location_map.to_location(access);
                let from = |block| if block == access.block { access.statement_index } else { 0 };
                self.ranges.add(last, from(last), end);
                if last != access.block {
                    for block in way_to(&before, last) {
                        self.ranges.add(block, from(block), self.ranges.len(block));
                        self.are_done.insert((region, block));
                        if block == access.block {
                            break;
                        }
                    }
                }
            }
        }
        Some(())
    }
}

/// Where a loan may be, and how it gets there.
struct Scope<'a, 'tcx> {
    body: &'a Body<'tcx>,
    location_map: &'a DenseLocationMap,
    /// Intervals of points, in order.
    intervals: &'a [[u32; 2]],
    /// The ways from these locations.
    ways: FxHashMap<Location, Ways>,
}

/// The ways from one location to others.
#[derive(Default)]
struct Ways {
    /// What `Scope::search` finds, as soon as somebody needs it.
    before: Option<FxHashMap<BasicBlock, BasicBlock>>,
    /// The ways to these blocks are in the excerpt.
    are_done: FxHashSet<BasicBlock>,
}

impl Scope<'_, '_> {
    fn contains(&self, point: PointIndex) -> bool {
        let point = point.as_u32();
        let next = self.intervals.partition_point(|it| it[0] <= point);
        next > 0 && point <= self.intervals[next - 1][1]
    }

    /// The blocks that control can get to from the end of this one without leaving the scope, and for each one, the
    /// block before it on the way there.
    fn search(&self, start: BasicBlock, time: &mut usize) -> Option<FxHashMap<BasicBlock, BasicBlock>> {
        let mut before = FxHashMap::default();
        let mut todo = VecDeque::from([start]);
        while let Some(block) = todo.pop_front() {
            // The loan may be killed before the end of the block.
            if !self.contains(self.location_map.terminator(block)) {
                continue;
            }
            for next in self.body.basic_blocks[block].terminator().successors() {
                *time = time.checked_sub(1)?;
                if !before.contains_key(&next) && self.contains(self.location_map.entry_point(next)) {
                    before.insert(next, block);
                    todo.push_back(next);
                }
            }
        }
        Some(before)
    }

    fn has_way(&mut self, start: Location, end: Location, time: &mut usize) -> Option<bool> {
        if end.block == start.block && end.statement_index > start.statement_index {
            return Some(true);
        }
        if self.ways.get(&start).is_none_or(|it| it.before.is_none()) {
            let before = self.search(start.block, time)?;
            self.ways.entry(start).or_default().before = Some(before);
        }
        Some(self.ways.get(&start)?.before.as_ref()?.contains_key(&end.block))
    }

    /// Adds the way from one location to another, if there is one.
    fn add_way(&mut self, ranges: &mut Ranges<'_, '_>, start: Location, end: Location) -> Option<()> {
        if end.block == start.block && end.statement_index > start.statement_index {
            ranges.add(end.block, start.statement_index, end.statement_index + 1);
            return Some(());
        }
        let Ways { before, are_done } = self.ways.get_mut(&start)?;
        let before = before.as_ref()?;
        let mut block = end.block;
        let mut last = *before.get(&block)?;
        ranges.add(block, 0, end.statement_index + 1);
        while are_done.insert(block) {
            if last == start.block {
                ranges.add(last, start.statement_index, ranges.len(last));
                break;
            }
            ranges.add(last, 0, ranges.len(last));
            block = last;
            last = *before.get(&block)?;
        }
        Some(())
    }

    /// The blocks from where control can get to this one without leaving the scope.
    fn search_back(&self, end: BasicBlock, time: &mut usize) -> Option<FxHashSet<BasicBlock>> {
        let mut found = FxHashSet::from_iter([end]);
        let mut todo = vec![end];
        while let Some(block) = todo.pop() {
            for &last in &self.body.basic_blocks.predecessors()[block] {
                *time = time.checked_sub(1)?;
                if self.contains(self.location_map.terminator(last)) && found.insert(last) {
                    todo.push(last);
                }
            }
        }
        Some(found)
    }
}

/// A way through these locations, one after the other, and from the last one to wherever a loan can get from there. It
/// is empty if there is none.
struct Route(Vec<Location>);

impl Route {
    /// Unless the way has to go through `all` of these locations, it leaves out those that it cannot get to.
    fn new(
        scope: &mut Scope<'_, '_>,
        start: Location,
        through: &[Location],
        all: bool,
        time: &mut usize,
    ) -> Option<Self> {
        let mut last = start;
        let mut route = vec![start];
        for &location in through {
            if location == last {
                continue;
            }
            if scope.has_way(last, location, time)? {
                route.push(location);
                last = location;
            } else if all {
                return Some(Self(Vec::new()));
            }
        }
        Some(Self(route))
    }

    /// Adds the whole way to this location, if there is one.
    fn add_to(
        &self,
        scope: &mut Scope<'_, '_>,
        ranges: &mut Ranges<'_, '_>,
        mut end: Location,
        time: &mut usize,
    ) -> Option<bool> {
        let Some(&last) = self.0.last() else { return Some(false) };
        let has_way = scope.has_way(last, end, time)?;
        if has_way {
            for &start in self.0.iter().rev() {
                scope.add_way(ranges, start, end);
                end = start;
            }
        }
        Some(has_way)
    }
}

/// Leaves out the points of an excerpt where nothing happens: then control gets from the point before them to the one
/// after them. `points` says which points of the function are left.
fn shorten(
    facts: &mut PoloniusFacts,
    everywhere: &mut Everywhere,
    body: &Body<'_>,
    move_data: &MoveData<'_>,
    points: &mut Vec<LocationIndex>,
) {
    // Nobody asks about other variables than these.
    let mut used = DenseBitSet::new_empty(body.local_decls.len() + 1);
    let mut dropped = DenseBitSet::new_empty(body.local_decls.len() + 1);
    facts.use_of_var_derefs_origin.iter().for_each(|it| _ = used.insert(it.0));
    facts.drop_of_var_derefs_origin.iter().for_each(|it| _ = dropped.insert(it.0));
    facts.var_used_at.retain(|it| used.contains(it.0));
    facts.var_dropped_at.retain(|it| dropped.contains(it.0));
    facts.var_defined_at.retain(|it| used.contains(it.0) || dropped.contains(it.0));
    let is_wanted = |path: MovePathIndex| dropped.contains(move_data.base_local(path));
    facts.child_path.retain(|it| is_wanted(it.0));
    facts.path_is_var.retain(|it| is_wanted(it.0));
    facts.path_assigned_at_base.retain(|it| is_wanted(it.0));
    facts.path_moved_at_base.retain(|it| is_wanted(it.0));
    facts.path_accessed_at_base.clear();

    let mut events = DenseBitSet::new_empty(points.len());
    facts.loan_issued_at.iter().for_each(|it| _ = events.insert(it.2));
    facts.loan_killed_at.iter().for_each(|it| _ = events.insert(it.1));
    facts.loan_invalidated_at.iter().for_each(|it| _ = events.insert(it.0));
    facts.subset_base.iter().for_each(|it| _ = events.insert(it.2));
    // The variable for regions without one is used everywhere.
    let uses = facts.var_used_at.iter().filter(|it| it.0 < body.local_decls.next_index());
    uses.for_each(|it| _ = events.insert(it.1));
    facts.var_dropped_at.iter().for_each(|it| _ = events.insert(it.1));
    facts.var_defined_at.iter().for_each(|it| _ = events.insert(it.1));
    facts.path_assigned_at_base.iter().for_each(|it| _ = events.insert(it.1));
    facts.path_moved_at_base.iter().for_each(|it| _ = events.insert(it.1));

    // What holds everywhere only has to be there where something happens.
    if everywhere.len().saturating_mul(events.count()) > MANY {
        return;
    }
    for (sup, sub) in everywhere.drain(..) {
        facts.subset_base.extend(events.iter().map(|point| (sup, sub, point)));
    }

    let mut num_edges = IndexVec::from_elem_n([0u32; 2], points.len());
    let mut next = IndexVec::from_fn_n(|it: LocationIndex| it, points.len());
    for &(from, to) in &facts.cfg_edge {
        num_edges[from][1] += 1;
        num_edges[to][0] += 1;
        next[from] = to;
    }
    let is_calm = |point| !events.contains(point) && num_edges[point][0] == 1;
    let is_kept = |point| !is_calm(point) || num_edges[point][1] != 1 || !is_calm(next[point]);
    let mut kept = Vec::new();
    let new = IndexVec::from_fn_n(
        |point: LocationIndex| {
            let new = LocationIndex::new(kept.len());
            if is_kept(point) {
                kept.push(points[point.index()]);
            }
            new
        },
        points.len(),
    );
    facts.cfg_edge.retain_mut(|(from, to)| {
        let is_kept_from = is_kept(*from);
        if is_kept_from {
            while !is_kept(*to) {
                *to = next[*to];
            }
            (*from, *to) = (new[*from], new[*to]);
        }
        is_kept_from
    });
    facts.var_used_at.retain(|it| is_kept(it.1));
    facts.loan_issued_at.iter_mut().for_each(|it| it.2 = new[it.2]);
    facts.loan_killed_at.iter_mut().for_each(|it| it.1 = new[it.1]);
    facts.loan_invalidated_at.iter_mut().for_each(|it| it.0 = new[it.0]);
    facts.subset_base.iter_mut().for_each(|it| it.2 = new[it.2]);
    facts.var_used_at.iter_mut().for_each(|it| it.1 = new[it.1]);
    facts.var_dropped_at.iter_mut().for_each(|it| it.1 = new[it.1]);
    facts.var_defined_at.iter_mut().for_each(|it| it.1 = new[it.1]);
    facts.path_assigned_at_base.iter_mut().for_each(|it| it.1 = new[it.1]);
    facts.path_moved_at_base.iter_mut().for_each(|it| it.1 = new[it.1]);
    *points = kept;
}
