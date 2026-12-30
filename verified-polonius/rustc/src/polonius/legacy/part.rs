//! The part of a function that some loans can get to. The exact checker needs no other facts to find the errors about
//! these loans, and in a large function, this is often next to nothing.
//!
//! A loan starts in the region of its borrow, only gets from one region to another if the first one outlives the
//! second one, and only gets from one place to another if a region that has it is live there. `errors_correct` in
//! `VP/Split.lean` proves that nothing else matters, as long as the facts have what `Facts.Part` in `VP/Part.lean`
//! asks for. More than that does no harm.

use std::ops::Range;

use rustc_data_structures::fx::FxHashSet;
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::mir::{BasicBlock, Body, Local, Location};
use rustc_middle::ty::{RegionVid, TyCtxt, TypeVisitableExt};
use rustc_mir_dataflow::move_paths::{InitLocation, MoveData};

use super::{LocationIndex, PoloniusLocationTable, PoloniusRegionVid, Subset};
use crate::BorrowIndex;
use crate::borrow_set::BorrowSet;
use crate::live::LiveRegions;
use crate::region_infer::RegionInferenceContextInner;
use crate::region_infer::quick::{Loans, repeat};

pub(crate) struct Part {
    pub(super) loans: Loans,
    /// The regions that the loans can get to; `None` stands for all.
    pub(super) regions: Option<DenseBitSet<RegionVid>>,
    /// Some statements of some blocks, in order; `None` stands for all.
    pub(super) ranges: Option<Vec<(BasicBlock, Range<usize>)>>,
    /// The accesses that the question is about; `None` stands for all.
    pub(super) accesses: Option<Accesses>,
    /// Whether this is only an excerpt; see `excerpt.rs`.
    pub(super) is_excerpt: bool,
}

/// Accesses to what these loans borrow.
pub(crate) type Accesses = FxHashSet<(BorrowIndex, Location)>;

/// Some statements of each block, one after the other.
pub(super) struct Ranges<'a, 'tcx> {
    pub(super) body: &'a Body<'tcx>,
    of_block: IndexVec<BasicBlock, Range<usize>>,
}

impl<'a, 'tcx> Ranges<'a, 'tcx> {
    pub(super) fn new(body: &'a Body<'tcx>) -> Self {
        Self { body, of_block: IndexVec::from_elem(usize::MAX..0, &body.basic_blocks) }
    }

    /// The terminator counts as well.
    pub(super) fn len(&self, block: BasicBlock) -> usize {
        self.body.basic_blocks[block].statements.len() + 1
    }

    pub(super) fn add(&mut self, block: BasicBlock, start: usize, end: usize) {
        let range = &mut self.of_block[block];
        *range = range.start.min(start)..range.end.max(end);
    }

    pub(super) fn add_location(&mut self, Location { block, statement_index }: Location) {
        self.add(block, statement_index, statement_index + 1);
    }

    pub(super) fn finish(self) -> Vec<(BasicBlock, Range<usize>)> {
        self.of_block.into_iter_enumerated().filter(|(_, it)| !it.is_empty()).collect()
    }
}

impl Part {
    pub(crate) fn everything(num_loans: usize) -> Self {
        Self {
            loans: Loans::new_filled(num_loans),
            regions: None,
            ranges: None,
            accesses: None,
            is_excerpt: false,
        }
    }

    /// The part for these `loans`, and these `accesses` to what they borrow. If somebody also wants to know which
    /// relations there are between universal regions, then the part has all of these. `drops` are the regions that the
    /// destructors of variables may use.
    pub(crate) fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        regioncx: &RegionInferenceContextInner<'tcx>,
        borrow_set: &BorrowSet<'tcx>,
        move_data: &MoveData<'tcx>,
        loans: Loans,
        accesses: Option<Accesses>,
        with_universals: bool,
        subsets: &[Subset],
        drops: &[(Local, PoloniusRegionVid)],
    ) -> Self {
        let regions = Self::regions(regioncx, borrow_set, &loans, with_universals, subsets);
        let mut part = Self { loans, regions: Some(regions), ranges: None, accesses, is_excerpt: false };
        // Some regions are live everywhere.
        let universals = regioncx.universal_regions().universal_regions_iter();
        let mut everywhere =
            universals.chain(regioncx.liveness_constraints().without_variable().iter().copied());
        // In types with aliases, the facts say that more regions are live than the analysis of rustc, which
        // `find_ranges` uses.
        let mut live = LiveRegions::new(tcx);
        let in_alias = body.local_decls.iter().filter(|it| it.ty.has_aliases()).any(|local_decl| {
            let mut is_in_part = false;
            live.for_each(local_decl.ty, |region| is_in_part |= part.has(regioncx.to_region_vid(region)));
            is_in_part
        });
        if !everywhere.any(|region| part.has(region)) && !in_alias {
            part.ranges = Some(part.find_ranges(body, regioncx, borrow_set, move_data, drops));
        }
        part
    }

    /// The regions that these loans can get to, and the universal regions.
    pub(super) fn regions(
        regioncx: &RegionInferenceContextInner<'_>,
        borrow_set: &BorrowSet<'_>,
        loans: &Loans,
        with_universals: bool,
        subsets: &[Subset],
    ) -> DenseBitSet<RegionVid> {
        let universals = || regioncx.universal_regions().universal_regions_iter();
        let sccs = regioncx.constraint_sccs();
        let static_scc = sccs.scc(regioncx.universal_regions().fr_static);
        let starts = || {
            let starts = loans.iter().map(|loan| borrow_set[loan].region);
            starts.chain(with_universals.then(universals).into_iter().flatten())
        };
        let mut todo: Vec<_> = starts().map(|region| sccs.scc(region)).collect();
        let mut found = DenseBitSet::new_empty(sccs.num_sccs());
        todo.retain(|&scc| found.insert(scc));
        while !todo.is_empty() {
            while let Some(scc) = todo.pop() {
                if scc != static_scc {
                    todo.extend(sccs.successors(scc).iter().filter(|&&it| found.insert(it)));
                    continue;
                }
                // The graph has an edge from `'static` to every region, but no loan gets there that way.
                let constraints = regioncx.constraints.outlives().iter();
                let constraints = constraints.filter(|it| sccs.scc(it.sup) == scc);
                todo.extend(constraints.map(|it| sccs.scc(it.sub)).filter(|&it| found.insert(it)));
            }
            // These are not in the graph.
            for &(sup, sub, _) in subsets {
                if found.contains(sccs.scc(sup)) && found.insert(sccs.scc(sub)) {
                    todo.push(sccs.scc(sub));
                }
            }
        }
        let mut regions = DenseBitSet::new_empty(regioncx.definitions.len());
        if !found.contains(static_scc) {
            let is_found = |region: &RegionVid| found.contains(sccs.scc(*region));
            regioncx.definitions.indices().filter(is_found).for_each(|region| _ = regions.insert(region));
        } else {
            // All regions that have to outlive `'static` are in this SCC, but the loans may only get to some of them.
            starts().for_each(|region| _ = regions.insert(region));
            let constraints = regioncx.constraints.outlives().iter().map(|it| (it.sup, it.sub));
            let subsets = subsets.iter().map(|it| (it.0, it.1));
            repeat(constraints.chain(subsets), |(sup, sub)| regions.contains(sup) && regions.insert(sub));
        }
        regions
    }

    /// Finds the places where a region of the part is live, and those from which control gets there.
    fn find_ranges(
        &self,
        body: &Body<'_>,
        regioncx: &RegionInferenceContextInner<'_>,
        borrow_set: &BorrowSet<'_>,
        move_data: &MoveData<'_>,
        drops: &[(Local, PoloniusRegionVid)],
    ) -> Vec<(BasicBlock, Range<usize>)> {
        let blocks = &body.basic_blocks;
        let mut ranges = Ranges::new(body);

        let liveness = regioncx.liveness_constraints();
        let location_map = liveness.location_map();
        for region in self.regions.iter().flat_map(|it| it.iter()) {
            for span in liveness.point_liveness(region).into_iter().flat_map(|it| it.iter_intervals()) {
                let Location { mut block, statement_index: mut start } =
                    location_map.to_location(span.start);
                let last = location_map.to_location(span.last);
                while block < last.block {
                    ranges.add(block, start, ranges.len(block));
                    (block, start) = (block + 1, 0);
                }
                ranges.add(block, start, last.statement_index + 1);
            }
        }

        let live = ranges.of_block.iter_enumerated().filter(|(_, it)| !it.is_empty());
        let live: Vec<_> = live.map(|(block, it)| (block, it.start)).collect();
        for (block, start) in live {
            if start > 0 {
                ranges.of_block[block].start = start - 1;
            } else {
                for &block in &blocks.predecessors()[block] {
                    ranges.add_location(body.terminator_loc(block));
                }
            }
        }

        for loan in self.loans.iter() {
            ranges.add_location(borrow_set[loan].reserve_location);
        }

        // Destructors only matter where their variable may still hold something.
        let drops = drops.iter().filter(|it| self.has(it.1.into())).map(|it| it.0);
        #[allow(rustc::potential_query_instability)] // The order does not matter.
        for local in drops.collect::<FxHashSet<_>>() {
            let Some(path) = move_data.rev_lookup.find_local(local) else { continue };
            let sources = move_data.move_out_path_map[path].iter().map(|&it| move_data.move_outs[it].source);
            let mut moves: Vec<_> = sources.collect();
            moves.sort_unstable();
            // From there to the next move, or to the end of the block.
            let end = |from: Location| {
                let next = moves.get(moves.partition_point(|&it| it < from));
                next.filter(|it| it.block == from.block).map(|it| it.statement_index + 1)
            };
            let mut seen = DenseBitSet::new_empty(blocks.len());
            let mut todo = Vec::new();
            let go = |ranges: &mut Ranges<'_, '_>, todo: &mut Vec<_>, start, from: Location| {
                let end = end(from);
                ranges.add(from.block, start, end.unwrap_or(ranges.len(from.block)));
                if end.is_none() {
                    todo.push(from.block);
                }
            };
            let mut paths = vec![path];
            while let Some(path) = paths.pop() {
                paths.extend(move_data.move_paths[path].children(&move_data.move_paths).map(|it| it.0));
                for &init in &move_data.init_path_map[path] {
                    match move_data.inits[init].location {
                        InitLocation::Argument(_) => go(&mut ranges, &mut todo, 0, Location::START),
                        InitLocation::Statement(at) => {
                            go(&mut ranges, &mut todo, at.statement_index, at.successor_within_block());
                        }
                    }
                }
            }
            while let Some(block) = todo.pop() {
                for next in blocks[block].terminator().successors() {
                    if seen.insert(next) {
                        go(&mut ranges, &mut todo, 0, next.start_location());
                    }
                }
            }
        }

        ranges.finish()
    }

    pub(crate) fn has(&self, region: RegionVid) -> bool {
        self.regions.as_ref().is_none_or(|regions| regions.contains(region))
    }

    pub(super) fn asks_about(&self, loan: BorrowIndex, access: Location) -> bool {
        self.accesses.as_ref().is_none_or(|it| it.contains(&(loan, access)))
    }

    pub(super) fn contains(&self, location: Location) -> bool {
        self.ranges.as_ref().is_none_or(|ranges| {
            let next = ranges.partition_point(|it| it.0 < location.block);
            let range = ranges.get(next).filter(|it| it.0 == location.block);
            range.is_some_and(|it| it.1.contains(&location.statement_index))
        })
    }

    pub(super) fn ranges(&self, body: &Body<'_>) -> impl Iterator<Item = (BasicBlock, Range<usize>)> {
        let all = self.ranges.is_none().then(|| {
            let blocks = body.basic_blocks.iter_enumerated();
            blocks.map(|(block, data)| (block, 0..data.statements.len() + 1))
        });
        self.ranges.iter().flatten().cloned().chain(all.into_iter().flatten())
    }

    pub(super) fn locations(&self, body: &Body<'_>) -> impl Iterator<Item = Location> {
        self.ranges(body).flat_map(|(block, range)| {
            range.map(move |statement_index| Location { block, statement_index })
        })
    }

    /// The numbers of the points in the facts about this part, if they are not those in the whole function.
    pub(crate) fn location_table(&self, whole: &PoloniusLocationTable) -> Option<PoloniusLocationTable> {
        self.ranges.as_ref().map(|ranges| whole.of_part(ranges))
    }

    /// For each point of the facts, which one it is in the whole function.
    pub(crate) fn points(
        &self,
        body: &Body<'_>,
        whole: &PoloniusLocationTable,
    ) -> Option<Vec<LocationIndex>> {
        let points = |location| [whole.start_index(location), whole.mid_index(location)];
        self.ranges.is_some().then(|| self.locations(body).flat_map(points).collect())
    }
}
