//! The strongly connected components (SCCs) of the constraint graph: sets of regions which have
//! to outlive each other and therefore have the same value.
//!
//! This is what `rustc_data_structures::graph::scc` computes for graphs of any kind, with the
//! same numbers and the same order. Nearly all bodies have only a few regions though, so what
//! counts here is to do little per region, constraint and body.

use std::mem;

use rustc_data_structures::graph::vec_graph::VecGraph;
use rustc_index::{IndexSlice, IndexVec};
use rustc_middle::ty::RegionVid;

use crate::constraints::graph::NormalConstraintGraph;
use crate::constraints::{ConstraintSccIndex, OutlivesConstraintIndex, OutlivesConstraintSet};

/// The SCCs of the constraint graph, and the graph that remains if each of them becomes a single
/// node. We have an edge from SCC A to SCC B if `A: B`.
pub(crate) struct ConstraintSccs {
    /// For each region, the SCC to which it belongs.
    scc_indices: IndexVec<RegionVid, ConstraintSccIndex>,

    /// The successors of all the SCCs, concatenated.
    all_successors: Vec<ConstraintSccIndex>,

    /// Where the successors of each SCC end in `all_successors`. They start where those of the
    /// previous SCC end.
    successors_end: IndexVec<ConstraintSccIndex, usize>,
}

impl ConstraintSccs {
    /// Computes the SCCs of `graph`, which has to be the graph of `constraints`.
    pub(crate) fn new(
        constraints: &OutlivesConstraintSet<'_>,
        graph: &NormalConstraintGraph,
        fr_static: RegionVid,
    ) -> Self {
        let num_regions = graph.first_constraints.len();
        let mut walk = SccWalk {
            constraints,
            graph,
            states: IndexVec::from_elem_n(State::NotVisited, num_regions),
            num_visited: 0,
            path: Vec::with_capacity(num_regions),
            unfinished: Vec::with_capacity(num_regions),
            successors_stack: Vec::with_capacity(constraints.outlives().len() + num_regions),
            last_predecessor: IndexVec::with_capacity(num_regions),
            all_successors: Vec::with_capacity(constraints.outlives().len() + num_regions),
            successors_end: IndexVec::with_capacity(num_regions),
        };

        // `'static` is the first region and has an edge to every region (#53178), so the walk
        // starts there and visits all the others from there.
        assert_eq!(fr_static, RegionVid::ZERO);
        let static_visit = walk.visit(fr_static);
        for region in graph.first_constraints.indices().skip(1) {
            if let State::NotVisited = walk.states[region] {
                walk.walk_from(region);
            }
            if let State::Complete(scc) = walk.states[region] {
                walk.successors_stack.push(scc);
            }
        }
        walk.complete_scc(static_visit);

        let scc_indices = walk
            .states
            .iter()
            .map(|state| match state {
                State::Complete(scc) => *scc,
                _ => unreachable!("region outside of all SCCs"),
            })
            .collect();
        ConstraintSccs {
            scc_indices,
            all_successors: walk.all_successors,
            successors_end: walk.successors_end,
        }
    }

    pub(crate) fn scc_indices(&self) -> &IndexSlice<RegionVid, ConstraintSccIndex> {
        &self.scc_indices
    }

    /// Returns the number of SCCs in the graph.
    pub(crate) fn num_sccs(&self) -> usize {
        self.successors_end.len()
    }

    /// Returns an iterator over the SCCs in the graph.
    ///
    /// The SCCs will be iterated in **dependency order** (or **post order**), meaning that if
    /// `S1 -> S2`, we will visit `S2` first and `S1` after.
    pub(crate) fn all_sccs(&self) -> impl Iterator<Item = ConstraintSccIndex> + 'static {
        self.successors_end.indices()
    }

    /// Returns the SCC to which a region `r` belongs.
    pub(crate) fn scc(&self, r: RegionVid) -> ConstraintSccIndex {
        self.scc_indices[r]
    }

    /// Returns the successors of the given SCC, without duplicates.
    pub(crate) fn successors(&self, scc: ConstraintSccIndex) -> &[ConstraintSccIndex] {
        let start = match scc.index().checked_sub(1) {
            Some(previous) => self.successors_end[ConstraintSccIndex::from_usize(previous)],
            None => 0,
        };
        &self.all_successors[start..self.successors_end[scc]]
    }

    /// Construct the reverse graph of the SCC graph.
    pub(crate) fn reverse(&self) -> VecGraph<ConstraintSccIndex> {
        VecGraph::new(
            self.num_sccs(),
            self.all_sccs()
                .flat_map(|source| {
                    self.successors(source).iter().map(move |&target| (target, source))
                })
                .collect(),
        )
    }
}

/// What the walk knows about a region.
#[derive(Clone, Copy)]
enum State {
    NotVisited,

    /// Visited, but the SCC is not complete yet. This is the number of a region of the same SCC
    /// which was visited before this one, or its own number as long as we know of none.
    Active(u32),

    Complete(ConstraintSccIndex),
}

/// A region of which we follow the constraints.
struct Visit {
    region: RegionVid,

    /// The number of the region, in the order of the visits.
    number: u32,

    /// The smallest number of a region known to be in the same SCC.
    lowest: u32,

    /// The next constraint to follow.
    next: Option<OutlivesConstraintIndex>,

    /// The length of `successors_stack` before the visit.
    successors_start: usize,
}

/// The state of [Tarjan's algorithm], a depth-first search.
///
/// [Tarjan's algorithm]: https://en.wikipedia.org/wiki/Tarjan%27s_strongly_connected_components_algorithm
struct SccWalk<'a, 'tcx> {
    constraints: &'a OutlivesConstraintSet<'tcx>,
    graph: &'a NormalConstraintGraph,
    states: IndexVec<RegionVid, State>,
    num_visited: u32,

    /// The regions between `'static` and the current one.
    path: Vec<Visit>,

    /// Regions whose constraints have all been followed, but which are in the same SCC as a
    /// region of `path`.
    unfinished: Vec<RegionVid>,

    /// The successors found so far for the SCCs which are not complete, with duplicates.
    successors_stack: Vec<ConstraintSccIndex>,

    /// The last SCC which got this one as its successor, to strip duplicates.
    last_predecessor: IndexVec<ConstraintSccIndex, ConstraintSccIndex>,

    all_successors: Vec<ConstraintSccIndex>,
    successors_end: IndexVec<ConstraintSccIndex, usize>,
}

impl SccWalk<'_, '_> {
    fn visit(&mut self, region: RegionVid) -> Visit {
        let number = self.num_visited;
        self.num_visited += 1;
        self.states[region] = State::Active(number);
        Visit {
            region,
            number,
            lowest: number,
            next: self.graph.first_constraints[region],
            successors_start: self.successors_stack.len(),
        }
    }

    /// Visits `region` and everything reachable from there that has not been visited yet.
    fn walk_from(&mut self, region: RegionVid) {
        let mut current = self.visit(region);
        loop {
            if let Some(constraint) = current.next {
                let successor = self.constraints[constraint].sub;
                match self.states[successor] {
                    State::NotVisited => {
                        // We will come back to this constraint and then find another state.
                        let visit = self.visit(successor);
                        self.path.push(mem::replace(&mut current, visit));
                        continue;
                    }
                    State::Active(number) => current.lowest = current.lowest.min(number),
                    State::Complete(scc) => self.successors_stack.push(scc),
                }
                current.next = self.graph.next_constraints[constraint];
            } else {
                if current.lowest == current.number {
                    self.complete_scc(current);
                } else {
                    self.states[current.region] = State::Active(current.lowest);
                    self.unfinished.push(current.region);
                }
                match self.path.pop() {
                    Some(previous) => current = previous,
                    None => return,
                }
            }
        }
    }

    /// Creates the SCC of `first`, which is the first region of the SCC that we visited.
    fn complete_scc(&mut self, first: Visit) {
        let scc = self.last_predecessor.next_index();
        self.last_predecessor.push(scc);

        self.states[first.region] = State::Complete(scc);
        while let Some(&region) = self.unfinished.last()
            && let State::Active(number) = self.states[region]
            && number >= first.number
        {
            self.states[region] = State::Complete(scc);
            self.unfinished.pop();
        }

        for &successor in &self.successors_stack[first.successors_start..] {
            if mem::replace(&mut self.last_predecessor[successor], scc) != scc {
                self.all_successors.push(successor);
            }
        }
        self.successors_stack.truncate(first.successors_start);
        self.successors_end.push(self.all_successors.len());
    }
}
