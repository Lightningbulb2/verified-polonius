//! Calls the verified checker in place of `polonius_engine::Output::compute`.

use polonius_engine::Output;
use rustc_middle::mir::Body;
use rustc_middle::ty::{RegionVid, TyCtxt};
use rustc_mir_dataflow::points::PointIndex;
use verified_polonius::{Counts, Directions, Tables};

use crate::BorrowIndex;
use crate::constraints::graph::NormalConstraintGraph;
use crate::polonius::legacy::{
    Accesses, Everywhere, LocationIndex, Open, Part, PoloniusFacts, PoloniusLocationTable, PoloniusOutput,
    PoloniusRegionVid, emit_facts,
};
use crate::polonius::{ConstraintDirection, LiveRegionVariances, record_live_region_variance};
use crate::region_infer::quick::{Answer, Conditions, Function, Loans};
use crate::universal_regions::UniversalRegions;

impl Function<'_, '_> {
    /// What Polonius says about the function, and the conditions that the creator of a closure has to fulfil. See
    /// `VP/Split.lean` for why this is right.
    pub(crate) fn decide(&self, location_table: &PoloniusLocationTable) -> (PoloniusOutput, Conditions) {
        let answer = {
            let _prof_timer = self.tcx.prof.generic_activity("polonius_quick_check");
            self.check()
        };
        let (suspects, relations) = match answer {
            Answer::Accepted(conditions) => return (empty(), conditions),
            Answer::Suspicious(suspects, relations) => (suspects, relations),
            Answer::Unknown => {
                let everything = Part::everything(self.borrow_set.len());
                return (self.check_exactly(location_table, &everything), Conditions::new());
            }
        };

        // What the exact checker confirms in an excerpt of the function is an error. If that is everything that the
        // quick check suspects, then there is no other one, and nobody needs the rest of the function.
        let mut output = empty();
        let mut open = Vec::new();
        let graph = self.regioncx.constraints.graph(self.regioncx.definitions.len());
        // For each loan, the exact checker goes through the places and regions of all the others in its excerpt. So
        // each excerpt is only about a few loans, and has as little as possible.
        for suspects in suspects.chunks(8) {
            let suspects = suspects.iter().map(|it| (it, it.accesses.clone())).collect();
            let suspects = self.confirm(location_table, &graph, suspects, true, &mut output);
            open.extend(self.confirm(location_table, &graph, suspects, false, &mut output));
        }
        output.errors.values_mut().for_each(|loans| loans.sort_unstable());
        let mut with_universals = false;
        if !relations.is_empty() {
            let excerpt = Part::of_relations(self.body, self.regioncx, self.borrow_set.len(), self.subsets, &relations);
            if let Some(excerpt) = excerpt {
                output.subset_errors = self.check_exactly(location_table, &excerpt).subset_errors;
            }
            let is_found = |&(a, b): &(RegionVid, RegionVid)| {
                output.subset_errors.values().any(|found| found.contains(&(a.into(), b.into())))
            };
            if !relations.iter().all(is_found) {
                with_universals = true;
                output.subset_errors.clear();
            }
        }
        if open.is_empty() && !with_universals {
            return (output, Conditions::new());
        }

        // The others get everything that their loans can get to.
        let Self { tcx, body, regioncx, borrow_set, move_data, subsets, drops, .. } = *self;
        let location_map = regioncx.liveness_constraints().location_map();
        let mut loans = Loans::new_empty(borrow_set.len());
        let mut accesses = Accesses::default();
        for (suspect, open) in &open {
            loans.insert(suspect.loan);
            let locations = open.iter().map(|&it| location_map.to_location(PointIndex::from_u32(it)));
            accesses.extend(locations.map(|it| (suspect.loan, it)));
        }
        let accesses = Some(accesses);
        let part =
            Part::new(tcx, body, regioncx, borrow_set, move_data, loans, accesses, with_universals, subsets, drops);
        let rest = self.check_exactly(location_table, &part);
        for (point, errors) in rest.errors {
            let at_point = output.errors.entry(point).or_default();
            at_point.extend(errors);
            at_point.sort_unstable();
        }
        output.subset_errors.extend(rest.subset_errors);
        (output, Conditions::new())
    }

    /// Looks for these errors in an excerpt of the function. Returns those that this does not confirm.
    fn confirm<'b>(
        &self,
        location_table: &PoloniusLocationTable,
        graph: &NormalConstraintGraph,
        suspects: Vec<Open<'b>>,
        few_regions: bool,
        output: &mut PoloniusOutput,
    ) -> Vec<Open<'b>> {
        if suspects.is_empty() {
            return suspects;
        }
        let Self { body, regioncx, borrow_set, subsets, .. } = *self;
        let excerpt = Part::of_accesses(body, regioncx, borrow_set, graph, &suspects, subsets, few_regions);
        let errors = self.check_exactly(location_table, &excerpt).errors;
        let location_map = regioncx.liveness_constraints().location_map();
        let mut rest = Vec::new();
        for (suspect, mut open) in suspects {
            open.retain(|&access| {
                let point = location_table.start_index(location_map.to_location(PointIndex::from_u32(access)));
                let is_found = errors.get(&point).is_some_and(|loans| loans.contains(&suspect.loan));
                if is_found {
                    output.errors.entry(point).or_default().push(suspect.loan);
                }
                !is_found
            });
            if !open.is_empty() {
                rest.push((suspect, open));
            }
        }
        rest
    }

    /// What the exact checker says about a part of the function.
    pub(crate) fn check_exactly(&self, location_table: &PoloniusLocationTable, part: &Part) -> PoloniusOutput {
        let Self { tcx, body, regioncx, borrow_set, move_data, subsets, drops, .. } = *self;
        let table = part.location_table(location_table);
        let table = table.as_ref().unwrap_or(location_table);
        let mut facts = PoloniusFacts::default();
        facts.drop_of_var_derefs_origin = drops.iter().copied().filter(|it| part.has(it.1.into())).collect();
        let mut everywhere = Some(Vec::new());
        emit_facts(
            &mut facts,
            &mut everywhere,
            tcx,
            table,
            body,
            borrow_set,
            part,
            move_data,
            regioncx,
            subsets,
        );
        let _prof_timer = tcx.prof.generic_activity("polonius_analysis");
        let mut points = part.points(body, location_table);
        if let Some(points) = &mut points {
            part.shorten(&mut facts, &mut everywhere, body, move_data, points);
        }
        let num_points = points.as_ref().map_or_else(|| table.all_points().count(), Vec::len);
        let directions = directions(tcx, body, &facts, regioncx.universal_regions());
        compute(&mut facts, everywhere, num_points, &directions, points)
    }
}

/// With `everywhere`, nobody else reads the facts, and they are used up. If they are only about a part of the function,
/// then `points` are the numbers of its points in the whole function.
pub(crate) fn compute(
    facts: &mut PoloniusFacts,
    everywhere: Option<Everywhere>,
    num_points: usize,
    directions: &Directions<PoloniusRegionVid>,
    points: Option<Vec<LocationIndex>>,
) -> PoloniusOutput {
    let tables = if let Some(everywhere) = everywhere {
        // "Everywhere" is at all points of the body, also those that no fact mentions.
        let num_points = num_points.try_into().expect("points fit in u32");
        let counts = Counts::of_compact(facts, &everywhere, num_points);
        assert_eq!(counts.points, num_points, "a fact mentions a point that the body does not have");
        Tables::from_compact(std::mem::take(facts), everywhere, counts)
    } else {
        Tables::new(facts, Counts::of(facts))
    };
    // `-Zpolonius=next` sees that some accesses are fine which the official engine rejects, and misses it for others
    // that the engine accepts. Both are sound, so only what both reject is an error.
    let mut found = tables.check_both(directions).expect("every id is below its count");
    found.loan.sort_unstable();
    found.loan.dedup();
    let whole = |point: u32| match &points {
        Some(points) => points[point as usize],
        None => LocationIndex::from_u32(point),
    };
    let mut out = empty();
    for (loan, point) in found.loan {
        let at_point = out.errors.entry(whole(point)).or_default();
        at_point.push(BorrowIndex::from_u32(loan));
    }
    // All points where the first pair is an error, then those of the second one, and so on. rustc only asks
    // which pairs there are.
    let mut last = None;
    for (sub, sup, point) in found.subset {
        let pair = (PoloniusRegionVid::from_u32(sub), PoloniusRegionVid::from_u32(sup));
        if last.replace(pair) != Some(pair) {
            out.subset_errors.entry(whole(point)).or_default().insert(pair);
        }
    }
    // rustc never reads `move_errors`: it finds those errors in another way.
    out
}

/// `Output` has no public constructor. The fields after `dump_enabled` are for debugging the official
/// engine, which leaves them empty as well unless it is asked for them.
pub(crate) fn empty() -> PoloniusOutput {
    Output {
        errors: Default::default(),
        subset_errors: Default::default(),
        move_errors: Default::default(),
        dump_enabled: false,
        loan_live_at: Default::default(),
        origin_contains_loan_at: Default::default(),
        origin_contains_loan_anywhere: Default::default(),
        origin_live_on_entry: Default::default(),
        loan_invalidated_at: Default::default(),
        subset: Default::default(),
        subset_anywhere: Default::default(),
        var_live_on_entry: Default::default(),
        var_drop_live_on_entry: Default::default(),
        path_maybe_initialized_on_exit: Default::default(),
        path_maybe_uninitialized_on_exit: Default::default(),
        known_contains: Default::default(),
        var_maybe_partly_initialized_on_exit: Default::default(),
    }
}

/// In which direction loans can move with the regions of the variables, for `-Zpolonius=next`: that depends
/// on the variance of the types that have them. The other variables do not matter.
pub(crate) fn directions<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    facts: &PoloniusFacts,
    universal_regions: &UniversalRegions<'tcx>,
) -> Directions<PoloniusRegionVid> {
    let mut variances = LiveRegionVariances::default();
    let mut last = None;
    for &(local, _) in &facts.use_of_var_derefs_origin {
        // One more variable may stand for regions that no variable has.
        if last.replace(local) != Some(local)
            && let Some(local) = body.local_decls.get(local)
        {
            record_live_region_variance(tcx, &mut variances, universal_regions, local.ty);
        }
    }
    let only = |direction| {
        let regions = variances.iter_enumerated().filter(|&(_, &it)| it == Some(direction));
        regions.map(|(region, _)| region.into()).collect()
    };
    Directions {
        forward_only: only(ConstraintDirection::Forward),
        backward_only: only(ConstraintDirection::Backward),
    }
}
