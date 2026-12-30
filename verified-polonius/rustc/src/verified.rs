//! Calls the verified checker in place of `polonius_engine::Output::compute`.

use polonius_engine::Output;
use rustc_middle::mir::Body;
use rustc_middle::ty::TyCtxt;
use verified_polonius::{Counts, Directions, Tables};

use crate::BorrowIndex;
use crate::polonius::legacy::{
    Everywhere, LocationIndex, PoloniusFacts, PoloniusLocationTable, PoloniusOutput,
    PoloniusRegionVid,
};
use crate::polonius::{ConstraintDirection, LiveRegionVariances, record_live_region_variance};
use crate::universal_regions::UniversalRegions;

/// With `everywhere`, nobody else reads the facts, and they are used up. The `directions` are needed only
/// if there are loan errors.
pub(crate) fn compute(
    facts: &mut PoloniusFacts,
    everywhere: Option<Everywhere>,
    location_table: &PoloniusLocationTable,
    directions: impl FnOnce() -> Directions<PoloniusRegionVid>,
) -> PoloniusOutput {
    let tables = if let Some(everywhere) = everywhere {
        // "Everywhere" is at all points of the body, also those that no fact mentions.
        let points = location_table.all_points().count().try_into().expect("points fit in u32");
        let counts = Counts::of_compact(facts, &everywhere, points);
        assert_eq!(counts.points, points, "a fact mentions a point that the body does not have");
        Tables::from_compact(std::mem::take(facts), everywhere, counts)
    } else {
        Tables::new(facts, Counts::of(facts))
    };
    let mut found = tables.check().expect("every id is below its count");
    if !found.loan.is_empty() {
        // `-Zpolonius=next` sees that some of these accesses are fine, and misses it for others that the
        // check above accepts. Both are sound, so only what both reject is an error.
        found = tables.check_both(&directions()).expect("every origin is below its count");
    }
    found.loan.sort_unstable();
    found.loan.dedup();
    let mut out = empty();
    for (loan, point) in found.loan {
        let at_point = out.errors.entry(LocationIndex::from_u32(point)).or_default();
        at_point.push(BorrowIndex::from_u32(loan));
    }
    // All points where the first pair is an error, then those of the second one, and so on. rustc only asks
    // which pairs there are.
    let mut last = None;
    for (sub, sup, point) in found.subset {
        let pair = (PoloniusRegionVid::from_u32(sub), PoloniusRegionVid::from_u32(sup));
        if last.replace(pair) != Some(pair) {
            out.subset_errors.entry(LocationIndex::from_u32(point)).or_default().insert(pair);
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
/// on the variance of the types that have them.
pub(crate) fn directions<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    universal_regions: &UniversalRegions<'tcx>,
) -> Directions<PoloniusRegionVid> {
    let mut variances = LiveRegionVariances::default();
    for local in &body.local_decls {
        record_live_region_variance(tcx, &mut variances, universal_regions, local.ty);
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
