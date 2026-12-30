//! Broken versions of the reference evaluator, one rule changed in each.
//!
//! They answer one question: would these test inputs notice if an engine got this rule wrong?
//! `evaluate(f, Mutant::None)` is a copy of `oracle::evaluate` (checked by `selfcheck mutants`);
//! every other mutant differs from it in exactly one place, marked by its name below.

use crate::facts::{Facts, Loan, Origin, Path, Point, Var};
use crate::oracle::Answer;
use std::collections::HashSet;

macro_rules! mutants {
    ($( $name:ident: $what:literal, )*) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Mutant { None, $($name),* }
        /// Every mutant with a description of what it gets wrong.
        pub const MUTANTS: &[(Mutant, &str)] = &[ $((Mutant::$name, $what)),* ];
    };
}

mutants! {
    // Loans.
    NoKill: "loans are never killed",
    KillAtTarget: "a kill at the target of an edge stops the loan, not one at its source",
    LoansFlowBackward: "loans propagate against the cfg edges",
    LoanFlowIgnoresLiveness: "loans propagate into origins that are dead at the target",
    LoanLiveIgnoresLiveness: "a loan is live as soon as any origin holds it, dead or not",
    NoLoanThroughSubset: "loans do not flow along subsets",
    LoansNotAlongEdges: "loans never leave the point where they were issued",
    KillHidesError: "a loan is not reported at a point where it is killed",
    KillSparesFreshLoan: "a kill does not stop a loan issued at the same point",
    IssueNeedsLiveOrigin: "a loan issued into an origin that is dead there is lost",
    LoanFlowNeedsLiveTarget: "loans flow along subsets only into origins that are live there",
    LocationInsensitive: "every subset_base tuple holds at every point",
    BackEdgesIgnored: "subsets and loans do not follow cfg edges to earlier points",
    // Subsets.
    NoSubsetTransitivity: "subsets are not closed transitively at a point",
    TransitivityNeedsLiveMiddle: "no transitivity through an origin that is dead at the point",
    SubsetsNotAlongEdges: "subsets never propagate along the cfg",
    SubsetsFlowBackward: "subsets propagate against the cfg edges",
    SubsetIgnoresLiveness1: "a subset propagates even if origin1 is dead at the target",
    SubsetIgnoresLiveness2: "a subset propagates even if origin2 is dead at the target",
    SubsetNeedsLiveAtSource: "a subset propagates only if both origins are live at the source too",
    PairsIgnored: "pairs of `subset_everywhere` hold nowhere",
    PairsReversed: "pairs of `subset_everywhere` are read backwards",
    PairsNeedControlFlow: "pairs of `subset_everywhere` hold only at points with an edge",
    PairsAtFirstPoint: "pairs of `subset_everywhere` hold only at the first point",
    PairsReplaceRows: "a pair in `subset_everywhere` makes the table `subset_base` count as empty",
    // Subset errors.
    KnownNotTransitive: "declared subsets are not closed transitively",
    KnownReversed: "a declared `a: b` allows b <= a instead of a <= b",
    KnownSymmetric: "a declared `a: b` allows both directions",
    ReflexiveSubsetError: "a universal region that is a subset of itself is an error",
    SubsetErrorNeedsPlaceholderFact: "universal regions without a `placeholder` fact are skipped",
    SubsetErrorOnlyFirstUniversal: "origin2 of a subset error need not be universal",
    // Origin liveness.
    UniversalNotLive: "universal regions are not kept live",
    UniversalLiveEverywhere: "universal regions are live at all points, not only cfg nodes",
    UniversalLiveAtSourcesOnly: "universal regions are live at sources of cfg edges only",
    DefinitionIgnored: "a definition does not end the liveness of a variable",
    DefinitionAtTarget: "a definition at the target of an edge ends liveness, not at its source",
    DefinitionBeatsUse: "a variable used and defined at one point is not live there",
    LivenessIgnoresBackEdges: "liveness does not follow cfg edges to earlier points",
    DropIgnoresInitialization: "a drop makes a variable live even if it is certainly moved",
    DropUsesInitOnExit: "a drop looks at initialization on exit of its own point, not on entry",
    DropFlowIgnoresInitialization: "drop-liveness flows back through points where the variable is uninitialized",
    DropIgnoresDefinition: "drop-liveness flows back through definitions",
    DropUsesUseOrigins: "a drop touches the origins of a use",
    UseUsesDropOrigins: "a use touches only the origins of a drop",
    // Initialization and move errors.
    MoveOnlyExactPath: "moving a path does not move its children",
    AssignOnlyExactPath: "assigning a path does not initialize its children",
    AccessOnlyExactPath: "accessing a path does not access its children",
    OnlyDirectChildren: "operations reach children but not grandchildren",
    VarOnlyRootPath: "a variable is initialized only through its root path",
    MoveErrorUsesOwnExit: "a move error looks at the exit of the accessing point, not of its predecessors",
    AssignDoesNotReinitialize: "an assignment does not stop a path from being uninitialized",
    MoveDoesNotDeinitialize: "a move does not stop a path from being initialized",
    InitIgnoresBackEdges: "initialization does not follow cfg edges to earlier points",
    MoveAtSource: "a move at the source of an edge stops initialization, not one at its target",
    // Harmless, see `EQUIVALENT`.
    AncestorsNotClosed: "`ancestor_path` holds only direct parents",
}

/// Changes that cannot be noticed because they do not change the meaning. `closure_over_children`
/// repeats the step from an ancestor to a descendant until nothing changes, so direct parents are
/// enough for it: n steps to a child reach the same paths as one step to a descendant.
pub const EQUIVALENT: &[Mutant] = &[Mutant::AncestorsNotClosed];

fn closure_over_children(
    f: &Facts,
    base: &[(Path, u32)],
    ancestor_path: &HashSet<(Path, Path)>,
    only_once: bool,
) -> HashSet<(Path, u32)> {
    let mut rel: HashSet<(Path, u32)> = base.iter().copied().collect();
    loop {
        let mut changed = false;
        for (parent, x) in rel.clone() {
            for child in 0..f.n_paths {
                if ancestor_path.contains(&(parent, child)) {
                    changed |= rel.insert((child, x));
                }
            }
        }
        if !changed || only_once {
            return rel;
        }
    }
}

pub fn evaluate(f: &Facts, m: Mutant) -> Answer {
    use Mutant::*;
    let mut answer = Answer::default();
    let points = 0..f.n_points;
    let set2 = |v: &[(u32, u32)]| v.iter().copied().collect::<HashSet<(u32, u32)>>();

    // ----- initialization -----
    let child_path = set2(&f.child_path);
    let mut ancestor_path: HashSet<(Path, Path)> =
        child_path.iter().map(|&(child, parent)| (parent, child)).collect();
    while m != AncestorsNotClosed && m != OnlyDirectChildren {
        let mut changed = false;
        for (parent, child) in ancestor_path.clone() {
            for grandparent in 0..f.n_paths {
                if child_path.contains(&(parent, grandparent)) {
                    changed |= ancestor_path.insert((grandparent, child));
                }
            }
        }
        if !changed {
            break;
        }
    }
    let close = |base: &[(Path, u32)], exact: bool| {
        if exact {
            set2(base)
        } else {
            closure_over_children(f, base, &ancestor_path, m == OnlyDirectChildren)
        }
    };
    let path_moved_at = close(&f.path_moved_at_base, m == MoveOnlyExactPath);
    let path_assigned_at = close(&f.path_assigned_at_base, m == AssignOnlyExactPath);
    let path_accessed_at = close(&f.path_accessed_at_base, m == AccessOnlyExactPath);
    let path_begins_with_var = close(&f.path_is_var, m == VarOnlyRootPath);

    let mut initialized: HashSet<(Path, Point)> = path_assigned_at.clone();
    let mut uninitialized: HashSet<(Path, Point)> = path_moved_at.clone();
    loop {
        let mut changed = false;
        for &(p1, p2) in &f.cfg_edge {
            if m == InitIgnoresBackEdges && p2 <= p1 {
                continue;
            }
            for path in 0..f.n_paths {
                let moved = match m {
                    MoveDoesNotDeinitialize => false,
                    MoveAtSource => path_moved_at.contains(&(path, p1)),
                    _ => path_moved_at.contains(&(path, p2)),
                };
                if initialized.contains(&(path, p1)) && !moved {
                    changed |= initialized.insert((path, p2));
                }
                let assigned =
                    m != AssignDoesNotReinitialize && path_assigned_at.contains(&(path, p2));
                if uninitialized.contains(&(path, p1)) && !assigned {
                    changed |= uninitialized.insert((path, p2));
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut var_initialized: HashSet<(Var, Point)> = HashSet::new();
    for &(path, p) in &initialized {
        for var in 0..f.n_vars {
            if path_begins_with_var.contains(&(path, var)) {
                var_initialized.insert((var, p));
            }
        }
    }
    if m == MoveErrorUsesOwnExit {
        for &(path, p) in &path_accessed_at {
            if uninitialized.contains(&(path, p)) {
                answer.move_errors.insert((p, path));
            }
        }
    } else {
        for &(p1, p2) in &f.cfg_edge {
            for path in 0..f.n_paths {
                if uninitialized.contains(&(path, p1)) && path_accessed_at.contains(&(path, p2)) {
                    answer.move_errors.insert((p2, path));
                }
            }
        }
    }

    // ----- liveness -----
    let var_defined_at = set2(&f.var_defined_at);
    let mut use_live: HashSet<(Var, Point)> = f
        .var_used_at
        .iter()
        .copied()
        .filter(|at| m != DefinitionBeatsUse || !var_defined_at.contains(at))
        .collect();
    let mut drop_live: HashSet<(Var, Point)> = HashSet::new();
    for &(var, p) in &f.var_dropped_at {
        let ok = match m {
            DropIgnoresInitialization => true,
            DropUsesInitOnExit => var_initialized.contains(&(var, p)),
            _ => f.cfg_edge.iter().any(|&(p1, p2)| p2 == p && var_initialized.contains(&(var, p1))),
        };
        if ok {
            drop_live.insert((var, p));
        }
    }
    loop {
        let mut changed = false;
        for &(p1, p2) in &f.cfg_edge {
            if m == LivenessIgnoresBackEdges && p2 <= p1 {
                continue;
            }
            for var in 0..f.n_vars {
                let defined = match m {
                    DefinitionIgnored => false,
                    DefinitionAtTarget => var_defined_at.contains(&(var, p2)),
                    _ => var_defined_at.contains(&(var, p1)),
                };
                if use_live.contains(&(var, p2)) && !defined {
                    changed |= use_live.insert((var, p1));
                }
                let defined = m != DropIgnoresDefinition && var_defined_at.contains(&(var, p1));
                if drop_live.contains(&(var, p2))
                    && !defined
                    && (m == DropFlowIgnoresInitialization || var_initialized.contains(&(var, p1)))
                {
                    changed |= drop_live.insert((var, p1));
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut live: HashSet<(Origin, Point)> = HashSet::new();
    let of_use = if m == UseUsesDropOrigins { &f.drop_of_var_derefs_origin } else { &f.use_of_var_derefs_origin };
    let of_drop = if m == DropUsesUseOrigins { &f.use_of_var_derefs_origin } else { &f.drop_of_var_derefs_origin };
    for p in points.clone() {
        for &(var, origin) in of_use {
            if use_live.contains(&(var, p)) {
                live.insert((origin, p));
            }
        }
        for &(var, origin) in of_drop {
            if drop_live.contains(&(var, p)) {
                live.insert((origin, p));
            }
        }
    }
    for &origin in &f.universal_region {
        if m == UniversalLiveEverywhere {
            live.extend(points.clone().map(|p| (origin, p)));
        }
        if m != UniversalNotLive {
            for &(p1, p2) in &f.cfg_edge {
                live.insert((origin, p1));
                if m != UniversalLiveAtSourcesOnly {
                    live.insert((origin, p2));
                }
            }
        }
    }

    // ----- declared subsets -----
    let known_base = set2(&f.known_placeholder_subset);
    let mut known = known_base.clone();
    while m != KnownNotTransitive {
        let mut changed = false;
        for (o1, o2) in known.clone() {
            for o3 in 0..f.n_origins {
                if known_base.contains(&(o2, o3)) {
                    changed |= known.insert((o1, o3));
                }
            }
        }
        if !changed {
            break;
        }
    }

    // ----- borrow checking -----
    let loan_killed_at = set2(&f.loan_killed_at);
    let mut subset: HashSet<(Origin, Origin, Point)> = f.subset_base.iter().copied().collect();
    if m == PairsReplaceRows && !f.subset_everywhere.is_empty() {
        subset.clear();
    }
    for &(o1, o2) in &f.subset_everywhere {
        let (o1, o2) = if m == PairsReversed { (o2, o1) } else { (o1, o2) };
        subset.extend(points.clone().filter(|&p| match m {
            PairsIgnored => false,
            PairsNeedControlFlow => f.cfg_edge.iter().any(|&(p1, p2)| p1 == p || p2 == p),
            PairsAtFirstPoint => p == 0,
            _ => true,
        }).map(|p| (o1, o2, p)));
    }
    if m == LocationInsensitive {
        for &(o1, o2, _) in &f.subset_base {
            subset.extend(points.clone().map(|p| (o1, o2, p)));
        }
    }
    let issued: HashSet<(Origin, Loan, Point)> = f.loan_issued_at.iter().copied().collect();
    let issued_at: HashSet<(Loan, Point)> = issued.iter().map(|&(_, loan, p)| (loan, p)).collect();
    let mut contains: HashSet<(Origin, Loan, Point)> = issued
        .into_iter()
        .filter(|&(o, _, p)| m != IssueNeedsLiveOrigin || live.contains(&(o, p)))
        .collect();
    loop {
        let mut changed = false;
        if m != NoSubsetTransitivity {
            for (o1, o2, p) in subset.clone() {
                if m == TransitivityNeedsLiveMiddle && !live.contains(&(o2, p)) {
                    continue;
                }
                for o3 in 0..f.n_origins {
                    if subset.contains(&(o2, o3, p)) {
                        changed |= subset.insert((o1, o3, p));
                    }
                }
            }
        }
        for &(p1, p2) in &f.cfg_edge {
            if m == BackEdgesIgnored && p2 <= p1 {
                continue;
            }
            let (from, to) = if m == SubsetsFlowBackward { (p2, p1) } else { (p1, p2) };
            if m != SubsetsNotAlongEdges {
                for o1 in 0..f.n_origins {
                    for o2 in 0..f.n_origins {
                        if subset.contains(&(o1, o2, from))
                            && (m == SubsetIgnoresLiveness1 || live.contains(&(o1, to)))
                            && (m == SubsetIgnoresLiveness2 || live.contains(&(o2, to)))
                            && (m != SubsetNeedsLiveAtSource
                                || live.contains(&(o1, from)) && live.contains(&(o2, from)))
                        {
                            changed |= subset.insert((o1, o2, to));
                        }
                    }
                }
            }
            let (from, to) = if m == LoansFlowBackward { (p2, p1) } else { (p1, p2) };
            if m != LoansNotAlongEdges {
                for o in 0..f.n_origins {
                    for loan in 0..f.n_loans {
                        let killed = match m {
                            NoKill => false,
                            KillAtTarget => loan_killed_at.contains(&(loan, to)),
                            KillSparesFreshLoan => {
                                loan_killed_at.contains(&(loan, from))
                                    && !issued_at.contains(&(loan, from))
                            }
                            _ => loan_killed_at.contains(&(loan, from)),
                        };
                        if contains.contains(&(o, loan, from))
                            && !killed
                            && (m == LoanFlowIgnoresLiveness || live.contains(&(o, to)))
                        {
                            changed |= contains.insert((o, loan, to));
                        }
                    }
                }
            }
        }
        if m != NoLoanThroughSubset {
            for (o1, loan, p) in contains.clone() {
                for o2 in 0..f.n_origins {
                    if subset.contains(&(o1, o2, p))
                        && (m != LoanFlowNeedsLiveTarget || live.contains(&(o2, p)))
                    {
                        changed |= contains.insert((o2, loan, p));
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for &(p, loan) in &f.loan_invalidated_at {
        for o in 0..f.n_origins {
            if contains.contains(&(o, loan, p))
                && (m == LoanLiveIgnoresLiveness || live.contains(&(o, p)))
                && (m != KillHidesError || !loan_killed_at.contains(&(loan, p)))
            {
                answer.errors.insert((p, loan));
            }
        }
    }
    let universal: HashSet<Origin> = f.universal_region.iter().copied().collect();
    let has_placeholder = |o: Origin| f.placeholder.iter().any(|&(origin, _)| origin == o);
    for &(o1, o2, p) in &subset {
        let declared = match m {
            KnownReversed => known.contains(&(o2, o1)),
            KnownSymmetric => known.contains(&(o1, o2)) || known.contains(&(o2, o1)),
            _ => known.contains(&(o1, o2)),
        };
        if universal.contains(&o1)
            && (m == SubsetErrorOnlyFirstUniversal || universal.contains(&o2))
            && (m != SubsetErrorNeedsPlaceholderFact || has_placeholder(o1) && has_placeholder(o2))
            && !declared
            && (m == ReflexiveSubsetError || o1 != o2)
        {
            answer.subset_errors.insert((p, o1, o2));
        }
    }
    answer
}
