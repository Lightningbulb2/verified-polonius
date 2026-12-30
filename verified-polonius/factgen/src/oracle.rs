//! Independent reference evaluator for the Polonius borrow-check rules.
//!
//! This file is meant to be checked by reading it next to the rule comments of the official engine
//! (`vendor/polonius-engine/src/output/{mod,initialization,liveness,naive}.rs`). It is slow on
//! purpose. How to read it:
//!
//! * a relation is a plain `HashSet` of tuples, with the columns in the order of the comments;
//! * a rule is written as "for all values of its variables: if the body holds, insert the head";
//! * the rules are applied again and again until a whole round adds no tuple.
//!
//! The rules only ever negate relations that are already complete (`path_moved_at`,
//! `path_assigned_at`, `var_defined_at`, `loan_killed_at`, `known_placeholder_subset`), so the order
//! in which rules are applied cannot change the result.
//!
//! Two things the engine does which its rule comments do not say, or say elsewhere:
//!
//! * `origin1 = origin2` never makes a subset error (the engine drops reflexive subsets, "remove
//!   symmetries");
//! * a universal region is live at every *cfg node*, that is at every point which occurs in
//!   `cfg_edge`. At any other point it is live only through a variable, like any other origin.
//!
//! The `placeholder` facts have no influence at all on the answer of the Naive algorithm.
//!
//! One relation of ours the engine does not have: a pair of `subset_everywhere` stands for a row of
//! `subset_base` at every point.

use crate::facts::{Facts, Loan, Origin, Path, Point, Var};
use std::collections::{BTreeSet, HashSet};

/// The three kinds of errors, with the columns in the order of the result file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Answer {
    pub errors: BTreeSet<(Point, Loan)>,
    pub subset_errors: BTreeSet<(Point, Origin, Origin)>,
    pub move_errors: BTreeSet<(Point, Path)>,
}

pub fn evaluate(f: &Facts) -> Answer {
    let (var_maybe_partly_initialized_on_exit, move_errors) = initialization(f);
    let origin_live_on_entry = liveness(f, &var_maybe_partly_initialized_on_exit);
    let known_placeholder_subset = known_placeholder_subset(f);
    let (errors, subset_errors) = borrow_check(f, &origin_live_on_entry, &known_placeholder_subset);
    Answer { errors, subset_errors, move_errors }
}

/// `initialization.rs`: which variables may be (partly) initialized, and move errors.
fn initialization(f: &Facts) -> (HashSet<(Var, Point)>, BTreeSet<(Point, Path)>) {
    let child_path: HashSet<(Path, Path)> = f.child_path.iter().copied().collect();

    // ancestor_path(Parent, Child) :- child_path(Child, Parent).
    let mut ancestor_path: HashSet<(Path, Path)> = HashSet::new();
    for &(child, parent) in &child_path {
        ancestor_path.insert((parent, child));
    }
    // ancestor_path(Grandparent, Child) :-
    //    ancestor_path(Parent, Child),
    //    child_path(Parent, Grandparent).
    loop {
        let mut changed = false;
        for parent in 0..f.n_paths {
            for child in 0..f.n_paths {
                for grandparent in 0..f.n_paths {
                    if ancestor_path.contains(&(parent, child))
                        && child_path.contains(&(parent, grandparent))
                    {
                        changed |= ancestor_path.insert((grandparent, child));
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // path_moved_at(Path, Point) :- path_moved_at_base(Path, Point).
    // path_moved_at(Child, Point) :- path_moved_at(Parent, Point), ancestor_path(Parent, Child).
    let path_moved_at = with_all_children(f, &f.path_moved_at_base, &ancestor_path);

    // path_assigned_at(Path, Point) :- path_assigned_at_base(Path, Point).
    // path_assigned_at(Child, Point) :- path_assigned_at(Parent, Point), ancestor_path(Parent, Child).
    let path_assigned_at = with_all_children(f, &f.path_assigned_at_base, &ancestor_path);

    // path_accessed_at(Path, Point) :- path_accessed_at_base(Path, Point).
    // path_accessed_at(Child, Point) :- path_accessed_at(Parent, Point), ancestor_path(Parent, Child).
    let path_accessed_at = with_all_children(f, &f.path_accessed_at_base, &ancestor_path);

    // path_begins_with_var(Path, Var) :- path_is_var(Path, Var).
    // path_begins_with_var(Child, Var) :- path_begins_with_var(Parent, Var), ancestor_path(Parent, Child).
    let path_begins_with_var = with_all_children(f, &f.path_is_var, &ancestor_path);

    // path_maybe_initialized_on_exit(path, point) :- path_assigned_at(path, point).
    let mut path_maybe_initialized_on_exit = path_assigned_at.clone();
    // path_maybe_uninitialized_on_exit(path, point) :- path_moved_at(path, point).
    let mut path_maybe_uninitialized_on_exit = path_moved_at.clone();
    loop {
        let mut changed = false;
        for &(point1, point2) in &f.cfg_edge {
            for path in 0..f.n_paths {
                // path_maybe_initialized_on_exit(path, point2) :-
                //     path_maybe_initialized_on_exit(path, point1),
                //     cfg_edge(point1, point2),
                //     !path_moved_at(path, point2).
                if path_maybe_initialized_on_exit.contains(&(path, point1))
                    && !path_moved_at.contains(&(path, point2))
                {
                    changed |= path_maybe_initialized_on_exit.insert((path, point2));
                }
                // path_maybe_uninitialized_on_exit(path, point2) :-
                //     path_maybe_uninitialized_on_exit(path, point1),
                //     cfg_edge(point1, point2)
                //     !path_assigned_at(path, point2).
                if path_maybe_uninitialized_on_exit.contains(&(path, point1))
                    && !path_assigned_at.contains(&(path, point2))
                {
                    changed |= path_maybe_uninitialized_on_exit.insert((path, point2));
                }
            }
        }
        if !changed {
            break;
        }
    }

    // var_maybe_partly_initialized_on_exit(var, point) :-
    //     path_maybe_initialized_on_exit(path, point).
    //     path_begins_with_var(path, var).
    let mut var_maybe_partly_initialized_on_exit = HashSet::new();
    for &(path, point) in &path_maybe_initialized_on_exit {
        for var in 0..f.n_vars {
            if path_begins_with_var.contains(&(path, var)) {
                var_maybe_partly_initialized_on_exit.insert((var, point));
            }
        }
    }

    // move_error(Path, TargetNode) :-
    //   path_maybe_uninitialized_on_exit(Path, SourceNode),
    //   cfg_edge(SourceNode, TargetNode),
    //   path_accessed_at(Path, TargetNode).
    let mut move_errors = BTreeSet::new();
    for &(source_node, target_node) in &f.cfg_edge {
        for path in 0..f.n_paths {
            if path_maybe_uninitialized_on_exit.contains(&(path, source_node))
                && path_accessed_at.contains(&(path, target_node))
            {
                move_errors.insert((target_node, path));
            }
        }
    }

    (var_maybe_partly_initialized_on_exit, move_errors)
}

/// Whatever holds for a path also holds for everything below it:
///
///   rel(Path, X) :- base(Path, X).
///   rel(Child, X) :- rel(Parent, X), ancestor_path(Parent, Child).
fn with_all_children(
    f: &Facts,
    base: &[(Path, u32)],
    ancestor_path: &HashSet<(Path, Path)>,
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
        if !changed {
            return rel;
        }
    }
}

/// `liveness.rs`: at which points an origin is live on entry.
fn liveness(
    f: &Facts,
    var_maybe_partly_initialized_on_exit: &HashSet<(Var, Point)>,
) -> HashSet<(Origin, Point)> {
    let var_defined_at: HashSet<(Var, Point)> = f.var_defined_at.iter().copied().collect();

    // var_live_on_entry(var, point) :- var_used_at(var, point).
    let mut var_live_on_entry: HashSet<(Var, Point)> = f.var_used_at.iter().copied().collect();

    // var_maybe_partly_initialized_on_entry(var, point2) :-
    //     var_maybe_partly_initialized_on_exit(var, point1),
    //     cfg_edge(point1, point2).
    let mut var_maybe_partly_initialized_on_entry: HashSet<(Var, Point)> = HashSet::new();
    for &(point1, point2) in &f.cfg_edge {
        for var in 0..f.n_vars {
            if var_maybe_partly_initialized_on_exit.contains(&(var, point1)) {
                var_maybe_partly_initialized_on_entry.insert((var, point2));
            }
        }
    }

    // var_drop_live_on_entry(var, point) :-
    //     var_dropped_at(var, point),
    //     var_maybe_partly_initialized_on_entry(var, point).
    let mut var_drop_live_on_entry: HashSet<(Var, Point)> = HashSet::new();
    for &(var, point) in &f.var_dropped_at {
        if var_maybe_partly_initialized_on_entry.contains(&(var, point)) {
            var_drop_live_on_entry.insert((var, point));
        }
    }

    loop {
        let mut changed = false;
        for &(point1, point2) in &f.cfg_edge {
            for var in 0..f.n_vars {
                // var_live_on_entry(var, point1) :-
                //     var_live_on_entry(var, point2),
                //     cfg_edge(point1, point2),
                //     !var_defined(var, point1).
                if var_live_on_entry.contains(&(var, point2))
                    && !var_defined_at.contains(&(var, point1))
                {
                    changed |= var_live_on_entry.insert((var, point1));
                }
                // var_drop_live_on_entry(Var, SourceNode) :-
                //   var_drop_live_on_entry(Var, TargetNode),
                //   cfg_edge(SourceNode, TargetNode),
                //   !var_defined_at(Var, SourceNode),
                //   var_maybe_partly_initialized_on_exit(Var, SourceNode).
                if var_drop_live_on_entry.contains(&(var, point2))
                    && !var_defined_at.contains(&(var, point1))
                    && var_maybe_partly_initialized_on_exit.contains(&(var, point1))
                {
                    changed |= var_drop_live_on_entry.insert((var, point1));
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut origin_live_on_entry = HashSet::new();
    // origin_live_on_entry(origin, point) :-
    //   var_drop_live_on_entry(var, point),
    //   drop_of_var_derefs_origin(var, origin).
    for &(var, origin) in &f.drop_of_var_derefs_origin {
        for point in 0..f.n_points {
            if var_drop_live_on_entry.contains(&(var, point)) {
                origin_live_on_entry.insert((origin, point));
            }
        }
    }
    // origin_live_on_entry(origin, point) :-
    //   var_live_on_entry(var, point),
    //   use_of_var_derefs_origin(var, origin).
    for &(var, origin) in &f.use_of_var_derefs_origin {
        for point in 0..f.n_points {
            if var_live_on_entry.contains(&(var, point)) {
                origin_live_on_entry.insert((origin, point));
            }
        }
    }
    // `make_universal_regions_live`: universal regions are live at every node of the cfg.
    for &origin in &f.universal_region {
        for &(point1, point2) in &f.cfg_edge {
            origin_live_on_entry.insert((origin, point1));
            origin_live_on_entry.insert((origin, point2));
        }
    }
    origin_live_on_entry
}

/// `mod.rs`, `compute_known_placeholder_subset`: the transitive closure of what the user declared.
fn known_placeholder_subset(f: &Facts) -> HashSet<(Origin, Origin)> {
    let base: HashSet<(Origin, Origin)> = f.known_placeholder_subset.iter().copied().collect();

    // known_placeholder_subset(Origin1, Origin2) :-
    //   known_placeholder_subset_base(Origin1, Origin2).
    let mut known = base.clone();
    // known_placeholder_subset(Origin1, Origin3) :-
    //   known_placeholder_subset(Origin1, Origin2),
    //   known_placeholder_subset_base(Origin2, Origin3).
    loop {
        let mut changed = false;
        for (origin1, origin2) in known.clone() {
            for origin3 in 0..f.n_origins {
                if base.contains(&(origin2, origin3)) {
                    changed |= known.insert((origin1, origin3));
                }
            }
        }
        if !changed {
            return known;
        }
    }
}

/// `naive.rs`: illegal accesses and undeclared subset relations.
fn borrow_check(
    f: &Facts,
    origin_live_on_entry: &HashSet<(Origin, Point)>,
    known_placeholder_subset: &HashSet<(Origin, Origin)>,
) -> (BTreeSet<(Point, Loan)>, BTreeSet<(Point, Origin, Origin)>) {
    let loan_killed_at: HashSet<(Loan, Point)> = f.loan_killed_at.iter().copied().collect();
    let placeholder_origin: HashSet<Origin> = f.universal_region.iter().copied().collect();

    // Rule 1: the initial subsets are the non-transitive `subset_base` static input.
    //
    // subset(Origin1, Origin2, Point) :-
    //   subset_base(Origin1, Origin2, Point).
    let mut subset: HashSet<(Origin, Origin, Point)> = f.subset_base.iter().copied().collect();
    // subset_base(Origin1, Origin2, Point) :-
    //   subset_everywhere(Origin1, Origin2), for each Point.
    for &(origin1, origin2) in &f.subset_everywhere {
        for point in 0..f.n_points {
            subset.insert((origin1, origin2, point));
        }
    }

    // Rule 4: the issuing origins are the ones initially containing loans.
    //
    // origin_contains_loan_on_entry(Origin, Loan, Point) :-
    //   loan_issued_at(Origin, Loan, Point).
    let mut origin_contains_loan_on_entry: HashSet<(Origin, Loan, Point)> =
        f.loan_issued_at.iter().copied().collect();

    loop {
        let mut changed = false;

        // Rule 2: compute the subset transitive closure, at a given point.
        //
        // subset(Origin1, Origin3, Point) :-
        //   subset(Origin1, Origin2, Point),
        //   subset(Origin2, Origin3, Point).
        for (origin1, origin2, point) in subset.clone() {
            for origin3 in 0..f.n_origins {
                if subset.contains(&(origin2, origin3, point)) {
                    changed |= subset.insert((origin1, origin3, point));
                }
            }
        }

        // Rule 3: propagate subsets along the CFG, according to liveness.
        //
        // subset(Origin1, Origin2, Point2) :-
        //   subset(Origin1, Origin2, Point1),
        //   cfg_edge(Point1, Point2),
        //   origin_live_on_entry(Origin1, Point2),
        //   origin_live_on_entry(Origin2, Point2).
        for &(point1, point2) in &f.cfg_edge {
            for origin1 in 0..f.n_origins {
                for origin2 in 0..f.n_origins {
                    if subset.contains(&(origin1, origin2, point1))
                        && origin_live_on_entry.contains(&(origin1, point2))
                        && origin_live_on_entry.contains(&(origin2, point2))
                    {
                        changed |= subset.insert((origin1, origin2, point2));
                    }
                }
            }
        }

        // Rule 5: propagate loans within origins, at a given point, according to subsets.
        //
        // origin_contains_loan_on_entry(Origin2, Loan, Point) :-
        //   origin_contains_loan_on_entry(Origin1, Loan, Point),
        //   subset(Origin1, Origin2, Point).
        for (origin1, loan, point) in origin_contains_loan_on_entry.clone() {
            for origin2 in 0..f.n_origins {
                if subset.contains(&(origin1, origin2, point)) {
                    changed |= origin_contains_loan_on_entry.insert((origin2, loan, point));
                }
            }
        }

        // Rule 6: propagate loans along the CFG, according to liveness.
        //
        // origin_contains_loan_on_entry(Origin, Loan, Point2) :-
        //   origin_contains_loan_on_entry(Origin, Loan, Point1),
        //   !loan_killed_at(Loan, Point1),
        //   cfg_edge(Point1, Point2),
        //   origin_live_on_entry(Origin, Point2).
        for &(point1, point2) in &f.cfg_edge {
            for origin in 0..f.n_origins {
                for loan in 0..f.n_loans {
                    if origin_contains_loan_on_entry.contains(&(origin, loan, point1))
                        && !loan_killed_at.contains(&(loan, point1))
                        && origin_live_on_entry.contains(&(origin, point2))
                    {
                        changed |= origin_contains_loan_on_entry.insert((origin, loan, point2));
                    }
                }
            }
        }

        if !changed {
            break;
        }
    }

    // Rule 7: compute whether a loan is live at a given point, i.e. whether it is
    // contained in a live origin at this point.
    //
    // loan_live_at(Loan, Point) :-
    //   origin_contains_loan_on_entry(Origin, Loan, Point),
    //   origin_live_on_entry(Origin, Point).
    let mut loan_live_at: HashSet<(Loan, Point)> = HashSet::new();
    for &(origin, loan, point) in &origin_contains_loan_on_entry {
        if origin_live_on_entry.contains(&(origin, point)) {
            loan_live_at.insert((loan, point));
        }
    }

    // Rule 8: compute illegal access errors, i.e. an invalidation of a live loan.
    //
    // errors(Loan, Point) :-
    //   loan_invalidated_at(Loan, Point),
    //   loan_live_at(Loan, Point).
    let mut errors = BTreeSet::new();
    for &(point, loan) in &f.loan_invalidated_at {
        if loan_live_at.contains(&(loan, point)) {
            errors.insert((point, loan));
        }
    }

    // Rule 9: compute illegal subset relations errors, i.e. the undeclared subsets
    // between two placeholder origins.
    //
    // subset_error(Origin1, Origin2, Point) :-
    //   subset(Origin1, Origin2, Point),
    //   placeholder_origin(Origin1),
    //   placeholder_origin(Origin2),
    //   !known_placeholder_subset(Origin1, Origin2).
    //
    // plus, from the code ("remove symmetries"): Origin1 != Origin2.
    let mut subset_errors = BTreeSet::new();
    for &(origin1, origin2, point) in &subset {
        if placeholder_origin.contains(&origin1)
            && placeholder_origin.contains(&origin2)
            && !known_placeholder_subset.contains(&(origin1, origin2))
            && origin1 != origin2
        {
            subset_errors.insert((point, origin1, origin2));
        }
    }

    (errors, subset_errors)
}
