//! Runs the official `polonius-engine` on our facts.

use crate::facts::Facts;
use crate::oracle::Answer;
use polonius_engine::{Algorithm, AllFacts, Atom, FactTypes, Output};
use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Once;

macro_rules! atoms {
    ($($name:ident)*) => { $(
        #[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u32);
        impl From<usize> for $name {
            fn from(x: usize) -> Self { $name(x as u32) }
        }
        impl From<$name> for usize {
            fn from(x: $name) -> usize { x.0 as usize }
        }
        impl Atom for $name {
            fn index(self) -> usize { self.0 as usize }
        }
    )* };
}

atoms!(OriginAtom LoanAtom PointAtom VarAtom PathAtom);

#[derive(Copy, Clone, Debug)]
pub struct Types;

impl FactTypes for Types {
    type Origin = OriginAtom;
    type Loan = LoanAtom;
    type Point = PointAtom;
    type Variable = VarAtom;
    type Path = PathAtom;
}

pub fn to_all_facts(f: &Facts) -> AllFacts<Types> {
    let origin = OriginAtom;
    let loan = LoanAtom;
    let point = PointAtom;
    let var = VarAtom;
    let path = PathAtom;
    AllFacts {
        loan_issued_at: f.loan_issued_at.iter().map(|&(o, l, p)| (origin(o), loan(l), point(p))).collect(),
        universal_region: f.universal_region.iter().map(|&o| origin(o)).collect(),
        cfg_edge: f.cfg_edge.iter().map(|&(p, q)| (point(p), point(q))).collect(),
        loan_killed_at: f.loan_killed_at.iter().map(|&(l, p)| (loan(l), point(p))).collect(),
        subset_base: f.all_subsets().into_iter().map(|(a, b, p)| (origin(a), origin(b), point(p))).collect(),
        loan_invalidated_at: f.loan_invalidated_at.iter().map(|&(p, l)| (point(p), loan(l))).collect(),
        var_used_at: f.var_used_at.iter().map(|&(v, p)| (var(v), point(p))).collect(),
        var_defined_at: f.var_defined_at.iter().map(|&(v, p)| (var(v), point(p))).collect(),
        var_dropped_at: f.var_dropped_at.iter().map(|&(v, p)| (var(v), point(p))).collect(),
        use_of_var_derefs_origin: f.use_of_var_derefs_origin.iter().map(|&(v, o)| (var(v), origin(o))).collect(),
        drop_of_var_derefs_origin: f.drop_of_var_derefs_origin.iter().map(|&(v, o)| (var(v), origin(o))).collect(),
        child_path: f.child_path.iter().map(|&(c, p)| (path(c), path(p))).collect(),
        path_is_var: f.path_is_var.iter().map(|&(p, v)| (path(p), var(v))).collect(),
        path_assigned_at_base: f.path_assigned_at_base.iter().map(|&(a, p)| (path(a), point(p))).collect(),
        path_moved_at_base: f.path_moved_at_base.iter().map(|&(a, p)| (path(a), point(p))).collect(),
        path_accessed_at_base: f.path_accessed_at_base.iter().map(|&(a, p)| (path(a), point(p))).collect(),
        known_placeholder_subset: f.known_placeholder_subset.iter().map(|&(a, b)| (origin(a), origin(b))).collect(),
        placeholder: f.placeholder.iter().map(|&(o, l)| (origin(o), loan(l))).collect(),
    }
}

thread_local!(static QUIET: Cell<bool> = const { Cell::new(false) });

/// The official answer, or the panic message if the engine panics.
pub fn run(facts: &AllFacts<Types>, algorithm: Algorithm) -> Result<Answer, String> {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let default = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !QUIET.with(Cell::get) {
                default(info);
            }
        }));
    });

    QUIET.with(|q| q.set(true));
    let result = catch_unwind(AssertUnwindSafe(|| Output::compute(facts, algorithm, false)));
    QUIET.with(|q| q.set(false));

    match result {
        Ok(output) => {
            let mut answer = Answer::default();
            for (&point, loans) in &output.errors {
                answer.errors.extend(loans.iter().map(|&loan| (point.0, loan.0)));
            }
            for (&point, subsets) in &output.subset_errors {
                answer.subset_errors.extend(subsets.iter().map(|&(a, b)| (point.0, a.0, b.0)));
            }
            for (&point, paths) in &output.move_errors {
                answer.move_errors.extend(paths.iter().map(|&path| (point.0, path.0)));
            }
            Ok(answer)
        }
        Err(payload) => Err(payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_else(|| "panic".to_string())),
    }
}
