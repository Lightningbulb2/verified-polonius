//! Runs the vendored official engine. Every sort is its own type, so the compiler checks the
//! column order against `facts.rs`.
use crate::inst::Inst;
use crate::Full;
use polonius_engine::{Algorithm, AllFacts, Atom, FactTypes, Output};

macro_rules! atom {
    ($($n:ident)*) => {$(
        #[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $n(pub u32);
        impl From<usize> for $n { fn from(x: usize) -> Self { $n(x as u32) } }
        impl From<$n> for usize { fn from(x: $n) -> usize { x.0 as usize } }
        impl Atom for $n { fn index(self) -> usize { self.0 as usize } }
    )*};
}
atom!(Origin Loan Point Variable MPath);

#[derive(Copy, Clone, Debug)]
pub struct T;
impl FactTypes for T {
    type Origin = Origin;
    type Loan = Loan;
    type Point = Point;
    type Variable = Variable;
    type Path = MPath;
}

pub fn facts(i: &Inst) -> AllFacts<T> {
    // Column k of the raw row becomes field k of the official tuple.
    macro_rules! r2 { ($f:ident, $a:ident, $b:ident) => {
        i.$f.iter().map(|r| ($a(r.0), $b(r.1))).collect::<Vec<_>>()
    }; }
    macro_rules! r3 { ($f:ident, $a:ident, $b:ident, $c:ident) => {
        i.$f.iter().map(|r| ($a(r.0), $b(r.1), $c(r.2))).collect::<Vec<_>>()
    }; }
    AllFacts {
        loan_issued_at: r3!(loan_issued_at, Origin, Loan, Point),
        universal_region: i.universal_region.iter().map(|&o| Origin(o)).collect(),
        cfg_edge: r2!(cfg_edge, Point, Point),
        loan_killed_at: r2!(loan_killed_at, Loan, Point),
        subset_base: r3!(subset_base, Origin, Origin, Point),
        loan_invalidated_at: r2!(loan_invalidated_at, Point, Loan),
        var_used_at: r2!(var_used_at, Variable, Point),
        var_defined_at: r2!(var_defined_at, Variable, Point),
        var_dropped_at: r2!(var_dropped_at, Variable, Point),
        use_of_var_derefs_origin: r2!(use_of_var_derefs_origin, Variable, Origin),
        drop_of_var_derefs_origin: r2!(drop_of_var_derefs_origin, Variable, Origin),
        child_path: r2!(child_path, MPath, MPath),
        path_is_var: r2!(path_is_var, MPath, Variable),
        path_assigned_at_base: r2!(path_assigned_at_base, MPath, Point),
        path_moved_at_base: r2!(path_moved_at_base, MPath, Point),
        path_accessed_at_base: r2!(path_accessed_at_base, MPath, Point),
        known_placeholder_subset: r2!(known_placeholder_subset, Origin, Origin),
        placeholder: r2!(placeholder, Origin, Loan),
    }
}

/// The three error maps, as sets of rows in the column order of `VP.Output`. Asserts that the
/// official output has no duplicate rows and lists loans and paths in ascending order.
pub fn errors(o: &Output<T>, full: &mut Full) {
    for (p, ls) in &o.errors {
        assert!(!ls.is_empty() && ls.windows(2).all(|w| w[0] < w[1]));
        for l in ls {
            assert!(full.loan_error.insert((l.0, p.0)));
        }
    }
    for (p, s) in &o.subset_errors {
        assert!(!s.is_empty());
        for (a, b) in s {
            assert!(full.subset_error.insert((a.0, b.0, p.0)));
        }
    }
    for (p, ms) in &o.move_errors {
        assert!(!ms.is_empty() && ms.windows(2).all(|w| w[0] < w[1]));
        for m in ms {
            assert!(full.move_error.insert((m.0, p.0)));
        }
    }
}

pub fn run(i: &Inst, alg: Algorithm, dump: bool) -> Full {
    let o = Output::compute(&facts(i), alg, dump);
    let mut full = Full::default();
    errors(&o, &mut full);
    if dump {
        for (p, xs) in &o.path_maybe_initialized_on_exit {
            full.path_init.extend(xs.iter().map(|x| (x.0, p.0)));
        }
        for (p, xs) in &o.path_maybe_uninitialized_on_exit {
            full.path_uninit.extend(xs.iter().map(|x| (x.0, p.0)));
        }
        for (p, xs) in &o.var_maybe_partly_initialized_on_exit {
            full.var_init.extend(xs.iter().map(|x| (x.0, p.0)));
        }
        for (p, xs) in &o.var_live_on_entry {
            full.var_live.extend(xs.iter().map(|x| (x.0, p.0)));
        }
        for (p, xs) in &o.var_drop_live_on_entry {
            full.var_drop_live.extend(xs.iter().map(|x| (x.0, p.0)));
        }
        for (p, xs) in &o.origin_live_on_entry {
            full.origin_live.extend(xs.iter().map(|x| (x.0, p.0)));
        }
        for (p, m) in &o.subset {
            for (a, bs) in m {
                full.subset.extend(bs.iter().map(|b| (a.0, b.0, p.0)));
            }
        }
        for (p, m) in &o.origin_contains_loan_at {
            for (a, ls) in m {
                full.contains.extend(ls.iter().map(|l| (a.0, l.0, p.0)));
            }
        }
        for (p, xs) in &o.loan_live_at {
            full.loan_live.extend(xs.iter().map(|x| (x.0, p.0)));
        }
    } else {
        // What rustc gets (`dump_enabled = false`): nothing but the three error maps.
        assert!(o.loan_live_at.is_empty() && o.origin_contains_loan_at.is_empty()
            && o.origin_contains_loan_anywhere.is_empty() && o.origin_live_on_entry.is_empty()
            && o.loan_invalidated_at.is_empty() && o.subset.is_empty()
            && o.subset_anywhere.is_empty() && o.var_live_on_entry.is_empty()
            && o.var_drop_live_on_entry.is_empty() && o.path_maybe_initialized_on_exit.is_empty()
            && o.path_maybe_uninitialized_on_exit.is_empty() && o.known_contains.is_empty()
            && o.var_maybe_partly_initialized_on_exit.is_empty());
    }
    full
}
