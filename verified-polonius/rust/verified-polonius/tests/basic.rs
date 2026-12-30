//! The interface, on facts small enough to work out by hand. The answers themselves are proved, and
//! compared with the official engine elsewhere (`bench/`, `factgen/`).

use polonius_engine::{AllFacts, Atom, FactTypes};
use verified_polonius::{check, check_compact, Counts, Malformed};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Id(u32);

impl From<usize> for Id {
    fn from(i: usize) -> Id {
        Id(i as u32)
    }
}

impl From<Id> for usize {
    fn from(id: Id) -> usize {
        id.0 as usize
    }
}

impl Atom for Id {
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug)]
struct Ids;

impl FactTypes for Ids {
    type Origin = Id;
    type Loan = Id;
    type Point = Id;
    type Variable = Id;
    type Path = Id;
}

/// Points 0 -> 1 -> 2. Loan 0 is issued into origin 0 at point 0; variable 0 holds a reference with
/// origin 0 and is used at point 2; at point 1 the borrowed place is changed.
fn conflict() -> AllFacts<Ids> {
    let mut f = AllFacts::<Ids>::default();
    f.cfg_edge = vec![(Id(0), Id(1)), (Id(1), Id(2))];
    f.loan_issued_at = vec![(Id(0), Id(0), Id(0))];
    f.loan_invalidated_at = vec![(Id(1), Id(0))];
    f.var_used_at = vec![(Id(0), Id(2))];
    f.use_of_var_derefs_origin = vec![(Id(0), Id(0))];
    f
}

#[test]
fn finds_a_conflict() {
    let f = conflict();
    let errors = check(&f, Counts::of(&f)).unwrap();
    assert_eq!(errors.loan, [(0, 1)]);
    assert!(errors.subset.is_empty() && errors.moves.is_empty());
}

#[test]
fn accepts_when_the_reference_is_dead() {
    let mut f = conflict();
    f.var_used_at = vec![(Id(0), Id(0))];
    assert_eq!(check(&f, Counts::of(&f)).unwrap(), Default::default());
}

/// In the compact form of `f`, `everywhere` relates pairs of origins at all of the `points` points.
#[test]
fn compact_form_means_every_point() {
    // The loan reaches the variable's origin 1 only through the relation 0 -> 1.
    let mut f = conflict();
    f.use_of_var_derefs_origin = vec![(Id(0), Id(1))];
    assert_eq!(check(&f, Counts::of(&f)).unwrap(), Default::default());
    let compact = |f: &AllFacts<Ids>, pairs: &[(Id, Id)]| {
        check_compact(f.clone(), pairs.to_vec(), Counts::of_compact(f, pairs, 3)).unwrap()
    };
    assert_eq!(compact(&f, &[(Id(0), Id(1))]).loan, [(0, 1)]);
    assert_eq!(compact(&f, &[(Id(1), Id(0))]), Default::default());
    assert_eq!(compact(&f, &[(Id(1), Id(1)), (Id(0), Id(2)), (Id(2), Id(1))]).loan, [(0, 1)]);
    // The same written out, and mixed.
    f.subset_base = (0..3).map(|p| (Id(0), Id(1), Id(p))).collect();
    assert_eq!(check(&f, Counts::of(&f)).unwrap().loan, [(0, 1)]);
    f.subset_base = (0..3).map(|p| (Id(0), Id(2), Id(p))).collect();
    assert_eq!(compact(&f, &[(Id(2), Id(1))]).loan, [(0, 1)]);

    // Two origins of the caller, undeclared, at a point that no other fact mentions: number 3.
    let mut f = AllFacts::<Ids>::default();
    f.universal_region = vec![Id(0), Id(1)];
    let pairs = vec![(Id(0), Id(1))];
    let on = |points| {
        let mut found = check_compact(f.clone(), pairs.clone(), Counts::of_compact(&f, &pairs, points)).unwrap();
        found.subset.sort();
        found
    };
    assert_eq!(on(4).subset, [(0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3)]);
    // Without points, "everywhere" is nowhere.
    assert_eq!(on(0), Default::default());
}

#[test]
fn refuses_ids_out_of_range() {
    let mut f = conflict();
    let mut n = Counts::of(&f);
    n.points = 2;
    assert_eq!(check(&f, n), Err(Malformed));
    let pairs = vec![(Id(0), Id(5))];
    let mut n = Counts::of_compact(&f, &pairs, 3);
    assert_eq!(n.origins, 6);
    assert!(check_compact(f.clone(), pairs.clone(), n).is_ok());
    n.origins = 5;
    assert_eq!(check_compact(f.clone(), pairs, n), Err(Malformed));
    // There is no count above the largest id.
    f.cfg_edge.push((Id(2), Id(u32::MAX)));
    assert_eq!(check(&f, Counts::of(&f)), Err(Malformed));
}

#[test]
fn works_on_many_threads() {
    let f = conflict();
    std::thread::scope(|s| {
        for _ in 0..16 {
            s.spawn(|| {
                for _ in 0..100 {
                    assert_eq!(check(&f, Counts::of(&f)).unwrap().loan, [(0, 1)]);
                }
            });
        }
    });
}

/// Lean's memory manager needs a setting for this, see `vp_init` in capi/vp_shim.c.
#[test]
#[cfg(target_os = "linux")]
fn big_functions_give_their_memory_back() {
    let megabytes = || {
        let pages = std::fs::read_to_string("/proc/self/statm").unwrap();
        pages.split(' ').nth(1).unwrap().parse::<usize>().unwrap() * 4096 >> 20
    };
    let mut f = conflict();
    f.loan_invalidated_at.resize(10_000_000, (Id(1), Id(1))); // loan 1 is never issued
    let before = megabytes();
    for i in 0..4 {
        let n = Counts::of(&f);
        let errors = if i < 2 { check(&f, n) } else { check_compact(f.clone(), vec![], n) };
        assert_eq!(errors.unwrap().loan, [(0, 1)]);
        assert!(megabytes() < before + 40, "from {before} MB to {} MB", megabytes());
    }
}

/// Lean's runtime must not get in the way of Rust's panics.
#[test]
fn panics_still_unwind() {
    let f = conflict();
    let caught = std::panic::catch_unwind(|| {
        check(&f, Counts::of(&f)).unwrap();
        panic!("on purpose");
    });
    assert!(caught.is_err());
    assert_eq!(check(&f, Counts::of(&f)).unwrap().loan, [(0, 1)]);
}
