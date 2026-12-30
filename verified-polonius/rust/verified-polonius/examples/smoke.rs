//! `cargo run --example smoke`: `let x = &mut a; a = 1; use(x)`, reduced to its facts.

use polonius_engine::{AllFacts, Atom, FactTypes};
use verified_polonius::{check, Counts};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Id(u32);

impl From<usize> for Id {
    fn from(x: usize) -> Id {
        Id(x as u32)
    }
}
impl From<Id> for usize {
    fn from(x: Id) -> usize {
        x.0 as usize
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

fn main() {
    let id = Id;
    let mut f = AllFacts::<Ids>::default();
    // points 0 -> 1 -> 2; loan 0 is taken at 0 in origin 0, which is in the type of variable 0
    f.cfg_edge = vec![(id(0), id(1)), (id(1), id(2))];
    f.loan_issued_at = vec![(id(0), id(0), id(0))];
    f.use_of_var_derefs_origin = vec![(id(0), id(0))];
    f.var_defined_at = vec![(id(0), id(0))];
    f.var_used_at = vec![(id(0), id(2))];
    // the write at 1 conflicts with the loan
    f.loan_invalidated_at = vec![(id(1), id(0))];
    let errors = check(&f, Counts::of(&f)).expect("ids in range");
    println!("{errors:?}");
    assert_eq!(errors.loan, [(0, 1)]);
    assert!(errors.subset.is_empty() && errors.moves.is_empty());

    // without the later use there is no conflict
    f.var_used_at.clear();
    assert_eq!(check(&f, Counts::of(&f)), Ok(Default::default()));
    // counts that are too small are refused
    assert!(check(&f, Counts { points: 2, ..Counts::of(&f) }).is_err());
    println!("ok");
}
