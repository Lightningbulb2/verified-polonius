//! `exh1` .. `exh8`: bounded-exhaustive families.
//!
//! Each family fixes a tiny shape and lets every remaining yes/no choice vary freely, so running
//! all its instances proves agreement for *every* input of that shape. Loans are issued and
//! invalidated so that the internal relations (which origin is live where, which loan sits in which
//! origin) show up directly in the reported errors.
//!
//! Instance `i` is choice vector `i * ODD mod 2^bits`: a bijection, so any prefix of the numbering is
//! already a spread-out sample.

use crate::facts::Facts;

/// Name and number of yes/no choices of each family.
pub const FAMILIES: [(&str, u32); 8] = [
    ("exh1", 23),
    ("exh2", 23),
    ("exh3", 23),
    ("exh4", 23),
    ("exh5", 21),
    // For two shortcuts of the Lean checker.
    ("exh6", 23),
    ("exh7", 23),
    ("exh8", 23),
];

struct Choices(u64);

impl Choices {
    fn yes(&mut self) -> bool {
        let bit = self.0 & 1 == 1;
        self.0 >>= 1;
        bit
    }
}

pub fn instance(family: usize, index: u64) -> Facts {
    let bits = FAMILIES[family].1;
    let mut c = Choices(index.wrapping_mul(0x9e37_79b9_7f4a_7c15) & ((1 << bits) - 1));
    match family {
        0 => loans_two_origins(&mut c),
        1 => loans_dying_middle(&mut c),
        2 => subset_errors(&mut c),
        3 => initialization_and_liveness(&mut c),
        4 => path_graphs(&mut c),
        5 => straight_code(&mut c),
        6 => runs_of_rows(&mut c),
        _ => pairs_and_rows(&mut c),
    }
}

/// Origin `o` is live exactly at the chosen points: its variable is defined everywhere, so its uses
/// do not propagate.
fn choose_liveness(f: &mut Facts, c: &mut Choices, origin: u32) {
    let var = f.n_vars;
    f.n_vars += 1;
    f.use_of_var_derefs_origin.push((var, origin));
    for p in 0..f.n_points {
        f.var_defined_at.push((var, p));
        if c.yes() {
            f.var_used_at.push((var, p));
        }
    }
}

/// Two origins, one loan, line `0 -> 1 -> 2` with optional loops: every choice of where the loan is
/// issued and killed, which subsets hold where, and which origin is live where.
fn loans_two_origins(c: &mut Choices) -> Facts {
    let mut f = Facts { n_points: 3, n_origins: 2, n_loans: 1, ..Facts::default() };
    f.cfg_edge = vec![(0, 1), (1, 2)];
    for edge in [(1, 1), (2, 1)] {
        if c.yes() {
            f.cfg_edge.push(edge);
        }
    }
    for p in 0..3 {
        f.loan_invalidated_at.push((p, 0));
        for o in 0..2 {
            if c.yes() {
                f.loan_issued_at.push((o, 0, p));
            }
        }
        for (a, b) in [(0, 1), (1, 0)] {
            if c.yes() {
                f.subset_base.push((a, b, p));
            }
        }
        if c.yes() {
            f.loan_killed_at.push((0, p));
        }
    }
    choose_liveness(&mut f, c, 0);
    choose_liveness(&mut f, c, 1);
    f
}

/// Three origins `0 -> 1 -> 2` where the middle one may die: the case the optimized algorithm
/// handles with its "live to dying" and "dying can reach" relations.
fn loans_dying_middle(c: &mut Choices) -> Facts {
    let mut f = Facts { n_points: 3, n_origins: 3, n_loans: 1, ..Facts::default() };
    f.cfg_edge = vec![(0, 1), (1, 2)];
    if c.yes() {
        f.cfg_edge.push((2, 0));
    }
    f.loan_issued_at.push((0, 0, 0));
    if c.yes() {
        f.loan_issued_at.push((1, 0, 1));
    }
    for p in 0..3 {
        f.loan_invalidated_at.push((p, 0));
        for (a, b) in [(0, 1), (1, 2), (1, 0)] {
            if c.yes() {
                f.subset_base.push((a, b, p));
            }
        }
        if c.yes() {
            f.loan_killed_at.push((0, p));
        }
    }
    for o in 0..3 {
        choose_liveness(&mut f, c, o);
    }
    f
}

/// Two points, three origins, any of which may be universal: declared subsets and their closure,
/// undeclared ones, reflexive ones, points outside the cfg.
fn subset_errors(c: &mut Choices) -> Facts {
    let mut f = Facts { n_points: 2, n_origins: 3, n_loans: 1, ..Facts::default() };
    for edge in [(0, 1), (1, 0), (1, 1)] {
        if c.yes() {
            f.cfg_edge.push(edge);
        }
    }
    for o in 0..3 {
        if c.yes() {
            f.universal_region.push(o);
            f.placeholder.push((o, f.n_loans));
            f.n_loans += 1;
        }
    }
    let pairs = [(0, 1), (0, 2), (2, 1), (1, 0)];
    for pair in pairs {
        if c.yes() {
            f.known_placeholder_subset.push(pair);
        }
    }
    for p in 0..2 {
        f.loan_invalidated_at.push((p, 0));
        for (a, b) in pairs {
            if c.yes() {
                f.subset_base.push((a, b, p));
            }
        }
    }
    if c.yes() {
        f.subset_base.push((0, 0, 0));
    }
    f.loan_issued_at.push((0, 0, 0));
    choose_liveness(&mut f, c, 0);
    choose_liveness(&mut f, c, 2);
    f
}

/// One variable, its path and one child path: every choice of moves, assignments, uses, definitions
/// and drops on a line of three points with optional loops. Origin 0 is live when the variable is
/// use-live, origin 1 when it is drop-live; each holds its own loan at every point.
fn initialization_and_liveness(c: &mut Choices) -> Facts {
    let mut f =
        Facts { n_points: 3, n_origins: 2, n_loans: 2, n_vars: 1, n_paths: 2, ..Facts::default() };
    f.cfg_edge = vec![(0, 1), (1, 2)];
    for edge in [(1, 1), (2, 1)] {
        if c.yes() {
            f.cfg_edge.push(edge);
        }
    }
    f.child_path = vec![(1, 0)];
    f.path_is_var = vec![(0, 0)];
    f.use_of_var_derefs_origin = vec![(0, 0)];
    f.drop_of_var_derefs_origin = vec![(0, 1)];
    for p in 0..3 {
        for o in 0..2 {
            f.loan_issued_at.push((o, o, p));
            f.loan_invalidated_at.push((p, o));
        }
        for path in 0..2 {
            f.path_accessed_at_base.push((path, p));
            if c.yes() {
                f.path_assigned_at_base.push((path, p));
            }
            if c.yes() {
                f.path_moved_at_base.push((path, p));
            }
        }
        if c.yes() {
            f.var_dropped_at.push((0, p));
        }
        if c.yes() {
            f.var_used_at.push((0, p));
        }
        if c.yes() {
            f.var_defined_at.push((0, p));
        }
    }
    f
}

/// Three paths with every possible `child_path` relation (forests, shared children, cycles, paths
/// below themselves), a move or assignment before the edge `0 -> 1`, and accesses and a drop after it.
fn path_graphs(c: &mut Choices) -> Facts {
    let mut f =
        Facts { n_points: 2, n_origins: 1, n_loans: 1, n_vars: 1, n_paths: 3, ..Facts::default() };
    f.cfg_edge = vec![(0, 1)];
    f.var_dropped_at = vec![(0, 1)];
    f.drop_of_var_derefs_origin = vec![(0, 0)];
    f.loan_issued_at = vec![(0, 0, 0), (0, 0, 1)];
    f.loan_invalidated_at = vec![(0, 0), (1, 0)];
    for child in 0..3 {
        for parent in 0..3 {
            if c.yes() {
                f.child_path.push((child, parent));
            }
        }
    }
    for path in 0..3 {
        f.path_accessed_at_base.push((path, 1));
        if c.yes() {
            f.path_is_var.push((path, 0));
        }
        if c.yes() {
            f.path_assigned_at_base.push((path, 0));
        }
        if c.yes() {
            f.path_moved_at_base.push((path, 0));
        }
        if c.yes() {
            f.path_moved_at_base.push((path, 1));
        }
    }
    f
}

/// One path among 64 (so that the Lean checker takes its shortcut for straight-line code), five
/// points in a line any part of which may be missing, four other edges, every choice of moves and
/// assignments, and one access. The order of the assignments matters to the checker, too.
fn straight_code(c: &mut Choices) -> Facts {
    let mut f = Facts { n_points: 5, n_paths: 64, ..Facts::default() };
    for edge in [(0, 1), (1, 2), (2, 3), (3, 4), (3, 1), (0, 3), (2, 2), (4, 2)] {
        if c.yes() {
            f.cfg_edge.push(edge);
        }
    }
    for p in 0..5 {
        if c.yes() {
            f.path_moved_at_base.push((63, p));
        }
        if c.yes() {
            f.path_assigned_at_base.push((63, p));
        }
    }
    if c.yes() {
        f.path_assigned_at_base.reverse();
    }
    // Four points for the access: it cannot fail at one that is never entered.
    let at = 1 + c.yes() as u32 + 2 * c.yes() as u32;
    f.path_accessed_at_base.push((63, at));
    if c.yes() {
        f.path_accessed_at_base.push((63, 2));
    }
    if c.yes() {
        // The first point entered from a later one.
        f.cfg_edge.push((1, 0));
    }
    f
}

/// Every table `subset_base` of seven rows, in every order and with every repetition, out of three
/// runs `(0, 1, p)`, `(1, 2, p)` and one row `(1, 0, 0)`; two or three points, with and without
/// edges between them. All three origins are universal, so that every subset is reported.
fn runs_of_rows(c: &mut Choices) -> Facts {
    let mut f = Facts { n_origins: 3, universal_region: vec![0, 1, 2], ..Facts::default() };
    f.n_points = 2 + c.yes() as u32;
    if c.yes() {
        f.cfg_edge = vec![(1, 0)];
    }
    const ROWS: [(u32, u32, u32); 8] =
        [(0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 0, 0)];
    for _ in 0..7 {
        let row = ROWS[c.yes() as usize + 2 * c.yes() as usize + 4 * c.yes() as usize];
        // With two points there is no point 2.
        f.subset_base.push((row.0, row.1, row.2.min(f.n_points - 1)));
    }
    f
}

/// Pairs that hold everywhere and rows of `subset_base` side by side, between three origins of which
/// two may be universal. Points 0 and 1 may have edges, point 2 has none, but pairs hold there, too.
/// Loan 0 is issued at point 0 and loan 1 at point 2.
fn pairs_and_rows(c: &mut Choices) -> Facts {
    let mut f = Facts { n_points: 3, n_origins: 3, n_loans: 2, ..Facts::default() };
    for pair in [(0, 1), (1, 2), (1, 0)] {
        if c.yes() {
            f.subset_everywhere.push(pair);
        }
    }
    if c.yes() {
        // An origin with itself, and whatever came first once more.
        f.subset_everywhere.push((1, 1));
        f.subset_everywhere.push(f.subset_everywhere[0]);
    }
    for row in [(0, 1, 0), (0, 1, 1), (1, 2, 0), (1, 2, 1), (1, 2, 2)] {
        if c.yes() {
            f.subset_base.push(row);
        }
    }
    for o in [0, 2] {
        if c.yes() {
            f.universal_region.push(o);
        }
    }
    if c.yes() {
        f.known_placeholder_subset.push((0, 2));
    }
    for edge in [(0, 1), (1, 0)] {
        if c.yes() {
            f.cfg_edge.push(edge);
        }
    }
    if c.yes() {
        f.loan_killed_at.push((0, 0));
    }
    f.loan_issued_at = vec![(0, 0, 0), (0, 1, 2)];
    f.loan_invalidated_at = vec![(0, 0), (1, 0), (2, 1)];
    choose_liveness(&mut f, c, 1);
    choose_liveness(&mut f, c, 2);
    // Origin 0 is live nowhere or, by one choice each, at the points that have edges.
    f.n_vars += 1;
    f.use_of_var_derefs_origin.push((2, 0));
    for p in 0..3 {
        f.var_defined_at.push((2, p));
        if p < 2 && c.yes() {
            f.var_used_at.push((2, p));
        }
    }
    f
}
