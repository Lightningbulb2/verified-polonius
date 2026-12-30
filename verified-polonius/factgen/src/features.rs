//! Which nasty situations does a function contain? The fuzzer counts them, to show that its inputs
//! really have what they are meant to have.

use crate::facts::{Dom, Facts, DOMS, RELATIONS};
use crate::oracle::Answer;
use std::collections::{HashMap, HashSet};

/// The number of different ids of a domain that occur in some row, in range or not.
pub fn ids_in_use(f: &Facts, dom: Dom) -> usize {
    let mut ids = HashSet::new();
    for (r, (_, columns)) in RELATIONS.iter().enumerate() {
        if columns.contains(&dom) {
            let words = f.words(r);
            for row in words.chunks_exact(columns.len()) {
                ids.extend(row.iter().zip(*columns).filter(|(_, c)| **c == dom).map(|(id, _)| *id));
            }
        }
    }
    ids.len()
}

/// Sizes of the numberings: ids in use of each kind, and different universal origins.
pub fn sizes(f: &Facts) -> [(&'static str, usize); 6] {
    let [points, origins, loans, vars, paths] = DOMS.map(|dom| ids_in_use(f, dom));
    let universal = f.universal_region.iter().collect::<HashSet<_>>().len();
    [
        ("points", points),
        ("origins", origins),
        ("loans", loans),
        ("variables", vars),
        ("paths", paths),
        ("universal origins", universal),
    ]
}

/// Everything reachable from point 0.
fn reachable(edges: &[(u32, u32)]) -> HashSet<u32> {
    let mut next: HashMap<u32, Vec<u32>> = HashMap::new();
    for &(p, q) in edges {
        next.entry(p).or_default().push(q);
    }
    let (mut seen, mut todo) = (HashSet::from([0]), vec![0]);
    while let Some(p) = todo.pop() {
        for &q in next.get(&p).map_or(&[][..], |v| v) {
            if seen.insert(q) {
                todo.push(q);
            }
        }
    }
    seen
}

fn has_duplicates(f: &Facts) -> bool {
    RELATIONS.iter().enumerate().any(|(r, (_, columns))| {
        let words = f.words(r);
        let mut seen = HashSet::new();
        words.chunks_exact(columns.len()).any(|row| !seen.insert(row))
    })
}

/// The name of each situation, and whether the function has it. `answer`: its errors.
pub fn features(f: &Facts, answer: &Answer) -> Vec<(&'static str, bool)> {
    let nodes: HashSet<u32> = f.cfg_edge.iter().flat_map(|&(p, q)| [p, q]).collect();
    let reached = reachable(&f.cfg_edge);
    let universal: HashSet<u32> = f.universal_region.iter().copied().collect();
    let issued: HashSet<(u32, u32)> = f.loan_issued_at.iter().map(|&(_, l, p)| (l, p)).collect();
    let killed: HashSet<(u32, u32)> = f.loan_killed_at.iter().copied().collect();
    let assigned: HashSet<(u32, u32)> = f.path_assigned_at_base.iter().copied().collect();
    let moved: HashSet<(u32, u32)> = f.path_moved_at_base.iter().copied().collect();
    let with_facts: HashSet<u32> = f
        .subset_base
        .iter()
        .flat_map(|&(a, b, _)| [a, b])
        .chain(f.subset_everywhere.iter().flat_map(|&(a, b)| [a, b]))
        .chain(f.loan_issued_at.iter().map(|t| t.0))
        .chain(f.use_of_var_derefs_origin.iter().map(|t| t.1))
        .chain(f.drop_of_var_derefs_origin.iter().map(|t| t.1))
        .chain(f.known_placeholder_subset.iter().flat_map(|&(a, b)| [a, b]))
        .chain(f.placeholder.iter().map(|t| t.0))
        .collect();
    let with_placeholder: HashSet<u32> = f.placeholder.iter().map(|t| t.0).collect();
    let mut points_of: HashMap<(u32, u32), HashSet<u32>> = HashMap::new();
    for &(a, b, p) in f.subset_base.iter().filter(|t| t.0 != t.1) {
        points_of.entry((a, b)).or_default().insert(p);
    }
    let everywhere = |missing: u32| {
        f.n_points > missing && points_of.values().any(|ps| ps.len() as u32 + missing == f.n_points)
    };
    let pairs = !f.subset_everywhere.is_empty();
    let errors = answer.errors.len() + answer.subset_errors.len() + answer.move_errors.len();
    vec![
        ("no error", errors == 0),
        ("1 error", errors == 1),
        ("10 to 99 errors", (10..100).contains(&errors)),
        ("100 errors or more", errors >= 100),
        ("a table with a row twice", has_duplicates(f)),
        ("a point that is its own successor", f.cfg_edge.iter().any(|(p, q)| p == q)),
        ("a point not reachable from the first", nodes.iter().any(|p| !reached.contains(p))),
        (
            "loans or subsets at a point without edges",
            f.loan_issued_at.iter().any(|t| !nodes.contains(&t.2))
                || f.subset_base.iter().any(|t| !nodes.contains(&t.2))
                || pairs && (0..f.n_points).any(|p| !nodes.contains(&p)),
        ),
        (
            "universal origin without any other fact",
            universal.iter().any(|o| !with_facts.contains(o)),
        ),
        (
            "universal origin without `placeholder`",
            universal.iter().any(|o| !with_placeholder.contains(o)),
        ),
        ("loan issued in a universal origin", f.loan_issued_at.iter().any(|t| universal.contains(&t.0))),
        ("loan killed where it is issued", issued.iter().any(|at| killed.contains(at))),
        ("loan issued more than once", {
            let mut seen = HashSet::new();
            f.loan_issued_at.iter().any(|t| !seen.insert(t.1))
        }),
        ("subset of an origin in itself", f.subset_base.iter().any(|t| t.0 == t.1)),
        ("rows of a subset at every point", everywhere(0)),
        ("rows of a subset at every point but one", f.n_points > 2 && everywhere(1)),
        ("a pair that holds everywhere", pairs),
        (
            "a pair that holds everywhere and has rows as well",
            f.subset_everywhere.iter().any(|pair| points_of.contains_key(pair)),
        ),
        ("a pair that holds everywhere, but no point", pairs && f.n_points == 0),
        ("path assigned and moved at one point", assigned.iter().any(|at| moved.contains(at))),
        ("nested paths", !f.child_path.is_empty()),
    ]
}
