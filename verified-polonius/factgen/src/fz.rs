//! `fz-*`: inputs aimed at the design of the Lean checker (`lean/VP`), which
//!
//! * packs loans, variables, paths and origins into words of 63 bits, group by group;
//! * clears most paths with a shortcut for straight-line code before it solves the rest exactly;
//! * recognizes `subset_base` pairs that hold at every point by scanning runs of rows;
//! * gives origins *slots*, which it reuses for origins that are never present at the same point.
//!
//! So: numbers of items around 63 and 126, straight code with jumps into the middle, runs of rows
//! that are complete, nearly complete, repeated or out of order, and origins that come and go. The
//! expected answer never comes from here but from the official Naive algorithm, so nothing in these
//! generators has to be "right".

use crate::facts::{Dom, Facts, Point, DOMS, RELATIONS};
use crate::mirgen::mir;
use crate::raw::{raw, rename};
use crate::rng::Rng;
use crate::tiny::tiny;

/// Items per machine word in the checker.
const W: u32 = 63;

/// A number of items close to the end of one, two or three words.
fn boundary(rng: &mut Rng) -> u32 {
    match rng.below(10) {
        0..=5 => rng.pick(&[W - 1, W, W + 1, W + 2, 2 * W - 1, 2 * W, 2 * W + 1, 2 * W + 2]),
        6 => rng.pick(&[3 * W - 1, 3 * W, 3 * W + 1]),
        _ => rng.range(40, 140),
    }
}

/// `k` different numbers below `n` (all of them if `k >= n`), with a preference for the edges of
/// words, in random order.
fn some_ids(rng: &mut Rng, k: u32, n: u32) -> Vec<u32> {
    let mut ids: Vec<u32> = (0..n).collect();
    rng.shuffle(&mut ids);
    if rng.chance(60) {
        ids.sort_by_key(|id| !matches!(id % W, 0 | 1 | 61 | 62));
    }
    ids.truncate(k as usize);
    rng.shuffle(&mut ids);
    ids
}

/// One of the ids, usually one next to the end of a word.
fn near_an_edge(rng: &mut Rng, ids: &[u32]) -> u32 {
    let near: Vec<u32> = ids.iter().copied().filter(|id| matches!(id % W, 0 | 1 | 61 | 62)).collect();
    if near.is_empty() || rng.chance(30) { rng.pick(ids) } else { rng.pick(&near) }
}

// ----- pieces -----

/// Straight code with a few jumps.
fn line_cfg(rng: &mut Rng, f: &mut Facts, jumps: &[u32]) {
    let n = f.n_points;
    let gaps = rng.chance(20);
    for p in 1..n {
        if !gaps || rng.chance(85) {
            f.cfg_edge.push((p - 1, p));
        }
    }
    if n > 0 {
        for _ in 0..rng.weighted(jumps) {
            f.cfg_edge.push((rng.below(n), rng.below(n)));
        }
        if rng.chance(10) {
            let p = rng.below(n);
            f.cfg_edge.push((p, p));
        }
    }
    match rng.below(4) {
        0 => f.cfg_edge.reverse(),
        1 => rng.shuffle(&mut f.cfg_edge),
        _ => {}
    }
}

/// The points at which a pair of `subset_base` holds, in the order of the rows.
fn run_of_points(rng: &mut Rng, n: u32) -> Vec<Point> {
    let mut all: Vec<Point> = (0..n).collect();
    if n == 0 {
        return all;
    }
    match rng.weighted(&[30, 14, 6, 6, 5, 6, 8, 5, 5, 15]) {
        0 => {}
        1 => {
            all.remove(rng.below(n) as usize);
        }
        2 => all.extend(0..n),
        3 => rng.shuffle(&mut all),
        4 => all.reverse(),
        5 => {
            // One row twice, in the middle of the run.
            let p = rng.below(n);
            all.insert(p as usize, p);
        }
        6 => {
            all.drain(..rng.range(1, n) as usize);
        }
        7 => all.push(rng.below(n)),
        8 => {
            // Complete, but it starts somewhere else.
            all.rotate_left(rng.below(n) as usize);
        }
        _ => {
            let percent = rng.pick(&[15, 40, 70]);
            all.retain(|_| rng.chance(percent));
        }
    }
    all
}

/// Appends the rows of several pairs: one pair after the other as rustc does, point by point, or in
/// random order.
fn add_runs(rng: &mut Rng, f: &mut Facts, runs: Vec<(u32, u32, Vec<Point>)>) {
    let mut rows: Vec<(u32, u32, u32)> =
        runs.into_iter().flat_map(|(a, b, ps)| ps.into_iter().map(move |p| (a, b, p))).collect();
    match rng.below(8) {
        0 => rows.sort_by_key(|&(_, _, p)| p),
        1 => rng.shuffle(&mut rows),
        2 => rows.sort(),
        _ => {}
    }
    f.subset_base.extend(rows);
}

/// Makes `origins` live through variable `v`: exactly at chosen points, or by ordinary uses and
/// definitions.
fn live_somewhere(rng: &mut Rng, f: &mut Facts, v: u32, origins: &[u32], percent: u32) {
    let n = f.n_points;
    for &o in origins {
        f.use_of_var_derefs_origin.push((v, o));
    }
    if n == 0 {
        return;
    }
    match rng.below(3) {
        0 => {
            for p in 0..n {
                f.var_defined_at.push((v, p));
                if rng.chance(percent) {
                    f.var_used_at.push((v, p));
                }
            }
        }
        1 => {
            // Live from a definition to the last use.
            let (a, b) = (rng.below(n), rng.below(n));
            f.var_defined_at.push((v, a.min(b)));
            f.var_used_at.push((v, a.max(b)));
        }
        _ => {
            for _ in 0..rng.range(1, 2) {
                f.var_used_at.push((v, rng.below(n)));
            }
            for _ in 0..rng.below(3) {
                f.var_defined_at.push((v, rng.below(n)));
            }
        }
    }
}

fn add_loans(rng: &mut Rng, f: &mut Facts, loans: &[u32], into: &[u32]) {
    let n = f.n_points;
    if n == 0 || into.is_empty() {
        return;
    }
    let busy = rng.pick(&[15, 40, 80]);
    for &loan in loans {
        for _ in 0..rng.weighted(&[1, 8, 2, 1]) {
            let p = rng.below(n).min(rng.below(n));
            f.loan_issued_at.push((rng.pick(into), loan, p));
            if rng.chance(8) {
                f.loan_killed_at.push((loan, p));
            }
        }
        if rng.chance(25) {
            f.loan_killed_at.push((loan, rng.below(n)));
        }
        for p in 0..n {
            if rng.chance(busy) {
                f.loan_invalidated_at.push((p, loan));
            }
        }
    }
}

/// Universal origins with their placeholder loans, and some declared relations. `pairs` are
/// relations that may hold: declaring some of them makes errors common but not universal.
fn make_universal(rng: &mut Rng, f: &mut Facts, us: &[u32], pairs: &[(u32, u32)]) {
    f.universal_region.extend(us);
    if rng.chance(90) {
        for &u in us {
            f.placeholder.push((u, f.n_loans));
            f.n_loans += 1;
        }
    }
    let declared = rng.pick(&[0, 30, 60, 95]);
    for &pair in pairs {
        if rng.chance(declared) {
            f.known_placeholder_subset.push(pair);
        }
    }
    if us.len() > 1 {
        for _ in 0..rng.below(4) {
            f.known_placeholder_subset.push((rng.pick(us), rng.pick(us)));
        }
    }
}

/// Assignments, moves and accesses of one path.
fn path_events(rng: &mut Rng, f: &mut Facts, path: u32) {
    let n = f.n_points;
    if n == 0 {
        return;
    }
    match rng.weighted(&[25, 25, 25, 25]) {
        0 => {
            // Assigned, then used further down.
            let a = rng.below(n);
            f.path_assigned_at_base.push((path, a));
            for _ in 0..rng.range(1, 3) {
                let q = (a + rng.pick(&[0, 1, 1, 2, 3])).min(n - 1);
                f.path_accessed_at_base.push((path, q));
            }
            if rng.chance(50) {
                f.path_moved_at_base.push((path, rng.below(n)));
            }
        }
        1 => {
            // Assigned and moved at the same point, accessed there or right after.
            let a = rng.below(n);
            f.path_assigned_at_base.push((path, a));
            f.path_moved_at_base.push((path, a));
            f.path_accessed_at_base.push((path, (a + rng.below(3)).min(n - 1)));
            if rng.chance(30) {
                f.path_assigned_at_base.push((path, rng.below(n)));
            }
        }
        2 => {
            // Moved on entry like a local variable, assigned, accessed, perhaps moved again.
            f.path_moved_at_base.push((path, 0));
            let a = rng.below(n);
            f.path_assigned_at_base.push((path, a));
            f.path_accessed_at_base.push((path, rng.range(a, n - 1)));
            if rng.chance(60) {
                let q = rng.range(a, n - 1);
                f.path_accessed_at_base.push((path, q));
                f.path_moved_at_base.push((path, q));
            }
        }
        _ => {
            for _ in 0..rng.below(4) {
                f.path_assigned_at_base.push((path, rng.below(n)));
            }
            for _ in 0..rng.below(4) {
                f.path_moved_at_base.push((path, rng.below(n)));
            }
            for _ in 0..rng.range(1, 4) {
                f.path_accessed_at_base.push((path, rng.below(n)));
            }
        }
    }
}

// ----- kinds -----

/// Straight code with jumps into the middle, and paths that are assigned, moved and accessed close
/// together; usually with at least 64 path numbers, because only then the checker's shortcut runs.
/// A dropped variable or two make loan errors depend on initialization as well.
pub fn line(rng: &mut Rng) -> Facts {
    let mut f = Facts { n_points: rng.range(1, 14), ..Facts::default() };
    line_cfg(rng, &mut f, &[4, 4, 2, 1]);
    let k = rng.range(1, 6);
    f.n_paths = if rng.chance(85) { rng.range(W + 1, 3 * W + 2) } else { rng.range(k, W) };
    let paths = some_ids(rng, k, f.n_paths);
    for (i, &path) in paths.iter().enumerate() {
        path_events(rng, &mut f, path);
        if i > 0 && rng.chance(40) {
            f.child_path.push((path, rng.pick(&paths[..i])));
        }
    }
    if rng.chance(6) {
        f.child_path.push((rng.pick(&paths), rng.pick(&paths)));
    }
    if rng.chance(50) {
        f.n_vars = rng.range(1, 3);
        f.n_origins = f.n_vars;
        f.n_loans = rng.range(1, 2);
        for v in 0..f.n_vars {
            f.path_is_var.push((rng.pick(&paths), v));
            f.drop_of_var_derefs_origin.push((v, v));
            for _ in 0..rng.range(1, 2) {
                f.var_dropped_at.push((v, rng.below(f.n_points)));
            }
            if rng.chance(30) {
                f.var_defined_at.push((v, rng.below(f.n_points)));
            }
        }
        let (loans, origins): (Vec<u32>, Vec<u32>) =
            ((0..f.n_loans).collect(), (0..f.n_origins).collect());
        add_loans(rng, &mut f, &loans, &origins);
    }
    f
}

/// A few origins whose `subset_base` rows come as runs of every shape.
pub fn rows(rng: &mut Rng) -> Facts {
    let mut f = Facts {
        n_points: rng.range(1, 9),
        n_origins: rng.range(2, 7),
        n_loans: rng.range(0, 3),
        ..Facts::default()
    };
    line_cfg(rng, &mut f, &[5, 4, 1]);
    let origins: Vec<u32> = (0..f.n_origins).collect();
    let loans: Vec<u32> = (0..f.n_loans).collect();
    let mut runs = Vec::new();
    for _ in 0..rng.range(1, 7) {
        let (a, b) = (rng.pick(&origins), rng.pick(&origins));
        runs.push((a, b, run_of_points(rng, f.n_points)));
        if rng.chance(10) {
            // The same pair again, right after itself.
            runs.push((a, b, run_of_points(rng, f.n_points)));
        }
    }
    let pairs: Vec<(u32, u32)> = runs.iter().map(|r| (r.0, r.1)).collect();
    add_runs(rng, &mut f, runs);
    add_loans(rng, &mut f, &loans, &origins);
    let percent = rng.pick(&[20, 50, 85]);
    f.n_vars = f.n_origins;
    for &o in &origins {
        if rng.chance(75) {
            live_somewhere(rng, &mut f, o, &[o], percent);
        }
    }
    let share = rng.pick(&[0, 40, 80]);
    let us: Vec<u32> = origins.iter().copied().filter(|_| rng.chance(share)).collect();
    make_universal(rng, &mut f, &us, &pairs);
    f
}

/// Origins that come and go, like the variables a register allocator sees: many of them, few at any
/// one point, or more than 63 at once.
pub fn slots(rng: &mut Rng) -> Facts {
    let mut f = Facts { n_points: rng.range(2, 12), ..Facts::default() };
    line_cfg(rng, &mut f, &[5, 4, 2, 1]);
    let n = f.n_points;
    f.n_origins = if rng.chance(50) { boundary(rng) } else { rng.range(4, 40) };
    let origins: Vec<u32> = (0..f.n_origins).collect();
    f.n_loans = match rng.below(10) {
        0 => boundary(rng),
        1 => 0,
        _ => rng.range(1, 5),
    };
    let loans: Vec<u32> = (0..f.n_loans).collect();

    // Each origin is live in an interval, now and then with a hole.
    f.n_vars = f.n_origins;
    let long = rng.pick(&[1, 2, 4, n]);
    let mut from = Vec::new();
    for &o in &origins {
        f.use_of_var_derefs_origin.push((o, o));
        let a = rng.below(n);
        let b = (a + rng.below(long + 1)).min(n - 1);
        from.push((a, b));
        for p in 0..n {
            f.var_defined_at.push((o, p));
            if (a..=b).contains(&p) && !rng.chance(5) {
                f.var_used_at.push((o, p));
            }
        }
    }
    // Values flow from a few sources through origins alive at the same time.
    let mut pairs = Vec::new();
    for &o in &origins {
        for _ in 0..rng.weighted(&[3, 6, 2]) {
            let other = rng.pick(&origins);
            let pair = if rng.chance(50) { (o, other) } else { (other, o) };
            pairs.push(pair);
            let (a, b) = from[o as usize];
            f.subset_base.push((pair.0, pair.1, rng.range(a, b)));
        }
    }
    let sources: Vec<u32> = (0..rng.range(1, 6)).map(|_| rng.pick(&origins)).collect();
    for &s in &sources {
        for _ in 0..rng.range(1, 8) {
            f.subset_base.push((s, rng.pick(&origins), rng.below(n)));
        }
    }
    add_loans(rng, &mut f, &loans, &sources);
    let k = rng.pick(&[0, 0, 1, 2, 5]);
    let us: Vec<u32> = (0..k).map(|_| rng.pick(&origins)).collect();
    make_universal(rng, &mut f, &us, &pairs);
    f
}

/// Around 63 or 126 paths, variables, loans, universal origins or origins that matter, usually one
/// or two of these at a time. Everything is sparse, so that neighbours in a word differ.
pub fn wide(rng: &mut Rng) -> Facts {
    let mut wide = [false; 5];
    for _ in 0..rng.weighted(&[0, 60, 30, 10]) {
        wide[rng.below(5) as usize] = true;
    }
    let [paths, vars, loans, universals, mids] = wide;
    let small = |rng: &mut Rng| rng.pick(&[0, 1, 2, 3, 5]);
    let size = |rng: &mut Rng, wide: bool| if wide { boundary(rng) } else { small(rng) };
    let n_wide = wide.iter().filter(|w| **w).count() as u32;
    let mut f = Facts { n_points: rng.range(1, 10 / n_wide), ..Facts::default() };
    line_cfg(rng, &mut f, &[5, 4, 2, 1]);
    let n = f.n_points;

    // Origins: universal ones, sources of loans, those in the middle, and targets.
    let n_universal = size(rng, universals);
    let n_sources = if loans && rng.chance(50) { rng.range(2, 70) } else { rng.range(1, 3) };
    let n_mids = size(rng, mids);
    let n_targets = rng.range(1, 3);
    f.n_origins = n_universal + n_sources + n_mids + n_targets;
    let ids = some_ids(rng, f.n_origins, f.n_origins);
    let (us, rest) = ids.split_at(n_universal as usize);
    let (sources, rest) = rest.split_at(n_sources as usize);
    let (middle, targets) = rest.split_at(n_mids as usize);
    let n_loans = size(rng, loans);
    f.n_loans = n_loans;
    let loan_ids = some_ids(rng, n_loans, n_loans);

    // Fans: source -> many -> target. The closure stays small, the set of origins does not.
    let mut runs = Vec::new();
    let any = |rng: &mut Rng| if n > 0 { vec![rng.below(n)] } else { vec![] };
    let everywhere = rng.pick(&[0, 30, 90]);
    let points = |rng: &mut Rng| {
        if rng.chance(everywhere) { run_of_points(rng, n) } else { any(rng) }
    };
    for &m in middle {
        if rng.chance(85) {
            let s = if rng.chance(20) && !us.is_empty() { rng.pick(us) } else { rng.pick(sources) };
            runs.push((s, m, points(rng)));
        }
        if rng.chance(85) {
            let t = if rng.chance(40) && !us.is_empty() { rng.pick(us) } else { rng.pick(targets) };
            runs.push((m, t, points(rng)));
        }
    }
    for &s in sources {
        if rng.chance(60) {
            runs.push((s, rng.pick(targets), points(rng)));
        }
        if rng.chance(30) && !us.is_empty() {
            runs.push((s, rng.pick(us), points(rng)));
        }
    }
    let mut pairs = Vec::new();
    for &u in us {
        for _ in 0..rng.weighted(&[5, 4, 1]) {
            let v = rng.pick(us);
            pairs.push((u, v));
            runs.push((u, v, points(rng)));
        }
    }
    add_runs(rng, &mut f, runs);
    let into = if rng.chance(15) { &ids[..] } else { sources };
    add_loans(rng, &mut f, &loan_ids, into);

    // Variables: one per origin that can be live, or few for many origins, or many for one.
    f.n_vars = size(rng, vars);
    let percent = rng.pick(&[15, 50, 85]);
    if mids && rng.chance(70) {
        f.n_vars = f.n_vars.max(n_mids);
        for (v, &m) in middle.iter().enumerate() {
            if rng.chance(80) {
                live_somewhere(rng, &mut f, v as u32, &[m], percent);
            }
        }
    }
    if f.n_vars > 0 {
        for v in 0..f.n_vars {
            if vars && rng.chance(70) || rng.chance(20) {
                let origins: Vec<u32> =
                    (0..rng.weighted(&[1, 6, 2])).map(|_| rng.pick(&ids)).collect();
                live_somewhere(rng, &mut f, v, &origins, percent);
            }
        }
        for &t in targets {
            let v = rng.below(f.n_vars);
            live_somewhere(rng, &mut f, v, &[t], percent);
        }
    }

    // Paths, some of which belong to variables that are dropped.
    f.n_paths = size(rng, paths);
    let mut all = some_ids(rng, f.n_paths, f.n_paths);
    all.retain(|_| rng.chance(85));
    let nested = rng.pick(&[0, 20, 60]);
    for (i, &path) in all.iter().enumerate() {
        if rng.chance(70) {
            path_events(rng, &mut f, path);
        }
        if i > 0 && rng.chance(nested) {
            let parent = if rng.chance(50) { all[i - 1] } else { rng.pick(&all[..i]) };
            f.child_path.push((path, parent));
        }
        if f.n_vars > 0 && rng.chance(60) {
            f.path_is_var.push((path, rng.below(f.n_vars)));
        }
    }
    if n > 0 && f.n_paths > 0 {
        for v in 0..f.n_vars {
            if rng.chance(50) {
                f.var_dropped_at.push((v, rng.below(n)));
                f.drop_of_var_derefs_origin.push((v, rng.pick(&ids)));
            }
        }
    }
    make_universal(rng, &mut f, us, &pairs);
    f
}

/// Around 63, 126 or 189 items in one numbering, each with a small story of its own whose outcome is
/// visible by itself: forgetting any single item changes the answer.
pub fn many(rng: &mut Rng) -> Facts {
    let mut f = Facts::default();
    let count = boundary(rng);
    match rng.weighted(&[1, 1, 1, 1, 1, 1, 1, 3, 2, 1, 1]) {
        0 => many_points(rng, &mut f, count),
        1 => many_moved_paths(rng, &mut f, count),
        2 => many_loans(rng, &mut f, count),
        3 => many_universals(rng, &mut f, count),
        4 => many_used_vars(rng, &mut f, count),
        5 => many_dropped_vars(rng, &mut f, count),
        6 => many_parts(rng, &mut f, count),
        7 => many_live(rng, &mut f, count),
        8 => many_between(rng, &mut f, count),
        9 => many_loan_groups(rng, &mut f),
        _ => many_in_branches(rng, &mut f, count),
    }
    f
}

fn few_points(rng: &mut Rng, f: &mut Facts, max: u32) {
    f.n_points = rng.range(2, max);
    line_cfg(rng, f, &[5, 3, 1]);
}

/// Long code, with all else small.
fn many_points(rng: &mut Rng, f: &mut Facts, count: u32) {
    f.n_points = count;
    line_cfg(rng, f, &[4, 4, 2, 1]);
    f.n_origins = rng.range(2, 5);
    let origins: Vec<u32> = (0..f.n_origins).collect();
    f.n_loans = rng.range(1, 3);
    let loans: Vec<u32> = (0..f.n_loans).collect();
    let runs: Vec<_> = (0..rng.range(1, 4))
        .map(|_| (rng.pick(&origins), rng.pick(&origins), run_of_points(rng, count)))
        .collect();
    let pairs: Vec<(u32, u32)> = runs.iter().map(|r| (r.0, r.1)).collect();
    add_runs(rng, f, runs);
    add_loans(rng, f, &loans, &origins);
    f.n_vars = f.n_origins;
    for &o in &origins {
        live_somewhere(rng, f, o, &[o], 95);
    }
    let us: Vec<u32> = origins.iter().copied().filter(|_| rng.chance(50)).collect();
    make_universal(rng, f, &us, &pairs);
    f.n_paths = rng.range(1, 3);
    for path in 0..f.n_paths {
        path_events(rng, f, path);
    }
}

/// Paths that are assigned, moved and accessed, each by itself.
fn many_moved_paths(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 6);
    f.n_paths = count + rng.pick(&[0, 0, 1, 5]);
    for path in some_ids(rng, count, f.n_paths) {
        path_events(rng, f, path);
    }
    let nested = rng.pick(&[0, 0, 5, 30]);
    for path in 1..f.n_paths {
        if rng.chance(nested) {
            f.child_path.push((path, rng.below(path)));
        }
    }
}

/// Loans in a few live origins.
fn many_loans(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 5);
    f.n_origins = rng.range(1, 4);
    f.n_loans = count;
    f.n_vars = f.n_origins;
    let origins: Vec<u32> = (0..f.n_origins).collect();
    for &o in &origins {
        live_somewhere(rng, f, o, &[o], 80);
    }
    let into: Vec<u32> = origins.iter().copied().filter(|_| rng.chance(70)).collect();
    let loans: Vec<u32> = (0..count).collect();
    add_loans(rng, f, &loans, if into.is_empty() { &origins } else { &into });
    for _ in 0..rng.below(4) {
        f.subset_base.push((rng.pick(&origins), rng.pick(&origins), rng.below(f.n_points)));
    }
}

/// Three or more groups of 63 loans, and about as many points. The checker makes tables that say where
/// loans are invalidated for several groups at once, but here often not for all groups: that depends
/// on the number of rows for each point.
fn many_loan_groups(rng: &mut Rng, f: &mut Facts) {
    f.n_loans = rng.pick(&[2 * W + 1, 3 * W - 1, 3 * W, 3 * W + 1, 4 * W, 4 * W + 1]);
    let groups = f.n_loans.div_ceil(W);
    f.n_points = 2 * f.n_loans / rng.range(1, groups) + rng.below(2);
    line_cfg(rng, f, &[5, 3, 1]);
    let n = f.n_points;
    f.n_origins = rng.range(1, 3);
    f.n_vars = f.n_origins;
    for o in 0..f.n_origins {
        live_somewhere(rng, f, o, &[o], 90);
    }
    for loan in 0..f.n_loans {
        let from = rng.below(n);
        f.loan_issued_at.push((rng.below(f.n_origins), loan, from));
        f.loan_killed_at.push((loan, (from + rng.range(1, 40)).min(n - 1)));
        f.loan_invalidated_at.push(((from + rng.below(30)).min(n - 1), loan));
    }
}

/// Universal origins, each with its own few relations.
fn many_universals(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 4);
    f.n_origins = count + rng.below(4);
    let us = some_ids(rng, count, f.n_origins);
    let percent = rng.pick(&[15, 40, 80]);
    let mut pairs = Vec::new();
    for &u in &us {
        if rng.chance(percent) {
            let pair = (u, rng.pick(&us));
            pairs.push(pair);
            f.subset_base.push((pair.0, pair.1, rng.below(f.n_points)));
        }
    }
    make_universal(rng, f, &us, &pairs);
}

/// A variable and an origin each, and either a loan each or a few for all. The loans are issued at
/// the beginning, so that an error means that the origin is live there.
fn own_loans(rng: &mut Rng, f: &mut Facts, count: u32, loans_each: bool) {
    let n = f.n_points;
    f.n_vars = count;
    f.n_origins = count;
    f.n_loans = if loans_each { count } else { rng.range(1, 3) };
    for i in 0..count {
        let loan = i % f.n_loans;
        f.loan_issued_at.push((i, loan, if rng.chance(80) { 0 } else { rng.below(n) }));
        if f.n_loans == count || i < f.n_loans {
            for p in 0..n {
                if rng.chance(70) {
                    f.loan_invalidated_at.push((p, loan));
                }
            }
        }
    }
}

/// Which of `count` items matter: all of them now and then or, if only few things can show it, only
/// a few, so that each of these is decisive.
fn that_matter(rng: &mut Rng, count: u32, few: bool) -> Vec<bool> {
    if !few {
        return (0..count).map(|_| rng.chance(80)).collect();
    }
    let chosen = rng.range(1, 3);
    let chosen = some_ids(rng, chosen, count);
    (0..count).map(|i| chosen.contains(&i)).collect()
}

fn many_used_vars(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 4);
    let loans_each = rng.chance(50);
    own_loans(rng, f, count, loans_each);
    let matters = that_matter(rng, count, !loans_each);
    let percent = rng.pick(&[15, 30, 80]);
    for v in 0..count {
        f.use_of_var_derefs_origin.push((v, v));
        for p in 0..f.n_points {
            if matters[v as usize] && rng.chance(percent) {
                f.var_used_at.push((v, p));
            }
            if rng.chance(20) {
                f.var_defined_at.push((v, p));
            }
        }
    }
}

/// Every variable is dropped somewhere, and only its own path decides whether that matters.
fn many_dropped_vars(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 4);
    let loans_each = rng.chance(50);
    own_loans(rng, f, count, loans_each);
    let matters = that_matter(rng, count, !loans_each);
    let n = f.n_points;
    f.n_paths = count;
    for (v, path) in some_ids(rng, count, count).into_iter().enumerate() {
        let v = v as u32;
        f.drop_of_var_derefs_origin.push((v, v));
        f.path_is_var.push((path, v));
        f.var_dropped_at.push((v, rng.below(n)));
        if matters[v as usize] {
            f.path_assigned_at_base.push((path, rng.below(n).min(rng.below(n))));
        }
        if rng.chance(30) {
            f.path_moved_at_base.push((path, rng.below(n)));
        }
        if rng.chance(10) {
            f.var_defined_at.push((v, rng.below(n)));
        }
    }
}

/// One or two variables with many parts, few of which are ever initialized.
fn many_parts(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 5);
    let vars = rng.range(1, 2);
    own_loans(rng, f, vars, true);
    let n = f.n_points;
    f.n_paths = count + vars;
    let ids = some_ids(rng, f.n_paths, f.n_paths);
    let (roots, parts) = ids.split_at(vars as usize);
    for (v, &root) in roots.iter().enumerate() {
        f.path_is_var.push((root, v as u32));
        f.drop_of_var_derefs_origin.push((v as u32, v as u32));
        for _ in 0..rng.range(1, 2) {
            f.var_dropped_at.push((v as u32, rng.below(n)));
        }
        if rng.chance(50) {
            f.path_moved_at_base.push((root, 0));
        }
    }
    let deep = rng.chance(30);
    for (i, &part) in parts.iter().enumerate() {
        let parent = if deep && i > 0 { rng.pick(&parts[..i]) } else { rng.pick(roots) };
        f.child_path.push((part, parent));
    }
    for _ in 0..rng.range(1, 3) {
        f.path_assigned_at_base.push((near_an_edge(rng, parts), rng.below(n)));
    }
    for _ in 0..rng.below(3) {
        f.path_moved_at_base.push((rng.pick(parts), rng.below(n)));
    }
}

/// Many origins live at the same time: every one needs a slot of its own.
fn many_live(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 3);
    let n = f.n_points;
    f.n_origins = count;
    f.n_vars = count;
    f.n_loans = rng.range(1, 3);
    let ids = some_ids(rng, count, count);
    let dead = rng.pick(&[0, 3, 15]);
    for v in 0..count {
        f.use_of_var_derefs_origin.push((v, v));
        for p in 0..n {
            f.var_defined_at.push((v, p));
            if !rng.chance(dead) {
                f.var_used_at.push((v, p));
            }
        }
    }
    // Chains of random length, each begun by a loan or a universal origin.
    let mut us = Vec::new();
    let mut at = 0;
    while at < ids.len() {
        let long = rng.pick(&[1, 2, 3, 3, 5, 12]) as usize;
        let chain = &ids[at..(at + long).min(ids.len())];
        at += long;
        for pair in chain.windows(2) {
            f.subset_base.push((pair[0], pair[1], rng.below(n).min(rng.below(n))));
        }
        match rng.below(4) {
            0 => us.extend([chain[0], *chain.last().unwrap()]),
            1 => {}
            _ => f.loan_issued_at.push((chain[0], rng.below(f.n_loans), rng.below(n))),
        }
    }
    for loan in 0..f.n_loans {
        for p in 0..n {
            if rng.chance(60) {
                f.loan_invalidated_at.push((p, loan));
            }
        }
        if rng.chance(20) {
            f.loan_killed_at.push((loan, rng.below(n)));
        }
    }
    us.sort();
    us.dedup();
    f.known_placeholder_subset.extend(us.windows(2).map(|w| (w[0], w[1])).filter(|_| rng.chance(20)));
    make_universal(rng, f, &us, &[]);
}

/// Many origins that lie between a few sources and targets, live at different times.
fn many_between(rng: &mut Rng, f: &mut Facts, count: u32) {
    few_points(rng, f, 7);
    let n = f.n_points;
    let ends = rng.range(2, 5);
    f.n_origins = count + ends;
    let ids = some_ids(rng, f.n_origins, f.n_origins);
    let (ends, between) = ids.split_at(ends as usize);
    f.n_vars = f.n_origins;
    let dense = rng.pick(&[8, 30]);
    for &m in between {
        let from = rng.below(n);
        for p in from..(from + rng.range(1, 3)).min(n) {
            f.var_used_at.push((m, p));
        }
        f.use_of_var_derefs_origin.push((m, m));
        for p in 0..n {
            f.var_defined_at.push((m, p));
        }
        if rng.chance(dense) {
            f.subset_base.push((rng.pick(ends), m, from));
        }
        if rng.chance(dense) {
            f.subset_base.push((m, rng.pick(ends), (from + rng.below(2)).min(n - 1)));
        }
        if rng.chance(dense) {
            f.subset_base.push((m, rng.pick(between), from));
        }
    }
    f.n_loans = rng.range(0, 2);
    for loan in 0..f.n_loans {
        f.loan_issued_at.push((rng.pick(&ids), loan, rng.below(n)));
        f.loan_invalidated_at.extend((0..n).map(|p| (p, loan)));
    }
    let us: Vec<u32> = ends.iter().copied().filter(|_| rng.chance(80)).collect();
    make_universal(rng, f, &us, &[]);
}

/// Many origins live at the same time, but only a few related to others: they form chains between two
/// universal origins, whose links lie in different branches and meet where the branches join.
fn many_in_branches(rng: &mut Rng, f: &mut Facts, count: u32) {
    let diamonds = rng.range(1, 2);
    for top in (0..diamonds).map(|d| 3 * d) {
        f.cfg_edge.extend([(top, top + 1), (top, top + 2), (top + 1, top + 3), (top + 2, top + 3)]);
    }
    // Every origin lies between the universal ones, but at a point that stands apart.
    let apart = 3 * diamonds + 1;
    f.n_points = apart + 1;
    f.n_origins = count + 2;
    f.n_vars = count;
    let ids = some_ids(rng, f.n_origins, f.n_origins);
    let (ends, between) = ids.split_at(2);
    for (v, &m) in between.iter().enumerate() {
        f.use_of_var_derefs_origin.push((v as u32, m));
        f.var_used_at.extend((0..apart).map(|p| (v as u32, p)));
        f.var_defined_at.extend((0..apart).map(|p| (v as u32, p)));
        f.subset_base.extend([(ends[0], m, apart), (m, ends[1], apart)]);
    }
    for _ in 0..rng.range(1, 3) {
        let mut at = ends[0];
        for link in (0..rng.range(1, 3)).rev() {
            let next = if link == 0 { ends[1] } else { rng.pick(between) };
            let p = 3 * rng.below(diamonds) + rng.pick(&[0, 1, 1, 1, 2, 2, 2, 3]);
            f.subset_base.push((at, next, p));
            at = next;
        }
    }
    make_universal(rng, f, ends, &[]);
}

/// Small functions of the older generators, disturbed.
pub fn mix(rng: &mut Rng) -> Facts {
    match rng.weighted(&[55, 35, 10]) {
        0 => {
            let size = rng.range(1, 6);
            tiny(rng, size)
        }
        1 => {
            let size = rng.range(3, 14);
            raw(rng, size)
        }
        _ => {
            let size = rng.range(1, 8);
            mir(rng, size)
        }
    }
}

// ----- disturbances for all kinds -----

/// Changes that every correct checker must survive: other ids, other orders, repeated rows, unused
/// ids, facts at points outside the control flow, missing relations.
pub fn disturb(rng: &mut Rng, f: &mut Facts) {
    if rng.chance(25) {
        permute(rng, f, Dom::Point);
    }
    for dom in DOMS.into_iter().skip(1) {
        if rng.chance(25) {
            permute(rng, f, dom);
        }
    }
    if rng.chance(12) && f.n_paths > 0 && f.n_paths <= W {
        // More path numbers, most of them unused: the checker then takes its shortcut.
        spread(rng, f, Dom::Path);
    }
    if rng.chance(12) {
        let dom = rng.pick(&DOMS);
        *f.count_mut(dom) += rng.pick(&[1, 2, 70]);
    }
    if rng.chance(12) {
        facts_outside_the_cfg(rng, f);
    }
    if rng.chance(4) {
        let r = rng.below(RELATIONS.len() as u32) as usize;
        f.set_words(r, &[]);
    }
    for r in 0..RELATIONS.len() {
        let arity = RELATIONS[r].1.len();
        let words = f.words(r);
        let mut rows: Vec<&[u32]> = words.chunks_exact(arity).collect();
        if rows.len() < 2 {
            continue;
        }
        if rng.chance(8) {
            for _ in 0..rng.range(1, 3) {
                let row = rng.pick(&rows);
                rows.insert(rng.below(rows.len() as u32 + 1) as usize, row);
            }
        }
        match rng.below(12) {
            0 => rng.shuffle(&mut rows),
            1 => rows.sort(),
            2 => rows.reverse(),
            _ => {}
        }
        let words = rows.concat();
        f.set_words(r, &words);
    }
}

fn permute(rng: &mut Rng, f: &mut Facts, dom: Dom) {
    let mut new_id: Vec<u32> = (0..f.count(dom)).collect();
    rng.shuffle(&mut new_id);
    rename(f, dom, &new_id);
}

/// Spreads the ids of a domain over a larger range.
fn spread(rng: &mut Rng, f: &mut Facts, dom: Dom) {
    let n = f.count(dom).max(boundary(rng));
    let new_id = some_ids(rng, f.count(dom), n);
    rename(f, dom, &new_id);
    *f.count_mut(dom) = n;
}

/// Adds points that no edge mentions, and copies of some rows at these points.
fn facts_outside_the_cfg(rng: &mut Rng, f: &mut Facts) {
    let first = f.n_points;
    f.n_points += rng.range(1, 2);
    for (r, (name, columns)) in RELATIONS.iter().enumerate() {
        let Some(at) = columns.iter().position(|c| *c == Dom::Point) else { continue };
        if *name == "cfg_edge" || !rng.chance(70) {
            continue;
        }
        let words = f.words(r);
        let rows: Vec<&[u32]> = words.chunks_exact(columns.len()).collect();
        if rows.is_empty() {
            continue;
        }
        let mut words = words.clone();
        for _ in 0..rng.range(1, 6) {
            let mut row = rng.pick(&rows).to_vec();
            row[at] = rng.range(first, f.n_points - 1);
            words.extend(row);
        }
        f.set_words(r, &words);
    }
}
