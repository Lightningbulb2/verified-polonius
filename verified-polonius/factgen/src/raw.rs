//! `raw`: random relations with tuned densities. Nothing here tries to look like a Rust function;
//! the aim is every odd shape the input format allows, with errors of each kind common but not
//! universal.

use crate::facts::{Dom, Facts, DOMS, RELATIONS};
use crate::rng::Rng;

pub fn raw(rng: &mut Rng, size: u32) -> Facts {
    let mut f = Facts::default();
    let size = size.max(2);
    f.n_points = match rng.below(100) {
        0 => 0,
        1..=9 => rng.range(1, 3),
        _ => rng.range(2.min(size), size),
    };
    f.n_origins = if rng.chance(2) { 0 } else { rng.range(1, (size / 2).clamp(2, 9)) };
    let real_loans = if rng.chance(4) { 0 } else { rng.range(1, (size / 3).clamp(2, 5)) };
    f.n_loans = real_loans;
    f.n_vars = if rng.chance(5) { 0 } else { rng.range(1, (size / 3).clamp(2, 5)) };
    f.n_paths = if rng.chance(10) { 0 } else { rng.range(1, (size / 2).clamp(2, 7)) };
    let (points, origins) = (f.n_points, f.n_origins);

    control_flow(rng, &mut f);
    let back_targets: Vec<u32> =
        f.cfg_edge.iter().filter(|&&(p, q)| q <= p).map(|&(_, q)| q).collect();

    // Relations over points are empty when there are no points, and so on.
    let some_point = |rng: &mut Rng| rng.below(points);
    let has_points = points > 0;
    let has_origins = origins > 0;

    // --- variables and liveness ---
    if f.n_vars > 0 && has_points {
        let exact = rng.chance(25);
        for v in 0..f.n_vars {
            if exact {
                // Defined everywhere: live exactly at its uses.
                for p in 0..points {
                    f.var_defined_at.push((v, p));
                    if rng.chance(55) {
                        f.var_used_at.push((v, p));
                    }
                }
            } else {
                for _ in 0..rng.weighted(&[2, 4, 3, 1]) {
                    f.var_used_at.push((v, some_point(rng)));
                }
                for _ in 0..rng.weighted(&[4, 4, 2]) {
                    f.var_defined_at.push((v, some_point(rng)));
                }
                if rng.chance(20) {
                    // Used and defined at one point.
                    let p = some_point(rng);
                    f.var_used_at.push((v, p));
                    f.var_defined_at.push((v, p));
                }
            }
            for _ in 0..rng.weighted(&[4, 4, 2]) {
                f.var_dropped_at.push((v, some_point(rng)));
            }
        }
    }
    if f.n_vars > 0 && has_origins {
        for v in 0..f.n_vars {
            for _ in 0..rng.weighted(&[1, 5, 3, 1]) {
                f.use_of_var_derefs_origin.push((v, rng.below(origins)));
            }
            for _ in 0..rng.weighted(&[3, 4, 2]) {
                f.drop_of_var_derefs_origin.push((v, rng.below(origins)));
            }
        }
    }

    // --- move paths ---
    if f.n_paths > 0 {
        for path in 1..f.n_paths {
            // A forest: most paths hang below an earlier one, with a bias for deep chains.
            if rng.chance(65) {
                let parent = if rng.chance(50) { path - 1 } else { rng.below(path) };
                f.child_path.push((path, parent));
            }
        }
        if rng.chance(12) {
            // A second parent, a cycle, or a path below itself.
            f.child_path.push((rng.below(f.n_paths), rng.below(f.n_paths)));
        }
        for path in 0..f.n_paths {
            let is_root = !f.child_path.iter().any(|&(child, _)| child == path);
            if f.n_vars > 0 && rng.chance(if is_root { 85 } else { 5 }) {
                let v = if path < f.n_vars { path } else { rng.below(f.n_vars) };
                f.path_is_var.push((path, v));
            }
        }
        if has_points {
            let moves = rng.weighted(&[2, 4, 3, 2, 1]);
            for _ in 0..moves {
                f.path_moved_at_base.push((rng.below(f.n_paths), some_point(rng)));
            }
            for _ in 0..rng.weighted(&[2, 4, 4, 2, 1]) {
                f.path_assigned_at_base.push((rng.below(f.n_paths), some_point(rng)));
            }
            for _ in 0..rng.weighted(&[2, 5, 3, 1]) {
                f.path_accessed_at_base.push((rng.below(f.n_paths), some_point(rng)));
            }
            if moves > 0 && rng.chance(20) {
                // Moved and assigned at one point.
                let at = rng.pick(&f.path_moved_at_base);
                f.path_assigned_at_base.push(at);
            }
        }
    }

    // --- subsets ---
    if has_origins && has_points {
        let count = rng.pick(&[0, 1, points / 2, points, points, 2 * points]);
        for _ in 0..count {
            let (a, b) = (rng.below(origins), rng.below(origins));
            f.subset_base.push((a, b, some_point(rng)));
        }
        if rng.chance(20) {
            // A cycle at one point.
            let (a, b, p) = (rng.below(origins), rng.below(origins), some_point(rng));
            f.subset_base.push((a, b, p));
            f.subset_base.push((b, a, p));
        }
        if rng.chance(20) {
            // Reflexive.
            let a = rng.below(origins);
            f.subset_base.push((a, a, some_point(rng)));
        }
        if rng.chance(12) {
            // Holds at all points, like the constraints of a signature.
            let (a, b) = (rng.below(origins), rng.below(origins));
            for p in 0..points {
                f.subset_base.push((a, b, p));
            }
        }
    }

    // --- universal regions ---
    if has_origins {
        let percent = rng.pick(&[0, 20, 45, 80]);
        for o in 0..origins {
            if rng.chance(percent) {
                f.universal_region.push(o);
            }
        }
        for _ in 0..rng.weighted(&[5, 3, 2, 1]) {
            // Usually between universal regions, sometimes between any two origins.
            let some = |rng: &mut Rng, f: &Facts| {
                if f.universal_region.is_empty() || rng.chance(15) {
                    rng.below(origins)
                } else {
                    rng.pick(&f.universal_region)
                }
            };
            let pair = (some(rng, &f), some(rng, &f));
            f.known_placeholder_subset.push(pair);
            if rng.chance(10) {
                f.known_placeholder_subset.push((pair.1, pair.0));
            }
        }
    }

    // --- loans ---
    if real_loans > 0 && has_points && has_origins {
        for loan in 0..real_loans {
            // Never, once, or several times and in several origins.
            for _ in 0..rng.weighted(&[1, 6, 2, 1]) {
                let origin = if !f.universal_region.is_empty() && rng.chance(12) {
                    rng.pick(&f.universal_region)
                } else {
                    rng.below(origins)
                };
                // Earlier points reach more of the function.
                let point = some_point(rng).min(some_point(rng));
                f.loan_issued_at.push((origin, loan, point));
                if rng.chance(12) {
                    f.loan_killed_at.push((loan, point));
                }
            }
        }
    }
    if real_loans > 0 && has_points {
        for _ in 0..rng.weighted(&[4, 3, 2, 1]) {
            f.loan_killed_at.push((rng.below(real_loans), some_point(rng)));
        }
        if !back_targets.is_empty() && rng.chance(25) {
            f.loan_killed_at.push((rng.below(real_loans), rng.pick(&back_targets)));
        }
        if rng.chance(15) {
            let loan = rng.below(real_loans);
            for p in 0..points {
                f.loan_invalidated_at.push((p, loan));
            }
        }
        for _ in 0..rng.range(0, points / 2 + 1) {
            f.loan_invalidated_at.push((some_point(rng), rng.below(real_loans)));
        }
    }

    // --- placeholder loans ---
    // Like rustc: one loan of its own per universal region, numbered after the real loans.
    // One instance in three deviates from that.
    let regular = rng.chance(66);
    for i in 0..f.universal_region.len() {
        let u = f.universal_region[i];
        if regular || rng.chance(60) {
            let loan = if !regular && f.n_loans > 0 && rng.chance(25) {
                rng.below(f.n_loans)
            } else {
                f.n_loans += 1;
                f.n_loans - 1
            };
            f.placeholder.push((u, loan));
        }
    }
    if !regular && has_origins && f.n_loans > 0 && rng.chance(15) {
        f.placeholder.push((rng.below(origins), rng.below(f.n_loans)));
    }

    // --- noise ---
    if rng.chance(35) {
        duplicate_some(rng, &mut f);
    }
    if rng.chance(50) {
        shuffle_all(rng, &mut f);
    }
    if rng.chance(8) {
        spread_ids(rng, &mut f);
    }
    f
}

fn control_flow(rng: &mut Rng, f: &mut Facts) {
    let n = f.n_points;
    if n == 0 {
        return;
    }
    match rng.weighted(&[70, 22, 8]) {
        0 => {
            // A line with extra edges. A break in the line leaves a part unreachable.
            let whole = rng.chance(75);
            for p in 1..n {
                if whole || rng.chance(80) {
                    f.cfg_edge.push((p - 1, p));
                }
            }
            for _ in 0..rng.weighted(&[3, 3, 2, 1]) {
                f.cfg_edge.push((rng.below(n), rng.below(n)));
            }
        }
        1 => {
            // Any graph.
            for _ in 0..rng.range(1, 2 * n) {
                f.cfg_edge.push((rng.below(n), rng.below(n)));
            }
        }
        _ => {
            // Very few edges: many points are in no edge at all.
            for _ in 0..rng.range(0, 2) {
                f.cfg_edge.push((rng.below(n), rng.below(n)));
            }
        }
    }
    if rng.chance(12) {
        let p = rng.below(n);
        f.cfg_edge.push((p, p));
    }
    if rng.chance(20) {
        // Cut one point out of the graph; other relations will still mention it.
        let gone = rng.below(n);
        f.cfg_edge.retain(|&(p, q)| p != gone && q != gone);
    }
}

fn duplicate_some(rng: &mut Rng, f: &mut Facts) {
    for r in 0..RELATIONS.len() {
        if rng.chance(30) {
            let arity = RELATIONS[r].1.len();
            let mut words = f.words(r);
            let rows = words.len() / arity;
            if rows > 0 {
                for _ in 0..rng.range(1, 3) {
                    let row = rng.below(rows as u32) as usize;
                    words.extend_from_within(arity * row..arity * (row + 1));
                }
                f.set_words(r, &words);
            }
        }
    }
}

fn shuffle_all(rng: &mut Rng, f: &mut Facts) {
    for r in 0..RELATIONS.len() {
        let arity = RELATIONS[r].1.len();
        let words = f.words(r);
        let mut rows: Vec<&[u32]> = words.chunks_exact(arity).collect();
        rng.shuffle(&mut rows);
        let words: Vec<u32> = rows.concat();
        f.set_words(r, &words);
    }
}

/// Renames the ids of one or two id spaces, in order but with gaps, and raises the counts.
fn spread_ids(rng: &mut Rng, f: &mut Facts) {
    for _ in 0..rng.range(1, 2) {
        let dom = rng.pick(&DOMS);
        let mut next = 0;
        let new_id: Vec<u32> = (0..f.count(dom))
            .map(|_| {
                next += rng.range(1, 9);
                next - 1
            })
            .collect();
        rename(f, dom, &new_id);
        *f.count_mut(dom) = next + rng.below(5);
    }
}

/// Applies `new_id` to every column of the given id space. Ids beyond its end stay as they are.
pub fn rename(f: &mut Facts, dom: Dom, new_id: &[u32]) {
    for (r, (_, columns)) in RELATIONS.iter().enumerate() {
        if columns.contains(&dom) {
            let mut words = f.words(r);
            for (i, word) in words.iter_mut().enumerate() {
                if columns[i % columns.len()] == dom {
                    *word = new_id.get(*word as usize).copied().unwrap_or(*word);
                }
            }
            f.set_words(r, &words);
        }
    }
}
