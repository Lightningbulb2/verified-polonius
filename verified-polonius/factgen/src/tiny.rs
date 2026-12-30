//! `tiny`: densely sampled instances over very small domains.
//!
//! Every possible tuple of a relation is included independently, with a density drawn per relation
//! and per instance. With at most 4 points, 3 origins and 2 loans, a few hundred thousand instances
//! visit the interesting small configurations many times over.

use crate::facts::Facts;
use crate::rng::Rng;

/// All tuples over the given ranges, each kept with probability `percent`.
macro_rules! sample {
    ($rng:expr, $percent:expr; $a:expr) => {{
        let percent = $percent;
        let mut out = Vec::new();
        for a in 0..$a { if $rng.chance(percent) { out.push(a); } }
        out
    }};
    ($rng:expr, $percent:expr; $a:expr, $b:expr) => {{
        let percent = $percent;
        let mut out = Vec::new();
        for a in 0..$a { for b in 0..$b { if $rng.chance(percent) { out.push((a, b)); } } }
        out
    }};
    ($rng:expr, $percent:expr; $a:expr, $b:expr, $c:expr) => {{
        let percent = $percent;
        let mut out = Vec::new();
        for a in 0..$a { for b in 0..$b { for c in 0..$c {
            if $rng.chance(percent) { out.push((a, b, c)); }
        } } }
        out
    }};
}


pub fn tiny(rng: &mut Rng, size: u32) -> Facts {
    let max_points = size.max(1);
    let mut f = Facts {
        n_points: if rng.chance(1) { 0 } else { rng.range(1, max_points) },
        n_origins: rng.range(1, 3),
        n_loans: rng.range(1, 2),
        n_vars: rng.range(0, 2),
        n_paths: rng.range(0, 3),
        ..Facts::default()
    };
    let (points, origins, loans) = (f.n_points, f.n_origins, f.n_loans);

    // Control flow: a line, sometimes with holes, plus arbitrary extra edges (self-loops, back
    // edges, unreachable points and points without any edge all happen).
    if rng.chance(75) {
        for p in 1..points {
            if rng.chance(90) {
                f.cfg_edge.push((p - 1, p));
            }
        }
    }
    let extra = rng.pick(&[0, 0, 10, 25, 45]);
    f.cfg_edge.extend(sample!(rng, extra; points, points));

    // Liveness. Either through arbitrary variable facts, or "exactly": origin `o` gets its own
    // variable which is defined at every point, so that it is live exactly where it is used.
    if rng.chance(45) {
        f.n_vars = origins;
        let used = rng.pick(&[35, 60, 85]);
        for v in 0..origins {
            f.use_of_var_derefs_origin.push((v, v));
            for p in 0..points {
                f.var_defined_at.push((v, p));
                if rng.chance(used) {
                    f.var_used_at.push((v, p));
                }
            }
        }
    } else {
        f.var_used_at = sample!(rng, rng.pick(&[5, 15, 35]); f.n_vars, points);
        f.var_defined_at = sample!(rng, rng.pick(&[0, 10, 30]); f.n_vars, points);
        f.use_of_var_derefs_origin = sample!(rng, rng.pick(&[0, 30, 60]); f.n_vars, origins);
    }
    f.var_dropped_at = sample!(rng, rng.pick(&[0, 15, 35]); f.n_vars, points);
    f.drop_of_var_derefs_origin = sample!(rng, rng.pick(&[0, 35, 70]); f.n_vars, origins);

    // Move paths: any graph at all, trees and cycles alike.
    f.child_path = sample!(rng, rng.pick(&[0, 15, 30]); f.n_paths, f.n_paths);
    f.path_is_var = sample!(rng, rng.pick(&[30, 60]); f.n_paths, f.n_vars);
    f.path_assigned_at_base = sample!(rng, rng.pick(&[5, 20, 40]); f.n_paths, points);
    f.path_moved_at_base = sample!(rng, rng.pick(&[10, 25, 45]); f.n_paths, points);
    f.path_accessed_at_base = sample!(rng, rng.pick(&[15, 40, 75]); f.n_paths, points);

    // Loans and subsets.
    f.loan_issued_at = sample!(rng, rng.pick(&[8, 16, 28]); origins, loans, points);
    f.loan_killed_at = sample!(rng, rng.pick(&[0, 0, 12, 30]); loans, points);
    f.loan_invalidated_at = sample!(rng, rng.pick(&[35, 65, 100]); points, loans);
    f.subset_base = sample!(rng, rng.pick(&[0, 6, 12, 20, 32]); origins, origins, points);

    // Universal regions, what is known about them, and their placeholder loans (now and then
    // missing, shared, or belonging to an ordinary origin).
    f.universal_region = sample!(rng, rng.pick(&[0, 30, 65, 100]); origins);
    f.known_placeholder_subset = sample!(rng, rng.pick(&[0, 0, 12, 30]); origins, origins);
    let regular = rng.chance(75);
    for &u in &f.universal_region {
        if regular {
            f.placeholder.push((u, f.n_loans));
            f.n_loans += 1;
        } else if rng.chance(60) {
            f.placeholder.push((u, rng.below(f.n_loans + 1).min(f.n_loans)));
            f.n_loans = f.n_loans.max(f.placeholder.last().unwrap().1 + 1);
        }
    }
    if !regular && rng.chance(20) {
        f.placeholder.push((rng.below(origins), rng.below(f.n_loans)));
    }
    f
}
