//! Evaluator A: `Spec.lean` transcribed by hand, one block per definition, sets and loops only.
//! Nothing is deleted on the way: `Subset` keeps its tuples with equal origins.
use crate::inst::Inst;
use crate::Full;
use std::collections::BTreeSet;

type S2 = BTreeSet<(u32, u32)>;
type S3 = BTreeSet<(u32, u32, u32)>;

fn fix<T: Ord + Clone>(mut rules: impl FnMut(&BTreeSet<T>) -> Vec<T>) -> BTreeSet<T> {
    let mut s = BTreeSet::new();
    loop {
        let new = rules(&s);
        let before = s.len();
        s.extend(new);
        if s.len() == before {
            return s;
        }
    }
}

/// `base` rows, and `R parent x → AncestorPath parent child → R child x`.
fn down(base: &[(u32, u32)], ancestor: &S2) -> S2 {
    fix(|s: &S2| {
        let mut out: Vec<_> = base.to_vec();
        for &(parent, x) in s {
            for &(parent2, child) in ancestor {
                if parent == parent2 {
                    out.push((child, x));
                }
            }
        }
        out
    })
}

pub fn run(f: &Inst) -> Full {
    let ancestor_path = fix(|s: &S2| {
        let mut out = vec![];
        for &(child, parent) in &f.child_path {
            out.push((parent, child));
        }
        for &(parent, child) in s {
            for &(parent2, grandparent) in &f.child_path {
                if parent == parent2 {
                    out.push((grandparent, child));
                }
            }
        }
        out
    });
    let path_moved_at = down(&f.path_moved_at_base, &ancestor_path);
    let path_assigned_at = down(&f.path_assigned_at_base, &ancestor_path);
    let path_accessed_at = down(&f.path_accessed_at_base, &ancestor_path);
    let path_begins_with_var = down(&f.path_is_var, &ancestor_path);

    let flow = |start: &S2, stop: &S2| {
        fix(|s: &S2| {
            let mut out: Vec<_> = start.iter().cloned().collect();
            for &(path, point1) in s {
                for &(from, point2) in &f.cfg_edge {
                    if from == point1 && !stop.contains(&(path, point2)) {
                        out.push((path, point2));
                    }
                }
            }
            out
        })
    };
    let path_init = flow(&path_assigned_at, &path_moved_at);
    let path_uninit = flow(&path_moved_at, &path_assigned_at);

    let mut var_init = S2::new();
    for &(path, point) in &path_init {
        for &(path2, var) in &path_begins_with_var {
            if path == path2 {
                var_init.insert((var, point));
            }
        }
    }
    let mut move_error = S2::new();
    for &(path, source) in &path_uninit {
        for &(from, target) in &f.cfg_edge {
            if from == source && path_accessed_at.contains(&(path, target)) {
                move_error.insert((path, target));
            }
        }
    }

    let mut var_init_entry = S2::new();
    for &(var, point1) in &var_init {
        for &(from, point2) in &f.cfg_edge {
            if from == point1 {
                var_init_entry.insert((var, point2));
            }
        }
    }
    let var_live = fix(|s: &S2| {
        let mut out = f.var_used_at.clone();
        for &(var, point2) in s {
            for &(point1, to) in &f.cfg_edge {
                if to == point2 && !f.var_defined_at.contains(&(var, point1)) {
                    out.push((var, point1));
                }
            }
        }
        out
    });
    let var_drop_live = fix(|s: &S2| {
        let mut out = vec![];
        for &(var, point) in &f.var_dropped_at {
            if var_init_entry.contains(&(var, point)) {
                out.push((var, point));
            }
        }
        for &(var, target) in s {
            for &(source, to) in &f.cfg_edge {
                if to == target
                    && !f.var_defined_at.contains(&(var, source))
                    && var_init.contains(&(var, source))
                {
                    out.push((var, source));
                }
            }
        }
        out
    });
    let mut origin_live = S2::new();
    for &(var, point) in &var_drop_live {
        for &(var2, origin) in &f.drop_of_var_derefs_origin {
            if var == var2 {
                origin_live.insert((origin, point));
            }
        }
    }
    for &(var, point) in &var_live {
        for &(var2, origin) in &f.use_of_var_derefs_origin {
            if var == var2 {
                origin_live.insert((origin, point));
            }
        }
    }
    for &origin in &f.universal_region {
        for &(p, q) in &f.cfg_edge {
            origin_live.insert((origin, p));
            origin_live.insert((origin, q));
        }
    }

    let subset = fix(|s: &S3| {
        let mut out = f.subset_base.clone();
        for &(o1, o2, p) in s {
            for &(o2b, o3, pb) in s {
                if o2 == o2b && p == pb {
                    out.push((o1, o3, p));
                }
            }
            for &(from, p2) in &f.cfg_edge {
                if from == p && origin_live.contains(&(o1, p2)) && origin_live.contains(&(o2, p2)) {
                    out.push((o1, o2, p2));
                }
            }
        }
        out
    });
    let contains = fix(|s: &S3| {
        let mut out = f.loan_issued_at.clone();
        for &(o1, loan, p) in s {
            for &(a, o2, pb) in &subset {
                if a == o1 && pb == p {
                    out.push((o2, loan, p));
                }
            }
            for &(from, p2) in &f.cfg_edge {
                if from == p
                    && !f.loan_killed_at.contains(&(loan, p))
                    && origin_live.contains(&(o1, p2))
                {
                    out.push((o1, loan, p2));
                }
            }
        }
        out
    });
    let mut loan_live = S2::new();
    for &(origin, loan, point) in &contains {
        if origin_live.contains(&(origin, point)) {
            loan_live.insert((loan, point));
        }
    }
    let mut loan_error = S2::new();
    for &(point, loan) in &f.loan_invalidated_at {
        if loan_live.contains(&(loan, point)) {
            loan_error.insert((loan, point));
        }
    }
    let known = fix(|s: &S2| {
        let mut out = f.known_placeholder_subset.clone();
        for &(o1, o2) in s {
            for &(a, o3) in &f.known_placeholder_subset {
                if a == o2 {
                    out.push((o1, o3));
                }
            }
        }
        out
    });
    let mut subset_error = S3::new();
    for &(o1, o2, p) in &subset {
        if f.universal_region.contains(&o1)
            && f.universal_region.contains(&o2)
            && !known.contains(&(o1, o2))
            && o1 != o2
        {
            subset_error.insert((o1, o2, p));
        }
    }

    Full {
        loan_error, subset_error, move_error, path_init, path_uninit, var_init, var_live,
        var_drop_live, origin_live, subset, contains, loan_live,
    }
}
