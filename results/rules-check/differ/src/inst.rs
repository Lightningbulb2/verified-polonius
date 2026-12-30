//! A tiny random input. Rows are kept as raw words in storage order: the same rows go to the
//! official engine (as typed tuples) and to the evaluators (as bytes).

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u32) -> u32 {
        ((self.next() >> 32) * n as u64 >> 32) as u32
    }
    pub fn chance(&mut self, pct: u32) -> bool {
        self.below(100) < pct
    }
}

#[derive(Clone, Debug, Default)]
pub struct Inst {
    pub n_points: u32,
    pub n_origins: u32,
    pub n_loans: u32,
    pub n_vars: u32,
    pub n_paths: u32,
    pub loan_issued_at: Vec<(u32, u32, u32)>,
    pub universal_region: Vec<u32>,
    pub cfg_edge: Vec<(u32, u32)>,
    pub loan_killed_at: Vec<(u32, u32)>,
    pub subset_base: Vec<(u32, u32, u32)>,
    pub loan_invalidated_at: Vec<(u32, u32)>,
    pub var_used_at: Vec<(u32, u32)>,
    pub var_defined_at: Vec<(u32, u32)>,
    pub var_dropped_at: Vec<(u32, u32)>,
    pub use_of_var_derefs_origin: Vec<(u32, u32)>,
    pub drop_of_var_derefs_origin: Vec<(u32, u32)>,
    pub child_path: Vec<(u32, u32)>,
    pub path_is_var: Vec<(u32, u32)>,
    pub path_assigned_at_base: Vec<(u32, u32)>,
    pub path_moved_at_base: Vec<(u32, u32)>,
    pub path_accessed_at_base: Vec<(u32, u32)>,
    pub known_placeholder_subset: Vec<(u32, u32)>,
    pub placeholder: Vec<(u32, u32)>,
}

/// Number of rows: often few, sometimes none, sometimes many.
fn count(r: &mut Rng, typical: u32) -> u32 {
    match r.below(20) {
        0..=2 => 0,
        3..=12 => 1 + r.below(typical.max(1)),
        13..=17 => 1 + r.below(2 * typical.max(1)),
        _ => r.below(5 * typical.max(1)),
    }
}
fn rows2(r: &mut Rng, typical: u32, a: u32, b: u32) -> Vec<(u32, u32)> {
    (0..count(r, typical)).map(|_| (r.below(a), r.below(b))).collect()
}
fn rows3(r: &mut Rng, typical: u32, a: u32, b: u32, c: u32) -> Vec<(u32, u32, u32)> {
    (0..count(r, typical)).map(|_| (r.below(a), r.below(b), r.below(c))).collect()
}

pub fn gen(r: &mut Rng) -> Inst {
    let np = 1 + r.below(6);
    let no = 1 + r.below(5);
    let nl = 1 + r.below(3);
    let nv = 1 + r.below(4);
    let nm = 1 + r.below(5);
    // CFG: plain random edges, or a (shuffled) chain with a few extra edges.
    let mut perm: Vec<u32> = (0..np).collect();
    if r.chance(50) {
        for i in (1..np as usize).rev() {
            perm.swap(i, r.below(i as u32 + 1) as usize);
        }
    }
    let mut cfg_edge = vec![];
    if r.chance(70) {
        for w in perm.windows(2) {
            if r.chance(93) {
                cfg_edge.push((w[0], w[1]));
            }
        }
        for _ in 0..r.below(3) {
            cfg_edge.push((r.below(np), r.below(np)));
        }
    } else {
        cfg_edge = rows2(r, np, np, np);
    }
    Inst {
        n_points: np,
        n_origins: no,
        n_loans: nl,
        n_vars: nv,
        n_paths: nm,
        loan_issued_at: rows3(r, 2, no, nl, np),
        universal_region: (0..count(r, 2)).map(|_| r.below(no)).collect(),
        cfg_edge,
        loan_killed_at: rows2(r, 1, nl, np),
        subset_base: rows3(r, 3, no, no, np),
        loan_invalidated_at: rows2(r, 3, np, nl),
        var_used_at: rows2(r, 2, nv, np),
        var_defined_at: rows2(r, 2, nv, np),
        var_dropped_at: rows2(r, 2, nv, np),
        use_of_var_derefs_origin: rows2(r, 3, nv, no),
        drop_of_var_derefs_origin: rows2(r, 3, nv, no),
        child_path: rows2(r, 2, nm, nm),
        path_is_var: rows2(r, 3, nm, nv),
        path_assigned_at_base: rows2(r, 2, nm, np),
        path_moved_at_base: rows2(r, 2, nm, np),
        path_accessed_at_base: rows2(r, 2, nm, np),
        known_placeholder_subset: rows2(r, 1, no, no),
        placeholder: rows2(r, 1, no, nl),
    }
}

/// Some tens of points and origins; every kind of id is renamed injectively into all of u32.
pub fn gen_medium(r: &mut Rng) -> Inst {
    let np = 10 + r.below(30);
    let (no, nl, nv, nm) = (4 + r.below(9), 2 + r.below(6), 3 + r.below(8), 4 + r.below(12));
    let mut names = |n: u32| -> Vec<u32> {
        let mut v = vec![];
        while v.len() < n as usize {
            let x = match r.below(3) { 0 => r.next() as u32, 1 => u32::MAX - r.below(1000), _ => r.below(1000) };
            if !v.contains(&x) { v.push(x); }
        }
        v
    };
    let (p, o, l, v, m) = (names(np), names(no), names(nl), names(nv), names(nm));
    let mut cfg_edge: Vec<(u32, u32)> = vec![];
    for i in 1..np {
        if r.chance(95) { cfg_edge.push((i - 1, i)); }
        if r.chance(12) { cfg_edge.push((r.below(np), r.below(np))); }
    }
    let t = 1 + r.below(3);
    let i = Inst {
        n_points: np, n_origins: no, n_loans: nl, n_vars: nv, n_paths: nm,
        loan_issued_at: rows3(r, nl, no, nl, np),
        universal_region: (0..r.below(4)).map(|_| r.below(no)).collect(),
        cfg_edge,
        loan_killed_at: rows2(r, 3, nl, np),
        subset_base: rows3(r, t * no, no, no, np),
        loan_invalidated_at: rows2(r, np / 2, np, nl),
        var_used_at: rows2(r, t * nv, nv, np),
        var_defined_at: rows2(r, t * nv, nv, np),
        var_dropped_at: rows2(r, t * nv, nv, np),
        use_of_var_derefs_origin: rows2(r, no, nv, no),
        drop_of_var_derefs_origin: rows2(r, no, nv, no),
        child_path: rows2(r, nm / 2, nm, nm),
        path_is_var: rows2(r, nm / 2, nm, nv),
        path_assigned_at_base: rows2(r, t * nm, nm, np),
        path_moved_at_base: rows2(r, t * nm, nm, np),
        path_accessed_at_base: rows2(r, t * nm, nm, np),
        known_placeholder_subset: rows2(r, 2, no, no),
        placeholder: vec![],
    };
    let two = |rows: &[(u32, u32)], a: &[u32], b: &[u32]| -> Vec<(u32, u32)> {
        rows.iter().map(|r| (a[r.0 as usize], b[r.1 as usize])).collect()
    };
    let three = |rows: &[(u32, u32, u32)], a: &[u32], b: &[u32], c: &[u32]| -> Vec<(u32, u32, u32)> {
        rows.iter().map(|r| (a[r.0 as usize], b[r.1 as usize], c[r.2 as usize])).collect()
    };
    Inst {
        loan_issued_at: three(&i.loan_issued_at, &o, &l, &p),
        universal_region: i.universal_region.iter().map(|&x| o[x as usize]).collect(),
        cfg_edge: two(&i.cfg_edge, &p, &p),
        loan_killed_at: two(&i.loan_killed_at, &l, &p),
        subset_base: three(&i.subset_base, &o, &o, &p),
        loan_invalidated_at: two(&i.loan_invalidated_at, &p, &l),
        var_used_at: two(&i.var_used_at, &v, &p),
        var_defined_at: two(&i.var_defined_at, &v, &p),
        var_dropped_at: two(&i.var_dropped_at, &v, &p),
        use_of_var_derefs_origin: two(&i.use_of_var_derefs_origin, &v, &o),
        drop_of_var_derefs_origin: two(&i.drop_of_var_derefs_origin, &v, &o),
        child_path: two(&i.child_path, &m, &m),
        path_is_var: two(&i.path_is_var, &m, &v),
        path_assigned_at_base: two(&i.path_assigned_at_base, &m, &p),
        path_moved_at_base: two(&i.path_moved_at_base, &m, &p),
        path_accessed_at_base: two(&i.path_accessed_at_base, &m, &p),
        known_placeholder_subset: two(&i.known_placeholder_subset, &o, &o),
        ..i
    }
}

/// Like `gen`, but `subset_base` consists of runs `(a, b, 0), (a, b, 1), ..` as rustc writes them
/// for constraints that hold everywhere, some with a flaw. Up to 12 points.
pub fn gen_runs(r: &mut Rng) -> Inst {
    let mut i = gen(r);
    let old = i.n_points;
    i.n_points = (old + r.below(7)).max(1);
    let n = i.n_points;
    for p in old..n {
        i.cfg_edge.push((p - 1, p));
    }
    let mut rows = vec![];
    for _ in 0..1 + r.below(4) {
        let (a, b) = (r.below(i.n_origins), r.below(i.n_origins));
        for _ in 0..1 + r.below(100) / 80 {
            let mut run: Vec<_> = (0..n).map(|p| (a, b, p)).collect();
            let at = r.below(n) as usize;
            match r.below(12) {
                0 => { run.remove(at); }
                1 => { run.remove(0); }
                2 => { run.pop(); }
                3 => { let x = run[at]; run.insert(at, x); }
                4 => { run.swap(at, r.below(n) as usize); }
                5 => { run[at].2 = r.below(n); }
                6 => { run[at].0 = r.below(i.n_origins); }
                7 => { run[at].1 = r.below(i.n_origins); }
                _ => {}
            }
            rows.extend(run);
        }
        if r.chance(25) {
            rows.push((r.below(i.n_origins), r.below(i.n_origins), r.below(n)));
        }
    }
    i.subset_base = rows;
    if r.chance(50) {
        i.universal_region = (0..i.n_origins).filter(|_| r.chance(60)).collect();
    }
    i
}
