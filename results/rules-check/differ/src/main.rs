mod hand;
mod inst;
mod lean;
mod official;

use inst::{gen, Inst, Rng};
use lean::{Body, Spec, Table};
use polonius_engine::Algorithm;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

pub type S2 = BTreeSet<(u32, u32)>;
pub type S3 = BTreeSet<(u32, u32, u32)>;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Full {
    /// (loan, point), (origin1, origin2, point), (path, point)
    pub loan_error: S2,
    pub subset_error: S3,
    pub move_error: S2,
    /// intermediate relations, columns as in the names of the official maps
    pub path_init: S2,
    pub path_uninit: S2,
    pub var_init: S2,
    pub var_live: S2,
    pub var_drop_live: S2,
    pub origin_live: S2,
    pub subset: S3,
    pub contains: S3,
    pub loan_live: S2,
}
impl Full {
    fn errors_eq(&self, o: &Full) -> bool {
        self.loan_error == o.loan_error && self.subset_error == o.subset_error && self.move_error == o.move_error
    }
    /// The engine never keeps `subset` tuples with equal origins; the rules do.
    fn without_reflexive(mut self) -> Full {
        self.subset.retain(|t| t.0 != t.1);
        self
    }
}

/// The table exactly as it lies in memory.
fn bytes<R>(v: &[R]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}

fn inputs(i: &Inst) -> (Vec<Table>, usize) {
    let d = [i.n_points, i.n_origins, i.n_loans, i.n_vars, i.n_paths].into_iter().max().unwrap() as usize;
    let r = lean::relation;
    // in the order of the fields of `Facts`
    let t = vec![
        r(bytes(&i.loan_issued_at), 3, d),
        r(bytes(&i.universal_region), 1, d),
        r(bytes(&i.cfg_edge), 2, d),
        r(bytes(&i.loan_killed_at), 2, d),
        r(bytes(&i.subset_base), 3, d),
        r(bytes(&i.loan_invalidated_at), 2, d),
        r(bytes(&i.var_used_at), 2, d),
        r(bytes(&i.var_defined_at), 2, d),
        r(bytes(&i.var_dropped_at), 2, d),
        r(bytes(&i.use_of_var_derefs_origin), 2, d),
        r(bytes(&i.drop_of_var_derefs_origin), 2, d),
        r(bytes(&i.child_path), 2, d),
        r(bytes(&i.path_is_var), 2, d),
        r(bytes(&i.path_assigned_at_base), 2, d),
        r(bytes(&i.path_moved_at_base), 2, d),
        r(bytes(&i.path_accessed_at_base), 2, d),
        r(bytes(&i.known_placeholder_subset), 2, d),
        r(bytes(&i.placeholder), 2, d),
    ];
    (t, d)
}
const ORDER: [&str; 18] = ["loan_issued_at", "universal_region", "cfg_edge", "loan_killed_at", "subset_base",
    "loan_invalidated_at", "var_used_at", "var_defined_at", "var_dropped_at", "use_of_var_derefs_origin",
    "drop_of_var_derefs_origin", "child_path", "path_is_var", "path_assigned_at_base", "path_moved_at_base",
    "path_accessed_at_base", "known_placeholder_subset", "placeholder"];

fn from_spec(s: &Spec, i: &Inst, fired: &mut Vec<Vec<bool>>) -> Full {
    let (t, d) = inputs(i);
    let tabs = lean::eval(s, t, d, fired);
    let get = |n: &str| &tabs[18 + s.preds.iter().position(|p| p.name == n).unwrap()];
    let s2 = |n: &str| -> S2 { get(n).rows().iter().map(|r| (r[0], r[1])).collect() };
    let s3 = |n: &str| -> S3 { get(n).rows().iter().map(|r| (r[0], r[1], r[2])).collect() };
    Full {
        loan_error: s2("LoanError"),
        subset_error: s3("SubsetError"),
        move_error: s2("MoveError"),
        path_init: s2("PathMaybeInitializedOnExit"),
        path_uninit: s2("PathMaybeUninitializedOnExit"),
        var_init: s2("VarMaybePartlyInitializedOnExit"),
        var_live: s2("VarLiveOnEntry"),
        var_drop_live: s2("VarDropLiveOnEntry"),
        origin_live: s2("OriginLiveOnEntry"),
        subset: s3("Subset"),
        contains: s3("OriginContainsLoanOnEntry"),
        loan_live: s2("LoanLiveAt"),
    }
}

type Stats = BTreeMap<String, u64>;
fn add(s: &mut Stats, k: impl Into<String>, n: u64) {
    *s.entry(k.into()).or_default() += n;
}

fn parallel<R: Send>(n: usize, jobs: usize, f: impl Fn(usize, &mut Stats) -> Vec<R> + Sync) -> (Vec<R>, Stats) {
    let next = AtomicUsize::new(0);
    let all = Mutex::new((vec![], Stats::new()));
    std::thread::scope(|sc| {
        for _ in 0..jobs {
            sc.spawn(|| {
                let (mut mine, mut st) = (vec![], Stats::new());
                loop {
                    let a = next.fetch_add(256, Relaxed);
                    if a >= n {
                        break;
                    }
                    for k in a..(a + 256).min(n) {
                        mine.extend(f(k, &mut st));
                    }
                }
                let mut g = all.lock().unwrap();
                g.0.extend(mine);
                for (k, v) in st {
                    add(&mut g.1, k, v);
                }
            });
        }
    });
    all.into_inner().unwrap()
}

fn instance(seed: u64, k: usize) -> Inst {
    let mut r = Rng(seed.wrapping_mul(0x1000_0000_01B3) ^ (k as u64).wrapping_mul(0xD6E8_FEB8_6659_FD93));
    r.next();
    gen(&mut r)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let spec = Spec::read(&a[1]);
    let names: Vec<&str> = spec.rels.iter().map(|r| r.0.as_str()).collect();
    assert_eq!(names, ORDER);
    let num = |i: usize| a[i].parse::<u64>().unwrap();
    match a[2].as_str() {
        "show" => print!("{}", spec.show()),
        "diff" => diff(&spec, num(3), num(4) as usize, num(5) as usize),
        "mutants" => mutants(&spec, num(3), num(4) as usize, num(5) as usize),
        "variants" => variants(num(3), num(4) as usize, num(5) as usize),
        "medium" => medium(num(3), num(4) as usize, num(5) as usize),
        "export" => export(num(3), num(4) as usize, &a[5], instance),
        "export-runs" => export(num(3), num(4) as usize, &a[5], |seed, k| {
            let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (k as u64).wrapping_mul(0xD6E8_FEB8_6659_FD93));
            r.next();
            inst::gen_runs(&mut r)
        }),
        "all" => exhaustive(&spec, &a[3], num(4) as usize),
        c => panic!("{c}?"),
    }
}

fn diff(spec: &Spec, seed: u64, n: usize, jobs: usize) {
    let t0 = std::time::Instant::now();
    let (bad, st) = parallel(n, jobs, |k, st| {
        let i = instance(seed, k);
        let off = official::run(&i, Algorithm::Naive, false);
        let off_dump = official::run(&i, Algorithm::Naive, true);
        let hand = hand::run(&i);
        let mut fired = vec![];
        let lean = from_spec(spec, &i, &mut fired);
        add(st, "~ inputs", 1);
        for (nm, l) in [("loan", off.loan_error.len()), ("subset", off.subset_error.len()), ("move", off.move_error.len())] {
            add(st, format!("inputs with a {nm} error"), (l > 0) as u64);
            add(st, format!("{nm} errors in total"), l as u64);
        }
        add(st, "inputs with all three kinds", (!off.loan_error.is_empty() && !off.subset_error.is_empty() && !off.move_error.is_empty()) as u64);
        add(st, "inputs with no error", (off.loan_error.is_empty() && off.subset_error.is_empty() && off.move_error.is_empty()) as u64);
        add(st, "inputs with a reflexive Subset tuple", lean.subset.iter().any(|t| t.0 == t.1) as u64);
        for (p, f) in spec.preds.iter().zip(&fired) {
            match &p.body {
                Body::Ind(cs) => for (c, &b) in cs.iter().zip(f) {
                    add(st, format!("rule fired: {}.{}", p.name, c.name), b as u64);
                },
                Body::Def { .. } => add(st, format!("rule fired: {}", p.name), f[0] as u64),
            }
        }
        // Three comparisons: errors as rustc sees them, errors with the dump on, and every
        // intermediate relation that the official engine can show.
        let mut bad = vec![];
        if !off.errors_eq(&lean) { bad.push((k, "errors: Spec.lean text / official")); }
        if !off.errors_eq(&hand) { bad.push((k, "errors: hand / official")); }
        if !off_dump.errors_eq(&off) { bad.push((k, "official: dump changes errors")); }
        if hand != lean { bad.push((k, "hand / Spec.lean text")); }
        if lean.without_reflexive() != off_dump { bad.push((k, "intermediate relations: Spec.lean text / official")); }
        bad
    });
    for (k, v) in &st {
        println!("{v:>12}  {k}");
    }
    println!("mismatches: {}   ({:.1?})", bad.len(), t0.elapsed());
    for (k, w) in bad.iter().take(3) {
        println!("--- {w}: seed {seed} instance {k}\n{:#?}", instance(seed, *k));
    }
}

/// Rows of a full table whose bit is set in `bits`; consumes the bits.
fn pick2(bits: &mut u64, a: u32, b: u32, keep: impl Fn(u32, u32) -> bool) -> Vec<(u32, u32)> {
    let mut v = vec![];
    for x in 0..a { for y in 0..b { if keep(x, y) {
        if *bits & 1 == 1 { v.push((x, y)); }
        *bits >>= 1;
    } } }
    v
}
fn pick3(bits: &mut u64, a: u32, b: u32, c: u32, keep: impl Fn(u32, u32, u32) -> bool) -> Vec<(u32, u32, u32)> {
    let mut v = vec![];
    for x in 0..a { for y in 0..b { for z in 0..c { if keep(x, y, z) {
        if *bits & 1 == 1 { v.push((x, y, z)); }
        *bits >>= 1;
    } } } }
    v
}

/// Every input over a tiny domain, one part of the rules at a time.
fn exhaustive(spec: &Spec, what: &str, jobs: usize) {
    let t0 = std::time::Instant::now();
    let any2 = |_: u32, _: u32| true;
    let any3 = |_: u32, _: u32, _: u32| true;
    let base = Inst { n_points: 2, n_origins: 1, n_loans: 1, n_vars: 1, n_paths: 1, ..Default::default() };
    let (bits, make): (u32, Box<dyn Fn(u64) -> Inst + Sync>) = match what {
        // initialization: 2 paths, 2 points, 1 variable
        "init" => (22, Box::new(move |mut b| {
            let b = &mut b;
            Inst {
                n_paths: 2,
                child_path: pick2(b, 2, 2, any2),
                path_assigned_at_base: pick2(b, 2, 2, any2),
                path_moved_at_base: pick2(b, 2, 2, any2),
                path_accessed_at_base: pick2(b, 2, 2, any2),
                cfg_edge: pick2(b, 2, 2, any2),
                path_is_var: pick2(b, 2, 1, any2),
                ..base.clone()
            }
        })),
        // liveness: 1 variable, 1 path, 1 origin, 2 points
        "live" => (17, Box::new(move |mut b| {
            let b = &mut b;
            Inst {
                cfg_edge: pick2(b, 2, 2, any2),
                var_used_at: pick2(b, 1, 2, any2),
                var_defined_at: pick2(b, 1, 2, any2),
                var_dropped_at: pick2(b, 1, 2, any2),
                path_assigned_at_base: pick2(b, 1, 2, any2),
                path_moved_at_base: pick2(b, 1, 2, any2),
                use_of_var_derefs_origin: pick2(b, 1, 1, any2),
                drop_of_var_derefs_origin: pick2(b, 1, 1, any2),
                universal_region: pick2(b, 1, 1, any2).iter().map(|r| r.0).collect(),
                path_is_var: vec![(0, 0)],
                ..base.clone()
            }
        })),
        // drop liveness with a longer way: 3 points on a chain with a possible back edge
        "drop" => (22, Box::new(move |mut b| {
            let b = &mut b;
            Inst {
                n_points: 3,
                var_used_at: pick2(b, 1, 3, any2),
                var_defined_at: pick2(b, 1, 3, any2),
                var_dropped_at: pick2(b, 1, 3, any2),
                path_assigned_at_base: pick2(b, 1, 3, any2),
                path_moved_at_base: pick2(b, 1, 3, any2),
                cfg_edge: pick2(b, 3, 3, |p, q| p != q),
                universal_region: pick2(b, 1, 1, any2).iter().map(|r| r.0).collect(),
                use_of_var_derefs_origin: vec![(0, 0)],
                drop_of_var_derefs_origin: vec![(0, 0)],
                path_is_var: vec![(0, 0)],
                ..base.clone()
            }
        })),
        // loans and subsets along the CFG: 2 origins, 1 loan, 2 points; variable i keeps origin i live
        "loans" => (22, Box::new(move |mut b| {
            let b = &mut b;
            Inst {
                n_origins: 2, n_vars: 2,
                loan_issued_at: pick3(b, 2, 1, 2, any3),
                subset_base: pick3(b, 2, 2, 2, |x, y, _| x != y),
                loan_killed_at: pick2(b, 1, 2, any2),
                cfg_edge: pick2(b, 2, 2, any2),
                universal_region: pick2(b, 2, 1, any2).iter().map(|r| r.0).collect(),
                known_placeholder_subset: pick2(b, 2, 2, |x, y| x != y),
                var_used_at: pick2(b, 2, 2, any2),
                use_of_var_derefs_origin: vec![(0, 0), (1, 1)],
                loan_invalidated_at: vec![(0, 0), (1, 0)],
                ..base.clone()
            }
        })),
        // closures at one point: 3 origins, tuples with equal origins included
        "closure" => (22, Box::new(move |mut b| {
            let b = &mut b;
            Inst {
                n_points: 1, n_origins: 3,
                subset_base: pick3(b, 3, 3, 1, any3),
                known_placeholder_subset: pick2(b, 3, 3, any2),
                universal_region: pick2(b, 3, 1, any2).iter().map(|r| r.0).collect(),
                cfg_edge: pick2(b, 1, 1, any2),
                loan_issued_at: vec![(0, 0, 0)],
                loan_invalidated_at: vec![(0, 0)],
                ..base.clone()
            }
        })),
        w => panic!("{w}?"),
    };
    let (bad, st) = parallel(1usize << bits, jobs, |k, st| {
        let i = make(k as u64);
        let off = official::run(&i, Algorithm::Naive, true);
        let lean = from_spec(spec, &i, &mut vec![]);
        let hand = hand::run(&i);
        for (nm, l) in [("loan", off.loan_error.len()), ("subset", off.subset_error.len()), ("move", off.move_error.len())] {
            add(st, format!("inputs with a {nm} error"), (l > 0) as u64);
        }
        let ok = hand == lean && lean.without_reflexive() == off;
        if ok { vec![] } else { vec![k] }
    });
    println!("{what}: all 2^{bits} = {} inputs, mismatches (errors or any intermediate relation): {}   ({:.1?})",
        1u64 << bits, bad.len(), t0.elapsed());
    for (k, v) in &st { println!("{v:>12}  {k}"); }
    if let Some(k) = bad.first() { println!("{:#?}", make(*k as u64)); }
}

/// Is the reference algorithm the same as what rustc runs by default? Not part of the
/// specification, but it decides what a replacement would change for rustc.
fn variants(seed: u64, n: usize, jobs: usize) {
    for rustc_like in [false, true] {
        let make = |k: usize| {
            let mut i = instance(seed, k);
            if rustc_like {
                // as emitted by rustc: one placeholder loan of its own per universal region,
                // numbered after the real loans; no reflexive known subsets
                i.placeholder = i.universal_region.iter().map(|&o| (o, i.n_loans + o)).collect();
                i.known_placeholder_subset.retain(|r| r.0 != r.1);
                i.n_loans += i.n_origins;
            }
            i
        };
        let differs = |i: &Inst| {
            let naive = official::run(i, Algorithm::Naive, false);
            let opt = official::run(i, Algorithm::DatafrogOpt, false);
            let hyb = official::run(i, Algorithm::Hybrid, false);
            [naive.loan_error != opt.loan_error, naive.subset_error != opt.subset_error, naive.move_error != opt.move_error,
             naive.loan_error != hyb.loan_error, naive.subset_error != hyb.subset_error, naive.move_error != hyb.move_error]
        };
        let (bad, _) = parallel(n, jobs, |k, _| {
            let d = differs(&make(k));
            if d.iter().any(|&x| x) { vec![(k, d)] } else { vec![] }
        });
        println!("placeholder facts {}: {n} inputs", if rustc_like { "as rustc emits them" } else { "random" });
        for (j, nm) in ["DatafrogOpt loan", "DatafrogOpt subset", "DatafrogOpt move", "Hybrid loan", "Hybrid subset", "Hybrid move"].iter().enumerate() {
            let hits: Vec<usize> = bad.iter().filter(|b| b.1[j]).map(|b| b.0).collect();
            println!("  {nm} errors differ from Naive on {} inputs", hits.len());
            if let Some(best) = hits.iter().take(200).map(|&k| shrink(make(k), |i| differs(i)[j])).min_by_key(size) {
                let (a, b) = (official::run(&best, Algorithm::Naive, false),
                    official::run(&best, if j < 3 { Algorithm::DatafrogOpt } else { Algorithm::Hybrid }, false));
                println!("    smallest: {}", show(&best));
                println!("    Naive: loan {:?} subset {:?} move {:?}", a.loan_error, a.subset_error, a.move_error);
                println!("    other: loan {:?} subset {:?} move {:?}", b.loan_error, b.subset_error, b.move_error);
            }
        }
    }
}

macro_rules! fields { ($m:ident) => {
    $m!(loan_issued_at universal_region cfg_edge loan_killed_at subset_base loan_invalidated_at var_used_at
        var_defined_at var_dropped_at use_of_var_derefs_origin drop_of_var_derefs_origin child_path path_is_var
        path_assigned_at_base path_moved_at_base path_accessed_at_base known_placeholder_subset placeholder)
}; }
fn size(i: &Inst) -> usize {
    macro_rules! m { ($($f:ident)*) => { 0 $(+ i.$f.len())* }; }
    fields!(m)
}
fn show(i: &Inst) -> String {
    let mut o = String::new();
    macro_rules! m { ($($f:ident)*) => { $(if !i.$f.is_empty() { o += &format!("{}{:?} ", stringify!($f), i.$f); })* }; }
    fields!(m);
    o
}
fn shrink(mut i: Inst, bad: impl Fn(&Inst) -> bool) -> Inst {
    loop {
        let before = size(&i);
        macro_rules! m { ($($f:ident)*) => { $({
            let mut k = 0;
            while k < i.$f.len() {
                let mut j = i.clone();
                j.$f.remove(k);
                if bad(&j) { i = j } else { k += 1 }
            }
        })* }; }
        fields!(m);
        if size(&i) == before { return i; }
    }
}

/// Inputs and the official answers as a stream of little-endian words, for the Lean program.
fn export(seed: u64, n: usize, path: &str, instance: impl Fn(u64, usize) -> Inst) {
    let mut w: Vec<u32> = vec![n as u32];
    for k in 0..n {
        let i = instance(seed, k);
        w.extend([i.n_points, i.n_origins, i.n_loans, i.n_vars, i.n_paths]);
        macro_rules! t { ($f:ident, $a:expr) => {
            w.push(i.$f.len() as u32);
            let b = bytes(&i.$f);
            assert_eq!(b.len(), 4 * $a * i.$f.len());
            w.extend(b.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())));
        }; }
        t!(loan_issued_at, 3); t!(universal_region, 1); t!(cfg_edge, 2); t!(loan_killed_at, 2);
        t!(subset_base, 3); t!(loan_invalidated_at, 2); t!(var_used_at, 2); t!(var_defined_at, 2);
        t!(var_dropped_at, 2); t!(use_of_var_derefs_origin, 2); t!(drop_of_var_derefs_origin, 2);
        t!(child_path, 2); t!(path_is_var, 2); t!(path_assigned_at_base, 2); t!(path_moved_at_base, 2);
        t!(path_accessed_at_base, 2); t!(known_placeholder_subset, 2); t!(placeholder, 2);
        let o = official::run(&i, Algorithm::Naive, false);
        w.push(o.loan_error.len() as u32);
        w.extend(o.loan_error.iter().flat_map(|r| [r.0, r.1]));
        w.push(o.subset_error.len() as u32);
        w.extend(o.subset_error.iter().flat_map(|r| [r.0, r.1, r.2]));
        w.push(o.move_error.len() as u32);
        w.extend(o.move_error.iter().flat_map(|r| [r.0, r.1]));
    }
    std::fs::write(path, w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>()).unwrap();
}

/// Larger inputs with ids spread over all of u32; official engine against evaluator A.
fn medium(seed: u64, n: usize, jobs: usize) {
    let t0 = std::time::Instant::now();
    let (bad, st) = parallel(n, jobs, |k, st| {
        let mut r = Rng(seed ^ (k as u64).wrapping_mul(0x9E37_79B9_97F4_A7C1));
        let i = inst::gen_medium(&mut r);
        let off = official::run(&i, Algorithm::Naive, true);
        let hand = hand::run(&i).without_reflexive();
        add(st, "~ inputs", 1);
        add(st, "input rows in total", size(&i) as u64);
        for (nm, l) in [("loan", off.loan_error.len()), ("subset", off.subset_error.len()), ("move", off.move_error.len())] {
            add(st, format!("inputs with a {nm} error"), (l > 0) as u64);
            add(st, format!("{nm} errors in total"), l as u64);
        }
        let big = [off.subset.len(), off.contains.len(), off.path_uninit.len(), off.origin_live.len()].into_iter().max().unwrap();
        add(st, "inputs with a derived relation of over 1000 tuples", (big > 1000) as u64);
        if hand == off { vec![] } else { vec![k] }
    });
    for (k, v) in &st { println!("{v:>12}  {k}"); }
    println!("mismatches (errors or any intermediate relation): {}   ({:.1?})", bad.len(), t0.elapsed());
}

/// Dropped rules and dropped alternatives are counted over the whole corpus.
fn whole(m: &lean::Mutant) -> bool {
    m.drops.is_some() || m.what.contains("disjunct dropped")
}

fn mutants(spec: &Spec, seed: u64, n: usize, jobs: usize) {
    let t0 = std::time::Instant::now();
    let (corpus, _) = parallel(n, jobs, |k, _| {
        let i = instance(seed, k);
        let off = official::run(&i, Algorithm::Naive, true);
        vec![(k, i, off)]
    });
    let ms = spec.mutants();
    let next = AtomicUsize::new(0);
    let out = Mutex::new(vec![]);
    std::thread::scope(|sc| {
        for _ in 0..jobs {
            sc.spawn(|| loop {
                let m = next.fetch_add(1, Relaxed);
                if m >= ms.len() {
                    return;
                }
                // Dropped rules are run over the whole corpus, the others until the first
                // difference in the errors.
                let (mut errs, mut inter, mut first) = (0u64, 0u64, None);
                for (k, i, off) in &corpus {
                    let r = from_spec(&ms[m].spec, i, &mut vec![]).without_reflexive();
                    if !r.errors_eq(off) {
                        errs += 1;
                        first.get_or_insert(*k);
                        if !whole(&ms[m]) {
                            break;
                        }
                    } else if r != *off {
                        inter += 1;
                    }
                }
                out.lock().unwrap().push((m, errs, inter, first));
            });
        }
    });
    let mut out = out.into_inner().unwrap();
    out.sort();
    let killed = out.iter().filter(|o| o.1 > 0).count();
    println!("{} mutants of the rules, corpus of {n} inputs ({:.1?})", ms.len(), t0.elapsed());
    println!("{killed} change an error on some input, {} do not", ms.len() - killed);
    println!("\nrule dropped -> number of inputs (of {n}) on which some error changes:");
    for o in &out {
        if whole(&ms[o.0]) {
            println!("{:>9}  {}", o.1, ms[o.0].what);
        }
    }
    println!("\nmutants that never change an error (in brackets: inputs on which an intermediate relation changes):");
    for o in &out {
        if o.1 == 0 {
            println!("  [{}] {}", o.2, ms[o.0].what);
        }
    }
    if std::env::var("VERBOSE").is_ok() {
        println!("\nall:");
        for o in &out {
            println!("  {:?} {}", o.3, ms[o.0].what);
        }
    }
}
