//! `vpbench <bundle>`: runs the verified checker and `polonius_engine::Output::compute` on every
//! function, compares the answers and records the times.
//!
//! The checker gets every function twice: with the same `AllFacts` as the official engine
//! (`verified_polonius::check`), and in the compact form that vp-rustc uses (`check_compact`).
//!
//! Our time covers everything a caller pays for: copying the facts, the check, decoding the answer
//! and freeing everything, in the compact form also the facts themselves. The official time is the
//! `compute` call alone; dropping its output is not counted.

use std::collections::BTreeSet;
use std::fs::File;
use std::hint::black_box;
use std::io::{BufWriter, Write};
use std::time::{Duration, Instant};

use polonius_engine::{Algorithm, Output};
use verified_polonius::{check, check_compact, Counts, Errors};
use vph::cli::{csv_field, percentile, Args, OrDie};
use vph::format::{open_bundle, FnFacts};
use vph::results::FnResult;

const USAGE: &str = "usage: vpbench <bundle> [options]

  --algo A       what to compare with: naive, opt or hybrid (default; what rustc uses)
  --repeat K     calls per function and engine; the fastest counts (default 1: every function is
                 checked once, with cold caches, as in a compiler)
  --budget-s B   stop repeating the official engine on a function after B seconds (default 5)
  --only I,J,..  only these functions
  --except I,J,..  not these functions
  --skip I,J,..  do not run the official engine on these functions (it cannot be interrupted)
  --part I/N     only every N-th function, starting with number I (to share the work)
  --times FILE   write a CSV: index,name,points,tuples,ours_ns,official_ns,compact_tuples,compact_ns
  --ours-only    do not run the official engine
  --threads N    check the bundle on N threads at once and compare the answers (no timing)";

/// Our answer in the canonical order of `FnResult`.
fn sorted(e: &Errors) -> FnResult {
    fn unique<T: Ord>(rows: impl Iterator<Item = T>) -> Vec<T> {
        rows.collect::<BTreeSet<T>>().into_iter().collect()
    }
    FnResult {
        errors: unique(e.loan.iter().map(|&(loan, point)| (point, loan))),
        subset_errors: unique(e.subset.iter().map(|&(o1, o2, point)| (point, o1, o2))),
        move_errors: unique(e.moves.iter().map(|&(path, point)| (point, path))),
    }
}

/// The fastest of up to `repeat` runs, and the first answer. Making the input is not counted.
fn fastest<I, T>(
    repeat: u32,
    budget: Duration,
    input: impl Fn() -> I,
    run: impl Fn(I) -> T,
) -> (Duration, T) {
    let began = Instant::now();
    let time = || {
        let input = black_box(input());
        let start = Instant::now();
        let answer = black_box(run(input));
        (start.elapsed(), answer)
    };
    let (mut best, answer) = time();
    for _ in 1..repeat {
        if began.elapsed() > budget {
            break;
        }
        best = best.min(time().0);
    }
    (best, answer)
}

/// rustc knows these numbers, so finding them is not part of the job.
fn counts(function: &FnFacts) -> Counts {
    let n = function.counts;
    Counts { points: n.points, origins: n.origins, loans: n.loans, vars: n.vars, paths: n.paths }
}

/// Every function, in both forms, on `n` threads at once: the answers must be those of a single thread.
fn threads(bundle: &str, n: usize) {
    let mut all = Vec::new();
    let mut input = open_bundle(bundle).or_die(bundle);
    while let Some(mut function) = input.next_fn().or_die(bundle) {
        function.expand();
        all.push(function.clone());
        function.compact();
        all.push(function);
    }
    let answer = |f: &FnFacts| {
        sorted(&check_compact(f.facts.clone(), f.everywhere.clone(), counts(f)).expect("ids in range"))
    };
    let expected: Vec<FnResult> = all.iter().map(answer).collect();
    std::thread::scope(|scope| {
        for t in 0..n {
            let (all, expected, answer) = (&all, &expected, &answer);
            scope.spawn(move || {
                for i in 0..all.len() {
                    // every thread starts somewhere else
                    let i = (i + t * all.len() / n) % all.len();
                    assert!(answer(&all[i]) == expected[i], "function {i} differs on thread {t}");
                }
            });
        }
    });
    println!("{} functions checked in both forms on {n} threads at once: same answers", all.len() / 2);
}

fn main() {
    let args = Args::from_env(
        USAGE,
        &["--algo", "--repeat", "--budget-s", "--only", "--except", "--skip", "--part", "--times", "--threads"],
        &["--ours-only"],
    );
    let bundle = args.positional.first().ok_or("no bundle given").or_die(USAGE).clone();
    if let Some(n) = args.get("--threads") {
        return threads(&bundle, n.parse().or_die("--threads"));
    }
    let algo = match args.get("--algo").unwrap_or("hybrid") {
        "naive" => Algorithm::Naive,
        "opt" => Algorithm::DatafrogOpt,
        "hybrid" => Algorithm::Hybrid,
        other => vph::cli::die(format!("unknown algorithm {other}")),
    };
    let repeat = args.get_or("--repeat", 1u32).max(1);
    let budget = Duration::from_secs_f64(args.get_or("--budget-s", 5.0));
    let list = |option: &str| -> BTreeSet<usize> {
        let items = args.get(option).unwrap_or("").split(',').filter(|i| !i.is_empty());
        items.map(|i| i.parse().or_die(option)).collect()
    };
    let (only, except, skip) = (list("--only"), list("--except"), list("--skip"));
    let (part, parts) = args.get("--part").map_or((0, 1), |s| {
        let (i, n) = s.split_once('/').ok_or("not I/N").or_die("--part");
        (i.parse::<usize>().or_die("--part"), n.parse::<usize>().or_die("--part").max(1))
    });
    let mut times = args.get("--times").map(|path| BufWriter::new(File::create(path).or_die(path)));
    if let Some(out) = &mut times {
        writeln!(out, "index,name,points,tuples,ours_ns,official_ns,compact_tuples,compact_ns")
            .or_die("--times");
    }

    // Lean's runtime starts at the first call: about 2 ms, once per process.
    let _ = check(&FnFacts::default().facts, Counts::default());

    let (mut a, mut b, mut c) = (Duration::ZERO, Duration::ZERO, Duration::ZERO);
    let (mut functions, mut different) = (0, 0);
    let mut ratios = Vec::new();
    let mut input = open_bundle(&bundle).or_die(&bundle);
    for entry in input.entries().or_die(&bundle) {
        let i = entry.index;
        if i % parts != part || !(only.is_empty() || only.contains(&i)) || except.contains(&i) {
            continue;
        }
        input.seek_to(i, entry.offset).or_die(&bundle);
        let mut function = input.next_fn().or_die(&bundle).expect("an entry has a function");
        functions += 1;
        function.expand();
        let tuples = function.tuples();
        let n = counts(&function);
        let (t, answer) = fastest(repeat, Duration::MAX, || &function.facts, |facts| check(facts, n));
        let answer = sorted(&answer.expect("ids in range"));
        a += t;
        let mut row = String::new();
        if !args.has("--ours-only") && !skip.contains(&i) {
            let (u, output) =
                fastest(repeat, budget, || &function.facts, |facts| Output::compute(facts, algo, false));
            b += u;
            ratios.push(u.as_secs_f64() / t.as_secs_f64());
            if answer != FnResult::from_output(&output) {
                different += 1;
                println!("DIFFERENT: function {i} {}", function.name);
            }
            row = u.as_nanos().to_string();
        }
        function.compact();
        let (v, compact_answer) = fastest(
            repeat,
            Duration::MAX,
            || (function.facts.clone(), function.everywhere.clone()),
            |(facts, everywhere)| check_compact(facts, everywhere, n),
        );
        c += v;
        if sorted(&compact_answer.expect("ids in range")) != answer {
            different += 1;
            println!("DIFFERENT in the compact form: function {i} {}", function.name);
        }
        if let Some(out) = &mut times {
            let (name, points) = (csv_field(&function.name), function.counts.points);
            let (t, v, compact_tuples) = (t.as_nanos(), v.as_nanos(), function.tuples());
            writeln!(out, "{i},{name},{points},{tuples},{t},{row},{compact_tuples},{v}").or_die("--times");
        }
    }
    println!(
        "{functions} functions; verified {:.1} ms, in the compact form {:.1} ms",
        a.as_secs_f64() * 1e3,
        c.as_secs_f64() * 1e3
    );
    if !ratios.is_empty() {
        ratios.sort_by(f64::total_cmp);
        let at = |p| percentile(&ratios, p);
        println!(
            "official {:.1} ms: {:.0}x in total, {:.0}x with the compact form; per function median {:.1}x, \
             slowest 1% below {:.1}x, least {:.2}x",
            b.as_secs_f64() * 1e3,
            b.as_secs_f64() / a.as_secs_f64(),
            b.as_secs_f64() / c.as_secs_f64(),
            at(50.0),
            at(1.0),
            ratios[0],
        );
    }
    println!("{different} answers differ");
}
