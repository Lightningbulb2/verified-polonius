//! Compares the official algorithms and the oracle with each other.
//!
//!   selfcheck run <kind> [--seed N] [--start I] [--count K] [--size S] [--threads T]
//!   selfcheck file <bundle.vpb | facts.txt> [max number of tuples]
//!   selfcheck scenarios
//!   selfcheck mutants [seed] [kind]...
//!   selfcheck bundle -o OUT.vpb [--gaps GAPS.vpb] <kind:seed:start:count:size | facts.txt>...

use factgen::compare::{compare, Comparison};
use factgen::facts::{self, Facts};
use factgen::mir::facts_of;
use factgen::mutants::{self, Mutant, EQUIVALENT, MUTANTS};
use factgen::oracle::Answer;
use factgen::{instance, oracle, results, shrink, KINDS};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::time::Instant;

/// The default, and the most that `--threads` accepts.
const THREADS: u64 = 8;

const USAGE: &str = "usage:
  selfcheck run <kind> [--seed N] [--start I] [--count K] [--size S] [--threads T]
  selfcheck file <bundle.vpb | facts.txt> [max number of tuples]
  selfcheck scenarios
  selfcheck mutants [seed] [kind]...
  selfcheck bundle -o OUT.vpb [--gaps GAPS.vpb] <kind:seed:start:count:size | facts.txt>...";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("run") => Options::parse(&args[1..]).and_then(run),
        Some("file") if args.len() == 2 => file(&args[1], usize::MAX),
        Some("file") if args.len() == 3 => match args[2].parse() {
            Ok(max) => file(&args[1], max),
            Err(_) => Err(USAGE.to_string()),
        },
        Some("bundle") => bundle(&args[1..]),
        Some("scenarios") => scenarios(),
        Some("mutants") => match args.get(1).map_or(Ok(1), |s| s.parse()) {
            Ok(seed) => mutants(seed, args.get(2..).unwrap_or_default()),
            Err(_) => Err(USAGE.to_string()),
        },
        _ => Err(USAGE.to_string()),
    };
    match result {
        Ok(true) => {}
        Ok(false) => std::process::exit(2),
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(1);
        }
    }
}

struct Options {
    kind: String,
    seed: u64,
    start: u64,
    count: u64,
    size: u32,
    threads: u64,
}

impl Options {
    fn parse(args: &[String]) -> Result<Options, String> {
        let kind = args.first().cloned().ok_or(USAGE)?;
        let Some(&(_, size)) = KINDS.iter().find(|k| k.0 == kind) else {
            return Err(format!("unknown kind `{kind}`"));
        };
        let mut o = Options { kind, seed: 1, start: 0, count: 1000, size, threads: THREADS };
        let mut rest = args[1..].iter();
        while let Some(arg) = rest.next() {
            let value: u64 = rest
                .next()
                .and_then(|v| v.replace('_', "").parse().ok())
                .ok_or(format!("`{arg}` needs a number\n{USAGE}"))?;
            match arg.as_str() {
                "--seed" => o.seed = value,
                "--start" => o.start = value,
                "--count" => o.count = value,
                "--size" => o.size = value as u32,
                "--threads" => o.threads = value.clamp(1, THREADS),
                _ => return Err(format!("unknown option `{arg}`\n{USAGE}")),
            }
        }
        Ok(o)
    }

    fn instance(&self, index: u64) -> Facts {
        instance(&self.kind, self.seed, index, self.size)
    }
}

#[derive(Default)]
struct Stats {
    functions: u64,
    tuples: u64,
    with_errors: u64,
    with_subset_errors: u64,
    with_move_errors: u64,
    clean: u64,
    /// Functions with subset errors whose universal regions all have a placeholder loan of their
    /// own, as rustc's have, and on how many of these Hybrid differs from Naive.
    own_loans: u64,
    own_loans_hybrid_differs: u64,
    /// Per kind of disagreement: how often, and the first instance.
    disagreements: BTreeMap<String, (u64, u64)>,
}

impl Stats {
    fn add(&mut self, index: u64, f: &Facts, c: &Comparison) {
        self.functions += 1;
        self.tuples += f.n_tuples() as u64;
        self.with_errors += !c.oracle.errors.is_empty() as u64;
        self.with_subset_errors += !c.oracle.subset_errors.is_empty() as u64;
        self.with_move_errors += !c.oracle.move_errors.is_empty() as u64;
        self.clean += (c.oracle == Answer::default()) as u64;
        if !c.oracle.subset_errors.is_empty() && own_placeholder_loans(f) {
            self.own_loans += 1;
            self.own_loans_hybrid_differs += (c.hybrid != c.naive) as u64;
        }
        for class in c.disagreements() {
            let entry = self.disagreements.entry(class).or_insert((0, index));
            entry.0 += 1;
            entry.1 = entry.1.min(index);
        }
    }

    fn merge(&mut self, other: Stats) {
        self.functions += other.functions;
        self.tuples += other.tuples;
        self.with_errors += other.with_errors;
        self.with_subset_errors += other.with_subset_errors;
        self.with_move_errors += other.with_move_errors;
        self.clean += other.clean;
        self.own_loans += other.own_loans;
        self.own_loans_hybrid_differs += other.own_loans_hybrid_differs;
        for (class, (count, first)) in other.disagreements {
            let entry = self.disagreements.entry(class).or_insert((0, first));
            entry.0 += count;
            entry.1 = entry.1.min(first);
        }
    }
}

/// Does every universal region have a placeholder loan that no other origin has?
fn own_placeholder_loans(f: &Facts) -> bool {
    f.universal_region.iter().all(|&u| {
        f.placeholder.iter().any(|&(origin, loan)| {
            origin == u && f.placeholder.iter().all(|&(o, l)| l != loan || o == u)
        })
    })
}

fn run(o: Options) -> Result<bool, String> {
    let started = Instant::now();
    let next = AtomicU64::new(o.start);
    let end = o.start + o.count;
    let total = Mutex::new(Stats::default());
    std::thread::scope(|scope| {
        for _ in 0..o.threads {
            scope.spawn(|| {
                let mut stats = Stats::default();
                loop {
                    let from = next.fetch_add(256, Ordering::Relaxed);
                    if from >= end {
                        break;
                    }
                    for index in from..(from + 256).min(end) {
                        let f = o.instance(index);
                        stats.add(index, &f, &compare(&f));
                    }
                }
                total.lock().unwrap().merge(stats);
            });
        }
    });
    let stats = total.into_inner().unwrap();

    let percent = |n: u64| 100.0 * n as f64 / stats.functions.max(1) as f64;
    println!(
        "{} seed {} size {}: {} functions in {:.1} s, {:.1} tuples on average",
        o.kind,
        o.seed,
        o.size,
        stats.functions,
        started.elapsed().as_secs_f64(),
        stats.tuples as f64 / stats.functions.max(1) as f64
    );
    println!(
        "  with loan errors {:.1}%, subset errors {:.1}%, move errors {:.1}%, no error {:.1}%",
        percent(stats.with_errors),
        percent(stats.with_subset_errors),
        percent(stats.with_move_errors),
        percent(stats.clean)
    );
    println!(
        "  {} functions have subset errors and a separate placeholder loan for every universal \
         region; Hybrid differs from Naive on {} of these",
        stats.own_loans, stats.own_loans_hybrid_differs
    );
    if stats.disagreements.is_empty() {
        println!("  Naive, DatafrogOpt, Hybrid and the oracle agree on all of them");
        return Ok(true);
    }
    for (class, (count, first)) in &stats.disagreements {
        println!("\n  {class}: {count} functions, first at index {first}");
        println!(
            "  reproduce: selfcheck run {} --seed {} --size {} --start {first} --count 1",
            o.kind, o.seed, o.size
        );
        let mut small = shrink::shrink(&o.instance(*first), &|f| {
            compare(f).disagreements().contains(class)
        });
        small.name = "minimal".to_string();
        println!("  minimal instance:\n{}", small.to_text());
        print_answers(&compare(&small));
    }
    Ok(false)
}

fn print_answers(c: &Comparison) {
    let print = |who: &str, answer: &Result<Answer, String>| match answer {
        Ok(answer) => {
            let mut block = String::new();
            results::write_block(&mut block, 0, "", answer);
            let lines: Vec<&str> = block.lines().skip(1).collect();
            println!("  {who:12} {}", if lines.is_empty() { "-".into() } else { lines.join(", ") });
        }
        Err(message) => println!("  {who:12} panics: {message}"),
    };
    print("Naive", &c.naive);
    print("oracle", &Ok(c.oracle.clone()));
    print("DatafrogOpt", &c.opt);
    print("Hybrid", &c.hybrid);
}

/// Checks every function of a bundle that has at most `max_tuples` tuples (the oracle is far too
/// slow for the biggest real functions).
fn file(path: &str, max_tuples: usize) -> Result<bool, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let functions = if path.ends_with(".txt") {
        facts::parse_text(std::str::from_utf8(&bytes).map_err(|e| e.to_string())?)?
    } else {
        facts::read_bundle(&bytes)?
    };
    let compared = parallel(THREADS, functions.len() as u64, |i| {
        let f = &functions[i as usize];
        (f.n_tuples() <= max_tuples).then(|| compare(f))
    });
    let mut stats = Stats::default();
    for (index, (f, c)) in functions.iter().zip(&compared).enumerate() {
        let Some(c) = c else { continue };
        stats.add(index as u64, f, c);
        let classes = c.disagreements();
        if !classes.is_empty() {
            println!("function {index} `{}`: {}", f.name, classes.join("; "));
            print_answers(c);
        }
    }
    println!(
        "{path}: checked {} of {} functions ({} with loan errors, {} with subset errors, {} with \
         move errors), {}",
        stats.functions,
        functions.len(),
        stats.with_errors,
        stats.with_subset_errors,
        stats.with_move_errors,
        if stats.disagreements.is_empty() { "all agree" } else { "DISAGREEMENTS" }
    );
    Ok(stats.disagreements.is_empty())
}

/// Applies `work` to `0..count` on `threads` threads; results are in index order.
fn parallel<T: Send>(threads: u64, count: u64, work: impl Fn(u64) -> T + Sync) -> Vec<T> {
    let next = AtomicU64::new(0);
    let done = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                let mut mine = Vec::new();
                loop {
                    let from = next.fetch_add(64, Ordering::Relaxed);
                    if from >= count {
                        break;
                    }
                    mine.extend((from..(from + 64).min(count)).map(|i| (i, work(i))));
                }
                done.lock().unwrap().extend(mine);
            });
        }
    });
    let mut done = done.into_inner().unwrap();
    done.sort_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, t)| t).collect()
}

/// Runs every algorithm on the hand-written programs, whose answers were worked out by hand.
fn scenarios() -> Result<bool, String> {
    let mut all_ok = true;
    for scenario in factgen::scenarios::all() {
        let c = compare(&facts_of(&scenario.body));
        let answers = [
            ("oracle", Ok(c.oracle)),
            ("Naive", c.naive),
            ("DatafrogOpt", c.opt),
            ("Hybrid", c.hybrid),
        ];
        let mut mistakes = Vec::new();
        for (who, answer) in answers {
            match answer {
                Ok(answer) => mistakes
                    .extend(scenario.mistakes(&answer).iter().map(|m| format!("{who}: {m}"))),
                Err(message) => mistakes.push(format!("{who} panics: {message}")),
            }
        }
        let expected = [
            (scenario.loan_errors.len(), "loan error"),
            (scenario.subset_errors.len(), "subset error"),
            (scenario.move_errors.len(), "move error"),
        ];
        let expected: Vec<&str> = expected.iter().filter(|e| e.0 > 0).map(|e| e.1).collect();
        let expected = if expected.is_empty() { "accepted".into() } else { expected.join(", ") };
        println!("{:34} {expected:14} {}", scenario.name, if mistakes.is_empty() { "ok" } else { "WRONG" });
        for mistake in &mistakes {
            println!("    {mistake}");
        }
        all_ok &= mistakes.is_empty();
    }
    Ok(all_ok)
}

/// Which kinds of instances (all, or only those given) notice which single-rule mistakes, and how fast.
fn mutants(seed: u64, only: &[String]) -> Result<bool, String> {
    // kind, instances in the first pass (for the rate), instances to try before giving up
    let plan = [
        ("tiny", 20_000, 1_000_000),
        ("raw", 10_000, 200_000),
        ("mir", 2_000, 10_000),
        ("exh1", 20_000, 1_000_000),
        ("exh2", 20_000, 1_000_000),
        ("exh3", 20_000, 1_000_000),
        ("exh4", 20_000, 1_000_000),
        ("exh5", 20_000, 1_000_000),
        ("exh8", 20_000, 1_000_000),
    ];
    let plan: Vec<(&str, u64, u64)> =
        plan.into_iter().filter(|p| only.is_empty() || only.iter().any(|k| k == p.0)).collect();
    // Smaller functions than usual for `mir`: the mutants are far slower than the engines.
    let size = |kind: &str| if kind == "mir" { 6 } else { KINDS.iter().find(|k| k.0 == kind).unwrap().1 };

    // table[mutant][kind] = (share of the first pass that differs, first instance that differs)
    let mut table = vec![vec![(0.0, None); plan.len()]; MUTANTS.len()];
    for (k, &(kind, first_pass, limit)) in plan.iter().enumerate() {
        let started = Instant::now();
        let hits = parallel(THREADS, first_pass, |i| {
            let f = instance(kind, seed, i, size(kind));
            let expected = oracle::evaluate(&f);
            assert!(
                mutants::evaluate(&f, Mutant::None) == expected,
                "the unmutated copy differs from the oracle on {kind} {seed} {i}"
            );
            MUTANTS.iter().map(|&(m, _)| mutants::evaluate(&f, m) != expected).collect::<Vec<_>>()
        });
        for m in 0..MUTANTS.len() {
            let count = hits.iter().filter(|hit| hit[m]).count();
            let first = hits.iter().position(|hit| hit[m]).map(|i| i as u64);
            table[m][k] = (count as f64 / first_pass as f64, first);
        }
        // Look further for those never noticed.
        let missing: Vec<usize> = (0..MUTANTS.len())
            .filter(|&m| table[m][k].1.is_none() && !EQUIVALENT.contains(&MUTANTS[m].0))
            .collect();
        let firsts = parallel_find(&missing, first_pass, limit, |m, i| {
            let f = instance(kind, seed, i, size(kind));
            mutants::evaluate(&f, MUTANTS[m].0) != oracle::evaluate(&f)
        });
        for (m, first) in missing.into_iter().zip(firsts) {
            table[m][k].1 = first;
        }
        let caught = table.iter().filter(|row| row[k].1.is_some()).count();
        eprintln!(
            "{kind}: catches {caught} of {} mutants ({:.0} s)",
            MUTANTS.len(),
            started.elapsed().as_secs_f64()
        );
    }

    let kinds: Vec<&str> = plan.iter().map(|p| p.0).collect();
    println!("| mutant | {} |", kinds.join(" | "));
    println!("|---|{}", "---|".repeat(plan.len()));
    let mut survivors = Vec::new();
    for (row, &(m, what)) in table.iter().zip(MUTANTS) {
        let cells: Vec<String> = row
            .iter()
            .map(|(share, first)| match first {
                Some(first) if *share >= 0.001 => {
                    format!("{} ({:.1}%)", first + 1, 100.0 * share)
                }
                Some(first) => format!("{} (rare)", first + 1),
                None => "–".to_string(),
            })
            .collect();
        println!("| `{m:?}`: {what} | {} |", cells.join(" | "));
        if row.iter().all(|(_, first)| first.is_none()) {
            survivors.push(m);
        }
    }
    println!("\nsurvivors: {survivors:?}, of which equivalent: {EQUIVALENT:?}");
    Ok(survivors.iter().all(|m| EQUIVALENT.contains(m)))
}

/// For each item, the first index in `from..limit` for which `found(item, index)` holds.
fn parallel_find(
    items: &[usize],
    from: u64,
    limit: u64,
    found: impl Fn(usize, u64) -> bool + Sync,
) -> Vec<Option<u64>> {
    items
        .iter()
        .map(|&item| {
            let best = AtomicU64::new(u64::MAX);
            let next = AtomicU64::new(from);
            std::thread::scope(|scope| {
                for _ in 0..THREADS {
                    scope.spawn(|| loop {
                        let start = next.fetch_add(64, Ordering::Relaxed);
                        if start >= limit || start >= best.load(Ordering::Relaxed) {
                            break;
                        }
                        if let Some(i) =
                            (start..(start + 64).min(limit)).find(|&i| found(item, i))
                        {
                            best.fetch_min(i, Ordering::Relaxed);
                        }
                    });
                }
            });
            Some(best.into_inner()).filter(|&i| i != u64::MAX)
        })
        .collect()
}

/// Writes a regression bundle and, next to it, the expected results (`.res`).
///
/// A function gets in only when the official Naive answer equals the oracle's. Functions on which
/// another official algorithm differs from Naive are left out as well, so that a bundle can be used
/// to compare any engines; they go to the `--gaps` bundle, whose expected answer is again Naive's.
fn bundle(args: &[String]) -> Result<bool, String> {
    let (mut out, mut gaps, mut functions) = (None, None, Vec::new());
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == "-o" {
            out = args.next();
        } else if arg == "--gaps" {
            gaps = args.next();
        } else if arg.ends_with(".txt") {
            let text = std::fs::read_to_string(arg).map_err(|e| format!("{arg}: {e}"))?;
            functions.extend(facts::parse_text(&text)?);
        } else {
            let parts: Vec<&str> = arg.split(':').collect();
            let [kind, numbers @ ..] = &parts[..] else { return Err(USAGE.to_string()) };
            let numbers: Vec<u64> = numbers
                .iter()
                .map(|n| n.parse().map_err(|_| format!("bad number in `{arg}`")))
                .collect::<Result<_, _>>()?;
            let [seed, start, count, size] = numbers[..] else {
                return Err(format!("expected kind:seed:start:count:size, got `{arg}`"));
            };
            if !KINDS.iter().any(|k| k.0 == *kind) {
                return Err(format!("unknown kind `{kind}`"));
            }
            functions
                .extend(parallel(THREADS, count, |i| instance(kind, seed, start + i, size as u32)));
        }
    }
    let out = out.ok_or(USAGE)?;
    let judged = parallel(THREADS, functions.len() as u64, |i| {
        let c = compare(&functions[i as usize]);
        (c.naive.as_ref() == Ok(&c.oracle), c.disagreements().is_empty(), c.oracle)
    });
    let (mut good, mut gap, mut dropped) = (Vec::new(), Vec::new(), 0);
    for (f, (oracle_ok, all_ok, answer)) in functions.into_iter().zip(judged) {
        match (oracle_ok, all_ok) {
            (true, true) => good.push((f, answer)),
            (true, false) => gap.push((f, answer)),
            (false, _) => dropped += 1,
        }
    }
    println!(
        "{out}: {} functions; left out: {} where another official algorithm differs from Naive, \
         {dropped} where the oracle differs from Naive",
        good.len(),
        gap.len()
    );
    for (file, functions) in [(Some(out), good), (gaps, gap)] {
        let Some(file) = file else { continue };
        let results_file = file.strip_suffix(".vpb").ok_or("bundle names end in .vpb")?;
        let results_file = format!("{results_file}.res");
        let mut text = String::new();
        for (i, (f, answer)) in functions.iter().enumerate() {
            results::write_block(&mut text, i, &f.name, answer);
        }
        let functions: Vec<Facts> = functions.into_iter().map(|(f, _)| f).collect();
        std::fs::write(file, facts::write_bundle(&functions)).map_err(|e| e.to_string())?;
        std::fs::write(&results_file, text).map_err(|e| e.to_string())?;
    }
    Ok(dropped == 0)
}
