//! Tests the Lean checker against the official Naive algorithm.
//!
//!   fuzz run [--seed N] [--seconds T] [--jobs J] [--kinds K,K,..] [--start I] [--count N]
//!                                        random functions for T seconds (default 30), or N of each kind
//!   fuzz evolve [--seed N] [--seconds T] [--jobs J] [--keep DIR]
//!                                        develops functions that make vpraw-cov do something new
//!   fuzz bundles [--seed N] [--seconds T] [--jobs J] [--keep DIR]
//!                                        damaged bundle files for vpcheck
//!   fuzz hunt [--seed N] [--seconds T] [--kinds K,K,..]   for each kind, the first failure within T
//!   fuzz one <kind>:<seed>:<index>       one generated function, shrunk if it fails
//!   fuzz file <facts.txt | bundle.vpb>   given functions; text files may be malformed
//!
//! Programs under test, from `vpraw/build.sh` and the Lean project:
//!   --checker PATH     vpraw, which gets every function
//!   --checked PATH     vpraw-checked, whose array accesses are checked: every 4th function, all of `bad`
//!   --coverage PATH    vpraw-cov, which counts the branches that ran: every 4th function
//!   --missed           list the branches that never ran
//!   --vpcheck PATH     vpcheck itself, through a bundle file: every 4th batch
//!   --memory KB        limit on the address space of each of them (default 8000000)
//!   --patience MS      time they have for one function (default 10000)

use factgen::checker::{run_limited, run_vpcheck, Checker, Limits, Reply};
use factgen::compare::differences;
use factgen::corrupt;
use factgen::coverage::{Map, Seen};
use factgen::engine;
use factgen::evolve::{mutate, MAX_ROWS};
use factgen::rng::Rng;
use factgen::facts::{self, Facts};
use factgen::features::{features, sizes};
use factgen::input::Input;
use factgen::malformed::malformed;
use factgen::oracle::{self, Answer};
use factgen::shrink::shrink;
use factgen::{instance, results};
use polonius_engine::Algorithm;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const KINDS: &[&str] = &["tiny", "raw", "mir", "fz-mix", "fz-line", "fz-rows", "fz-slots", "fz-wide", "fz-many", "bad"];
const BATCH: u64 = 32;

/// Numbers of items for which the report says how many functions had exactly that many: around the
/// ends of one and two machine words.
const SIZES: [u32; 8] = [62, 63, 64, 65, 126, 127, 128, 129];

/// What the report says about how far functions got, by C function.
const STAGES: [(&str, &str); 4] = [
    ("moves", "lp_vp_VP_Moves_chunk_x3f"),
    (">63 paths", "lp_vp_VP_Moves_flags_x3f"),
    ("loans", "lp_vp_VP_Filter_loanChunk_x3f"),
    ("exact", "lp_vp_VP_Exact_run_x3f"),
];

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = Options::parse(&args).and_then(|(command, what, o)| match (&command[..], &what[..]) {
        ("run", []) => run(&o),
        ("hunt", []) => hunt(&o),
        ("bundles", []) => bundles(&o),
        ("evolve", []) => evolve(&o),
        ("one", [id]) => one(&o, id),
        ("file", [path]) => file(&o, path),
        _ => Err("usage: see the first lines of factgen/src/bin/fuzz.rs".to_string()),
    });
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
    seed: u64,
    seconds: u64,
    jobs: u64,
    start: u64,
    count: u64,
    kinds: Vec<String>,
    checker: Option<PathBuf>,
    checked: Option<PathBuf>,
    vpcheck: Option<PathBuf>,
    coverage: Option<(PathBuf, Map)>,
    missed: bool,
    keep: Option<PathBuf>,
    limits: Limits,
}

impl Options {
    fn parse(args: &[String]) -> Result<(String, Vec<String>, Options), String> {
        let mut o = Options {
            seed: 1,
            seconds: 30,
            jobs: 8,
            start: 0,
            count: u64::MAX / 2,
            kinds: KINDS.iter().map(|k| k.to_string()).collect(),
            checker: None,
            checked: None,
            vpcheck: None,
            coverage: None,
            missed: false,
            keep: None,
            limits: Limits { memory_kb: 8_000_000, time: Duration::from_secs(10) },
        };
        let mut words = Vec::new();
        let mut timed = false;
        let mut rest = args.iter();
        while let Some(arg) = rest.next() {
            if !arg.starts_with("--") {
                words.push(arg.clone());
                continue;
            }
            if arg == "--missed" {
                o.missed = true;
                continue;
            }
            let value = rest.next().ok_or(format!("`{arg}` needs a value"))?;
            let number = || value.parse::<u64>().map_err(|_| format!("`{arg}` needs a number"));
            match arg.as_str() {
                "--seed" => o.seed = number()?,
                "--seconds" => (o.seconds, timed) = (number()?, true),
                "--start" => o.start = number()?,
                "--count" => o.count = number()?,
                "--jobs" => o.jobs = number()?.clamp(1, 8),
                "--memory" => o.limits.memory_kb = number()?,
                "--patience" => o.limits.time = Duration::from_millis(number()?),
                "--kinds" => o.kinds = value.split(',').map(str::to_string).collect(),
                "--checker" => o.checker = Some(value.into()),
                "--checked" => o.checked = Some(value.into()),
                "--keep" => o.keep = Some(value.into()),
                "--vpcheck" => o.vpcheck = Some(value.into()),
                "--coverage" => {
                    o.coverage = Some((value.into(), Map::read(Path::new(&format!("{value}.map")))?))
                }
                _ => return Err(format!("unknown option `{arg}`")),
            }
        }
        if words.is_empty() {
            return Err("no command".to_string());
        }
        if o.count < u64::MAX / 2 && !timed {
            o.seconds = 1 << 31; // as long as it takes
        }
        Ok((words.remove(0), words, o))
    }

    /// The programs under test that take one function at a time.
    fn programs(&self) -> Vec<(&'static str, Checker)> {
        let mut out = Vec::new();
        if let Some(path) = &self.checker {
            out.push(("checker", Checker::new(path, self.limits)));
        }
        if let Some(path) = &self.checked {
            out.push(("checked build", Checker::new(path, self.limits)));
        }
        if let Some((path, _)) = &self.coverage {
            out.push(("counting build", Checker::counting(path, self.limits)));
        }
        out
    }
}

fn generate(kind: &str, seed: u64, index: u64) -> Input {
    if kind == "bad" {
        malformed(seed, index)
    } else {
        let size = factgen::KINDS.iter().find(|k| k.0 == kind).map_or(0, |k| k.1);
        Input::from(instance(kind, seed, index, size))
    }
}

/// What the rules say about the whole rows.
fn expected(input: &Input) -> Result<Answer, String> {
    engine::run(&engine::to_all_facts(&input.f), Algorithm::Naive)
}

/// Every way in which a reply is wrong.
fn judge(input: &Input, expected: &Answer, reply: &Reply) -> Vec<String> {
    match reply {
        Reply::Answer(answer) => differences("it", expected, answer),
        Reply::Refused if input.well_formed() => vec!["it refuses valid input".to_string()],
        Reply::Refused => vec![],
        // One class per way of dying, so that shrinking does not wander from one to another.
        Reply::Died(how) => vec![format!("it dies: {how}")],
    }
}

#[derive(Default)]
struct Stats {
    functions: u64,
    rows: u64,
    loan: u64,
    subset: u64,
    moved: u64,
    clean: u64,
    refused: u64,
    ill_formed: u64,
    by_oracle: u64,
    by_checked: u64,
    by_vpcheck: u64,
    /// Functions whose branches were counted, and how many of them reached each stage.
    counted: u64,
    stages: [u64; STAGES.len()],
    seen: Seen,
    /// Of the counted functions: how many had a situation, and how many had a certain size.
    situations: BTreeMap<&'static str, (usize, u64)>,
    sizes: BTreeMap<(&'static str, u32), u64>,
    busy: Duration,
    /// Program and class of failure: how often, and the first index.
    failures: BTreeMap<(String, String), (u64, u64)>,
}

impl Stats {
    fn fail(&mut self, program: &str, class: String, index: u64) {
        let entry = self.failures.entry((program.to_string(), class)).or_insert((0, index));
        entry.0 += 1;
        entry.1 = entry.1.min(index);
    }

    fn merge(&mut self, o: Stats) {
        self.functions += o.functions;
        self.rows += o.rows;
        self.loan += o.loan;
        self.subset += o.subset;
        self.moved += o.moved;
        self.clean += o.clean;
        self.refused += o.refused;
        self.ill_formed += o.ill_formed;
        self.by_oracle += o.by_oracle;
        self.by_checked += o.by_checked;
        self.by_vpcheck += o.by_vpcheck;
        self.counted += o.counted;
        for (sum, n) in self.stages.iter_mut().zip(o.stages) {
            *sum += n;
        }
        self.seen.merge(&o.seen);
        for (name, (place, n)) in o.situations {
            self.situations.entry(name).or_insert((place, 0)).1 += n;
        }
        for (size, n) in o.sizes {
            *self.sizes.entry(size).or_default() += n;
        }
        self.busy += o.busy;
        for (class, (count, first)) in o.failures {
            let entry = self.failures.entry(class).or_insert((0, first));
            entry.0 += count;
            entry.1 = entry.1.min(first);
        }
    }
}

struct Progress {
    next: Vec<u64>,
    stats: Vec<Stats>,
}

fn run(o: &Options) -> Result<bool, String> {
    if o.checker.is_none() {
        return Err("--checker is missing".to_string());
    }
    let started = Instant::now();
    let end = started + Duration::from_secs(o.seconds);
    let progress = Mutex::new(Progress {
        next: vec![o.start; o.kinds.len()],
        stats: o.kinds.iter().map(|_| Stats::default()).collect(),
    });
    let entries: Vec<usize> = match &o.coverage {
        Some((_, map)) => STAGES
            .iter()
            .map(|(_, function)| map.entry(function).ok_or(format!("no {function} in the map")))
            .collect::<Result<_, _>>()?,
        None => vec![],
    };
    let entries = &entries[..];
    let scratch = temporary_folder();
    std::thread::scope(|scope| {
        for worker in 0..o.jobs {
            let (progress, dir) = (&progress, scratch.join(worker.to_string()));
            scope.spawn(move || {
                std::fs::create_dir_all(&dir).unwrap();
                let mut programs = o.programs();
                while Instant::now() < end {
                    let (k, start) = {
                        // The kind that had the least time so far.
                        let mut progress = progress.lock().unwrap();
                        let Some(k) = (0..o.kinds.len())
                            .filter(|&k| progress.next[k] < o.start + o.count)
                            .min_by_key(|&k| (progress.stats[k].busy, progress.next[k]))
                        else {
                            break;
                        };
                        let start = progress.next[k];
                        progress.next[k] += BATCH;
                        // Counted at once, so that the other workers choose other kinds.
                        progress.stats[k].busy += Duration::from_millis(1);
                        (k, start)
                    };
                    let stats = batch(o, &o.kinds[k], start, end, &mut programs, entries, &dir);
                    progress.lock().unwrap().stats[k].merge(stats);
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&scratch);
    let progress = progress.into_inner().unwrap();
    report(o, &progress.stats, started);

    let mut ok = true;
    for (kind, stats) in o.kinds.iter().zip(&progress.stats) {
        for ((program, class), (count, first)) in &stats.failures {
            ok = false;
            println!("\n{kind}: {program}: {class}: {count} functions, first {kind}:{}:{first}", o.seed);
            show_failure(o, &generate(kind, o.seed, *first), program, class);
        }
    }
    if ok {
        println!("no disagreement");
    }
    Ok(ok)
}

fn batch(
    o: &Options,
    kind: &str,
    start: u64,
    end: Instant,
    programs: &mut [(&'static str, Checker)],
    stage_entries: &[usize],
    dir: &Path,
) -> Stats {
    let begun = Instant::now();
    let mut stats = Stats::default();
    let mut bundle: Vec<Facts> = Vec::new();
    let mut answers: Vec<Answer> = Vec::new();
    for index in start..(start + BATCH).min(o.start + o.count) {
        if Instant::now() > end {
            break;
        }
        let input = generate(kind, o.seed, index);
        let expected = match expected(&input) {
            Ok(answer) => answer,
            Err(message) => {
                stats.fail("Naive", format!("panics: {message}"), index);
                continue;
            }
        };
        let well_formed = input.well_formed();
        stats.functions += 1;
        stats.rows += input.f.n_tuples() as u64;
        stats.loan += !expected.errors.is_empty() as u64;
        stats.subset += !expected.subset_errors.is_empty() as u64;
        stats.moved += !expected.move_errors.is_empty() as u64;
        stats.clean += (expected == Answer::default()) as u64;
        stats.ill_formed += !well_formed as u64;
        if well_formed && index % 16 == 0 && input.f.n_tuples() < 1500 {
            // The rules themselves, evaluated naively, as a check on the reference.
            stats.by_oracle += 1;
            for class in differences("the oracle", &expected, &oracle::evaluate(&input.f)) {
                stats.fail("Naive", class, index);
            }
        }
        for (program, checker) in programs.iter_mut() {
            let turn = match *program {
                "checked build" => index % 4 == 1 || kind == "bad",
                "counting build" => index % 4 == 2,
                _ => true,
            };
            if !turn {
                continue;
            }
            let reply = checker.check(&input);
            match *program {
                "checked build" => stats.by_checked += 1,
                "counting build" => {
                    stats.counted += 1;
                    stats.seen.add(&checker.coverage);
                    for (n, entry) in stats.stages.iter_mut().zip(stage_entries) {
                        *n += checker.coverage.get(*entry).is_some_and(|c| *c != 0) as u64;
                    }
                    let exact = [
                        ("origins in the exact stage", checker.members as usize),
                        ("slots", checker.slots as usize),
                    ];
                    for (name, size) in sizes(&input.f).into_iter().chain(exact) {
                        if SIZES.contains(&(size as u32)) {
                            *stats.sizes.entry((name, size as u32)).or_default() += 1;
                        }
                    }
                    for (i, (name, has)) in features(&input.f, &expected).into_iter().enumerate() {
                        stats.situations.entry(name).or_insert((i, 0)).1 += has as u64;
                    }
                }
                _ => stats.refused += (reply == Reply::Refused) as u64,
            }
            for class in judge(&input, &expected, &reply) {
                stats.fail(program, class, index);
            }
        }
        if input.tails.is_empty() {
            bundle.push(input.f);
            answers.push(expected);
        }
    }
    if let Some(program) = &o.vpcheck {
        if start / BATCH % 4 == 0 && !bundle.is_empty() {
            match run_vpcheck(program, o.limits, dir, &bundle) {
                Ok(replies) => {
                    stats.by_vpcheck += replies.len() as u64;
                    for ((f, expected), reply) in bundle.iter().zip(&answers).zip(&replies) {
                        let index = f.name.rsplit('-').next().unwrap().parse().unwrap();
                        for class in judge(&Input::from(f.clone()), expected, reply) {
                            stats.fail("vpcheck", class, index);
                        }
                    }
                }
                Err(message) => stats.fail("vpcheck", format!("fails on a bundle: {message}"), start),
            }
        }
    }
    stats.busy = begun.elapsed().saturating_sub(Duration::from_millis(1));
    stats
}

/// For each kind: after how many functions the first failure shows up. One line per kind.
fn hunt(o: &Options) -> Result<bool, String> {
    let mut programs = o.programs();
    let mut found = false;
    for kind in &o.kinds {
        let started = Instant::now();
        let mut tested = 0;
        let failure = 'search: loop {
            if started.elapsed() > Duration::from_secs(o.seconds) {
                break None;
            }
            let input = generate(kind, o.seed, tested);
            tested += 1;
            let expected = expected(&input)?;
            for (program, checker) in programs.iter_mut() {
                if let Some(class) = judge(&input, &expected, &checker.check(&input)).pop() {
                    break 'search Some((*program, class));
                }
            }
        };
        match failure {
            Some((program, class)) => {
                found = true;
                println!("{kind}\t{tested}\t{program}: {}", class.replace('\n', " "));
            }
            None => println!("{kind}\t-\tnothing in {tested} functions"),
        }
    }
    Ok(!found)
}

struct Population {
    seen: Seen,
    /// Numbers of origins and slots in the exact stage met so far.
    shapes: std::collections::HashSet<(u32, u32)>,
    members: Vec<Facts>,
    tested: u64,
    exact: u64,
    with_errors: [u64; 3],
    /// Failure class: program, how often, the first input.
    failures: BTreeMap<(String, String), (u64, Facts)>,
}

/// Coverage-guided testing. Which functions come up depends on the timing of the workers; failing
/// ones are printed, so that they can be tried again with `fuzz file`.
fn evolve(o: &Options) -> Result<bool, String> {
    let (_, map) = o.coverage.as_ref().ok_or("--coverage is missing")?;
    let exact = map.entry("lp_vp_VP_Exact_run_x3f").ok_or("no exact stage in the map")?;
    let started = Instant::now();
    let end = started + Duration::from_secs(o.seconds);
    let population = Mutex::new(Population {
        seen: Seen::default(),
        shapes: Default::default(),
        members: Vec::new(),
        tested: 0,
        exact: 0,
        with_errors: [0; 3],
        failures: BTreeMap::new(),
    });
    std::thread::scope(|scope| {
        for worker in 0..o.jobs {
            let population = &population;
            scope.spawn(move || {
                let mut rng = Rng::for_instance("evolve", o.seed, worker);
                let mut programs = o.programs();
                programs.retain(|(name, _)| *name != "checker" || o.coverage.is_none());
                let mut turn = 0u64;
                while Instant::now() < end {
                    turn += 1;
                    let parents = {
                        let population = population.lock().unwrap();
                        let n = population.members.len() as u32;
                        // First some functions of the other generators, later now and then.
                        (n > 0 && turn > 100 && rng.chance(97)).then(|| {
                            // The newest ones have been developed least.
                            let first = if rng.chance(50) { n - 1 - rng.below(n.min(200)) } else { rng.below(n) };
                            let second = rng.below(n) as usize;
                            (population.members[first as usize].clone(), population.members[second].clone())
                        })
                    };
                    let f = match parents {
                        Some((a, b)) => mutate(&mut rng, &a, &b),
                        None => {
                            let kind = rng.pick(&["tiny", "raw", "mir", "fz-line", "fz-rows", "fz-slots", "fz-wide", "fz-many"]);
                            generate(kind, rng.next(), 0).f
                        }
                    };
                    if f.n_tuples() > 2 * MAX_ROWS {
                        continue;
                    }
                    let input = Input::from(f);
                    let Ok(expected) = expected(&input) else { continue };
                    let mut failed = Vec::new();
                    for (program, checker) in programs.iter_mut() {
                        if *program == "checked build" && turn % 4 != 0 {
                            continue;
                        }
                        let reply = checker.check(&input);
                        failed.extend(judge(&input, &expected, &reply).into_iter().map(|c| (program.to_string(), c)));
                    }
                    let counting = &programs.iter().find(|p| p.0 == "counting build").unwrap().1;
                    let mut population = population.lock().unwrap();
                    population.tested += 1;
                    population.exact += (counting.coverage.get(exact).is_some_and(|c| *c != 0)) as u64;
                    let kinds = [expected.errors.is_empty(), expected.subset_errors.is_empty(), expected.move_errors.is_empty()];
                    for (n, none) in population.with_errors.iter_mut().zip(kinds) {
                        *n += !none as u64;
                    }
                    for class in failed {
                        population.failures.entry(class).or_insert((0, input.f.clone())).0 += 1;
                    }
                    let new = population.seen.add(&counting.coverage);
                    let shape = (counting.members.min(200), counting.slots.min(200));
                    let new_shape = population.shapes.insert(shape);
                    if (new > 0 || new_shape) && input.f.n_tuples() <= MAX_ROWS {
                        population.members.push(input.f);
                    }
                }
            });
        }
    });
    let p = population.into_inner().unwrap();
    let percent = |n: u64| 100.0 * n as f64 / p.tested.max(1) as f64;
    println!(
        "evolved, seed {}, {:.0} s: {} functions; {:.0}% reached the exact stage; {:.0}% had loan errors, \
         {:.0}% subset errors, {:.0}% move errors. {} kept because they did something new.",
        o.seed,
        started.elapsed().as_secs_f64(),
        p.tested,
        percent(p.exact),
        percent(p.with_errors[0]),
        percent(p.with_errors[1]),
        percent(p.with_errors[2]),
        p.members.len()
    );
    for ((program, class), (n, f)) in &p.failures {
        println!("\n{program}: {class}: {n} functions, for example");
        show_failure(o, &Input::from(f.clone()), program, class);
        if let Some(keep) = &o.keep {
            let _ = std::fs::create_dir_all(keep);
            let _ = std::fs::write(keep.join(format!("evolved-{}.txt", o.seed)), f.to_text());
        }
    }
    Ok(p.failures.is_empty())
}

/// For bundles that `vpcheck` reads: in $VP_SCRATCH if that is set. Removed at the end.
fn temporary_folder() -> PathBuf {
    std::env::var_os("VP_SCRATCH")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("fuzz-{}", std::process::id()))
}

/// What became of a damaged bundle.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Fate {
    /// All functions answered or rightly refused.
    Read,
    /// Rejected with a message at the right place, after correct results for what came before.
    Rejected,
    /// Out of memory, or not judged, with an impossibly large count in the function where that was.
    TooLarge,
    Wrong,
}

/// Runs `vpcheck` on a damaged bundle and compares everything it does with what it should do.
fn judge_bundle(program: &Path, limits: Limits, dir: &Path, bytes: &[u8]) -> (Fate, u64, String) {
    let (bundle, results) = (dir.join("in.vpb"), dir.join("out.res"));
    std::fs::write(&bundle, bytes).unwrap();
    let _ = std::fs::remove_file(&results);
    let (functions, problem) = corrupt::read(bytes);
    // Pairs hold at every point: at so many, the official engine cannot say what is right.
    let too_large = |f: &Facts| f.n_points > 100_000 && !f.subset_everywhere.is_empty();
    let status = match run_limited(program, limits, &[&bundle, Path::new("--results"), &results]) {
        Ok(status) => status,
        Err(message) if functions.iter().any(too_large) => return (Fate::TooLarge, 0, message),
        Err(message) => return (Fate::Wrong, 0, message),
    };
    let written = std::fs::read(&results).unwrap_or_default();
    let mut rest = &written[..];
    let mut refused = 0;
    for (i, f) in functions.iter().enumerate() {
        if too_large(f) {
            let fate = if status.starts_with("signal") && !status.contains("out of memory") {
                Fate::Wrong
            } else {
                Fate::TooLarge
            };
            return (fate, refused, status);
        }
        let input = Input::from(f.clone());
        let block = match expected(&input) {
            Ok(answer) => {
                let mut block = String::new();
                results::write_block(&mut block, i, &f.name, &answer);
                block
            }
            Err(message) => return (Fate::Wrong, 0, format!("Naive panics: {message}")),
        };
        let refusal = format!("F {i} {}\nX malformed\n", f.name);
        // The refusal first: the block of a function without errors is the beginning of it.
        if let (false, Some(r)) = (input.well_formed(), rest.strip_prefix(refusal.as_bytes())) {
            rest = r;
            refused += 1;
        } else if let Some(r) = rest.strip_prefix(block.as_bytes()) {
            rest = r;
        } else {
            let largest = factgen::facts::DOMS.map(|d| f.count(d)).into_iter().max().unwrap();
            if rest.is_empty() && status.contains("out of memory") && largest > 1_000_000 {
                return (Fate::TooLarge, refused, status);
            }
            return (Fate::Wrong, refused, format!("function {i}: neither right nor a refusal; {status}"));
        }
    }
    let ended_well = status == "exit status: 0: ";
    let rejected = status.starts_with("exit status: 1: uncaught exception:");
    match problem {
        _ if !rest.is_empty() => (Fate::Wrong, refused, "results for functions that are not there".into()),
        None if ended_well => (Fate::Read, refused, String::new()),
        Some(_) if rejected => (Fate::Rejected, refused, String::new()),
        _ => (Fate::Wrong, refused, format!("expected {problem:?}, got {status}")),
    }
}

fn bundles(o: &Options) -> Result<bool, String> {
    let program = o.vpcheck.as_ref().ok_or("--vpcheck is missing")?;
    let started = Instant::now();
    let end = started + Duration::from_secs(o.seconds);
    let scratch = temporary_folder();
    let next = std::sync::atomic::AtomicU64::new(o.start);
    let total = Mutex::new((BTreeMap::<Fate, u64>::new(), 0, Vec::<(u64, String)>::new()));
    std::thread::scope(|scope| {
        for worker in 0..o.jobs {
            let (next, total, dir) = (&next, &total, scratch.join(worker.to_string()));
            scope.spawn(move || {
                std::fs::create_dir_all(&dir).unwrap();
                while Instant::now() < end {
                    let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if index >= o.start + o.count {
                        break;
                    }
                    let bytes = corrupt::damaged_bundle(o.seed, index);
                    let (fate, refused, message) = judge_bundle(program, o.limits, &dir, &bytes);
                    let mut total = total.lock().unwrap();
                    *total.0.entry(fate).or_default() += 1;
                    total.1 += refused;
                    if fate == Fate::Wrong {
                        total.2.push((index, message));
                        if let Some(keep) = &o.keep {
                            let _ = std::fs::create_dir_all(keep);
                            let _ = std::fs::write(keep.join(format!("{}-{index}.vpb", o.seed)), &bytes);
                        }
                    }
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&scratch);
    let (fates, refused, mut wrong) = total.into_inner().unwrap();
    let count = |fate| fates.get(&fate).copied().unwrap_or(0);
    println!(
        "damaged bundles, seed {}, {:.0} s: {} files. {} read to the end, {} rejected with a message, \
         {} not judged because of a huge count, {} wrong. {refused} functions refused.",
        o.seed,
        started.elapsed().as_secs_f64(),
        fates.values().sum::<u64>(),
        count(Fate::Read),
        count(Fate::Rejected),
        count(Fate::TooLarge),
        count(Fate::Wrong)
    );
    wrong.sort();
    for (index, message) in wrong.iter().take(10) {
        println!("  file {index}: {message}");
    }
    Ok(wrong.is_empty())
}

fn report(o: &Options, all: &[Stats], started: Instant) {
    println!(
        "seed {}, {} jobs, {:.0} s. Every function: Naive and the Lean checker.",
        o.seed,
        o.jobs,
        started.elapsed().as_secs_f64()
    );
    println!(
        "{:9} {:>9} {:>6} {:>7} {:>7} {:>7} {:>7} {:>9} {:>8} {:>8} {:>8} {:>8}",
        "kind", "functions", "rows", "loan", "subset", "move", "none", "id out of", "refused",
        "+oracle", "+checked", "+vpcheck"
    );
    println!(
        "{:9} {:>9} {:>6} {:>7} {:>7} {:>7} {:>7} {:>9}",
        "", "", "(mean)", "errors", "errors", "errors", "", "range"
    );
    let mut total = Stats::default();
    let line = |name: &str, s: &Stats| {
        let percent = |n: u64| format!("{:.1}%", 100.0 * n as f64 / s.functions.max(1) as f64);
        println!(
            "{:9} {:>9} {:>6} {:>7} {:>7} {:>7} {:>7} {:>9} {:>8} {:>8} {:>8} {:>8}",
            name,
            s.functions,
            s.rows / s.functions.max(1),
            percent(s.loan),
            percent(s.subset),
            percent(s.moved),
            percent(s.clean),
            s.ill_formed,
            s.refused,
            s.by_oracle,
            s.by_checked,
            s.by_vpcheck
        );
    };
    for (kind, s) in o.kinds.iter().zip(all) {
        line(kind, s);
        total.functions += s.functions;
        total.rows += s.rows;
        total.loan += s.loan;
        total.subset += s.subset;
        total.moved += s.moved;
        total.clean += s.clean;
        total.ill_formed += s.ill_formed;
        total.refused += s.refused;
        total.by_oracle += s.by_oracle;
        total.by_checked += s.by_checked;
        total.by_vpcheck += s.by_vpcheck;
    }
    line("all", &total);
    if let Some((_, map)) = &o.coverage {
        print!("\nHow far they got (of the functions run in the counting build):\n{:9} {:>9}", "kind", "counted");
        STAGES.iter().for_each(|(name, _)| print!(" {name:>9}"));
        println!("  branches of the checker that ran");
        let mut seen = Seen::default();
        let mut sizes: BTreeMap<&str, BTreeMap<u32, u64>> = BTreeMap::new();
        let mut situations: BTreeMap<usize, (&str, u64)> = BTreeMap::new();
        for (kind, s) in o.kinds.iter().zip(all) {
            for (&(name, size), n) in &s.sizes {
                *sizes.entry(name).or_default().entry(size).or_default() += n;
            }
            for (name, &(place, n)) in &s.situations {
                situations.entry(place).or_insert((name, 0)).1 += n;
            }
            print!("{kind:9} {:>9}", s.counted);
            for n in s.stages {
                print!(" {:>8.1}%", 100.0 * n as f64 / s.counted.max(1) as f64);
            }
            let (ran, of) = s.seen.count(map);
            println!("  {ran} of {of}");
            seen.merge(&s.seen);
        }
        let (ran, of) = seen.count(map);
        println!("all kinds together: {ran} of {of} branches");
        let counted: u64 = all.iter().map(|s| s.counted).sum();
        print!("\nOf these {counted} functions, how many had exactly so many\n{:28}", "");
        SIZES.iter().for_each(|size| print!("{size:>8}"));
        println!();
        for (name, counts) in &sizes {
            print!("  {name:26}");
            SIZES.iter().for_each(|size| print!("{:>8}", counts.get(size).unwrap_or(&0)));
            println!();
        }
        println!("and how many had");
        for (name, n) in situations.values() {
            println!("  {name:42}{n:>9}  {:>5.1}%", 100.0 * *n as f64 / counted.max(1) as f64);
        }
        if o.missed {
            for (function, places) in seen.missed(map) {
                println!("  never ran: {function} {}", places.join(" "));
            }
        }
    }
}

/// Runs one input in fresh processes; shrinks it as long as `program` fails in the same way.
fn show_failure(o: &Options, input: &Input, program: &str, class: &str) {
    let programs = RefCell::new(o.programs());
    let give_up = Instant::now() + Duration::from_secs(40);
    let fails = |input: &Input| {
        if Instant::now() > give_up {
            return false;
        }
        let Ok(expected) = expected(input) else { return class.starts_with("panics") };
        if program == "Naive" {
            return differences("the oracle", &expected, &oracle::evaluate(&input.f))
                .iter()
                .any(|c| c == class);
        }
        let mut programs = programs.borrow_mut();
        let Some((_, checker)) = programs.iter_mut().find(|(name, _)| *name == program) else {
            return false;
        };
        judge(input, &expected, &checker.check(input)).iter().any(|c| c == class)
    };
    if !fails(input) {
        println!("  not reproduced in a fresh process of `{program}` on its own; the input:");
        println!("{}", input.to_text());
        return;
    }
    let mut best = input.clone();
    loop {
        let before = best.clone();
        for i in (0..best.tails.len()).rev() {
            let mut candidate = best.clone();
            candidate.tails.remove(i);
            if fails(&candidate) {
                best = candidate;
            }
        }
        let tails = best.tails.clone();
        best.f = shrink(&best.f, &|f| fails(&Input { f: f.clone(), tails: tails.clone() }));
        if best == before {
            break;
        }
    }
    best.f.name = format!("shrunk-from-{}", input.f.name);
    println!("{}", best.to_text());
    explain(&best, &mut programs.borrow_mut());
}

/// Prints the expected answer and all replies. True if all are right.
fn explain(input: &Input, programs: &mut [(&'static str, Checker)]) -> bool {
    let expected = match expected(input) {
        Ok(answer) => answer,
        Err(message) => {
            println!("  Naive panics: {message}");
            return false;
        }
    };
    print!("  Naive:\n{}", show_answer(&expected));
    let mut ok = true;
    for (name, checker) in programs {
        let reply = checker.check(input);
        let wrong = judge(input, &expected, &reply);
        ok &= wrong.is_empty();
        let verdict = if wrong.is_empty() { "right".to_string() } else { wrong.join("; ") };
        match reply {
            Reply::Answer(answer) if answer != expected => {
                print!("  {name}: {verdict}\n{}", show_answer(&answer))
            }
            Reply::Answer(_) => println!("  {name}: the same"),
            Reply::Refused => println!("  {name}: refused, {verdict}"),
            Reply::Died(_) => println!("  {name}: {verdict}"),
        }
    }
    ok
}

fn show_answer(a: &Answer) -> String {
    let mut out = String::new();
    for (p, l) in &a.errors {
        out += &format!("    loan error: point {p}, loan {l}\n");
    }
    for (p, a, b) in &a.subset_errors {
        out += &format!("    subset error: point {p}, origin {a} in origin {b}\n");
    }
    for (p, m) in &a.move_errors {
        out += &format!("    move error: point {p}, path {m}\n");
    }
    if out.is_empty() {
        out += "    no errors\n";
    }
    out
}

fn one(o: &Options, id: &str) -> Result<bool, String> {
    let parts: Vec<&str> = id.split(':').collect();
    let (kind, seed, index) = match parts[..] {
        [kind, seed, index] => match (seed.parse(), index.parse()) {
            (Ok(seed), Ok(index)) => (kind, seed, index),
            _ => return Err("expected <kind>:<seed>:<index>".to_string()),
        },
        _ => return Err("expected <kind>:<seed>:<index>".to_string()),
    };
    let input = generate(kind, seed, index);
    println!("{}", input.to_text());
    let ok = explain(&input, &mut o.programs());
    if !ok {
        let expected = expected(&input)?;
        for (program, mut checker) in o.programs() {
            for class in judge(&input, &expected, &checker.check(&input)) {
                println!("\nshrunk, `{program}`: {class}");
                show_failure(o, &input, program, &class);
            }
        }
    }
    Ok(ok)
}

/// All functions of a file. Prints each function of a text file; of a bundle only the wrong ones.
fn file(o: &Options, path: &str) -> Result<bool, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let mut programs = o.programs();
    if path.ends_with(".vpb") {
        let functions = facts::read_bundle(&bytes)?;
        let mut wrong = 0;
        for f in &functions {
            let input = Input::from(f.clone());
            let expected = expected(&input)?;
            for (program, checker) in programs.iter_mut() {
                let classes = judge(&input, &expected, &checker.check(&input));
                if !classes.is_empty() {
                    wrong += 1;
                    println!("{}: {program}: {}", f.name, classes.join("; "));
                }
            }
        }
        println!("{} functions, {wrong} wrong replies", functions.len());
        return Ok(wrong == 0);
    }
    let mut ok = true;
    for input in Input::parse(&String::from_utf8_lossy(&bytes))? {
        println!("{}", input.to_text());
        ok &= explain(&input, &mut programs);
    }
    Ok(ok)
}
