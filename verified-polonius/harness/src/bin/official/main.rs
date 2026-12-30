//! `official <bundle> --algo A`: runs the official `polonius_engine::Output::compute` on every
//! function of a bundle and records its answers and its running time.
//!
//! The engine runs in a worker process (this same binary, see [`worker`]) so that a function which
//! exceeds the time or memory cap can be stopped and recorded as skipped (see [`supervise`]).

mod supervise;
mod worker;

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Duration;

use polonius_engine::Algorithm;
use vph::cli::{csv_field, die, Args, OrDie};
use vph::format::open_bundle;
use vph::results::Outcome;

const USAGE: &str = "usage: official <bundle> --algo naive|opt|hybrid|li [options]

Runs polonius_engine::Output::compute (dump_enabled = false) on every function of the bundle.

  --algo A         naive, opt (DatafrogOpt), hybrid (what rustc uses) or li (LocationInsensitive,
                   the hybrid's pre-pass; its subset errors carry no real location)
  --results FILE   write the errors found (docs/FORMAT.md, section 2)
  --times FILE     write a CSV: index,name,points,origins,loans,vars,paths,tuples,ns
                   ns is the wall time of the compute call alone, the minimum over the repeats;
                   for a skipped function it holds the reason instead of a number
  --phases FILE    write a CSV with the engine's own phase timings (from its log messages):
                   index,name,total_ns,init_ns,liveness_ns,li_ns,borrowck_ns,other_ns
  --repeat K       compute calls per function (default 1)
  --budget-s B     stop repeating a function once it has used B seconds in all (default: no limit)
  --timeout-s T    cap on one compute call (default 60)
  --mem-gb G       cap on the worker's address space (default 8)
  --only I,J,...   only these function indices
  --jobs N         N workers at once. For collecting results only: timings taken with more than one
                   job are disturbed by the neighbours (default 1)

A function that exceeds a cap is reported as `X timeout` or `X memory`, never dropped.";

/// The settings a worker needs.
#[derive(Clone, Debug)]
pub struct Config {
    pub bundle: String,
    pub algo: String,
    pub repeat: u32,
    pub budget: Duration,
    pub timeout: Duration,
    pub mem_bytes: u64,
    pub phases: bool,
}

pub fn algorithm(name: &str) -> Option<Algorithm> {
    Some(match name {
        "naive" => Algorithm::Naive,
        "opt" => Algorithm::DatafrogOpt,
        "hybrid" => Algorithm::Hybrid,
        "li" => Algorithm::LocationInsensitive,
        _ => return None,
    })
}

/// How long the engine spent in each of its phases, in nanoseconds.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Phases {
    pub init: u64,
    pub liveness: u64,
    pub location_insensitive: u64,
    pub borrowck: u64,
}

/// One function's outcome, as reported by a worker.
#[derive(Clone, Debug)]
pub struct Measured {
    pub outcome: Outcome,
    pub ns: u64,
    pub phases: Phases,
}

fn create(path: Option<&str>) -> Option<BufWriter<File>> {
    path.map(|p| BufWriter::new(File::create(p).or_die(p)))
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some(worker::FLAG) {
        return worker::main();
    }
    let options = [
        "--algo", "--results", "--times", "--phases", "--repeat", "--budget-s", "--timeout-s",
        "--mem-gb", "--only", "--jobs",
    ];
    let args = Args::from_env(USAGE, &options, &[]);
    let [bundle] = &args.positional[..] else { die("expected exactly one bundle") };
    let algo = args.get("--algo").unwrap_or_else(|| die("missing --algo"));
    if algorithm(algo).is_none() {
        die(format!("unknown algorithm {algo}"));
    }
    let seconds = |option: &str, default: f64| {
        Duration::try_from_secs_f64(args.get_or(option, default)).or_die(option)
    };
    let config = Config {
        bundle: bundle.clone(),
        algo: algo.to_string(),
        repeat: args.get_or("--repeat", 1u32).max(1),
        budget: seconds("--budget-s", 1e9),
        timeout: seconds("--timeout-s", 60.0),
        mem_bytes: (args.get_or("--mem-gb", 8.0f64) * (1u64 << 30) as f64) as u64,
        phases: args.get("--phases").is_some(),
    };
    let jobs = args.get_or("--jobs", 1usize).max(1);
    if jobs > 1 && (args.get("--times").is_some() || config.phases) {
        eprintln!("warning: timings taken with --jobs {jobs} are not comparable to single-threaded ones");
    }

    let mut entries = open_bundle(bundle).and_then(|mut b| b.entries()).or_die(bundle);
    if let Some(list) = args.get("--only") {
        let mut wanted: Vec<usize> =
            list.split(',').map(|i| i.trim().parse().or_die("--only")).collect();
        wanted.sort_unstable();
        entries.retain(|e| wanted.binary_search(&e.index).is_ok());
    }

    let mut results = create(args.get("--results"));
    let mut times = create(args.get("--times"));
    let mut phases = create(args.get("--phases"));
    if let Some(out) = &mut times {
        writeln!(out, "index,name,points,origins,loans,vars,paths,tuples,ns").or_die("--times");
    }
    if let Some(out) = &mut phases {
        writeln!(out, "index,name,total_ns,init_ns,liveness_ns,li_ns,borrowck_ns,other_ns")
            .or_die("--phases");
    }

    let mut skipped: BTreeMap<String, usize> = BTreeMap::new();
    let (mut total_ns, mut with_errors) = (0u64, 0usize);
    supervise::run(&config, &entries, jobs, |entry, measured| {
        let (index, name) = (entry.index, csv_field(&entry.name));
        let ns = match &measured.outcome {
            Outcome::Skipped(reason) => {
                *skipped.entry(reason.clone()).or_default() += 1;
                reason.clone()
            }
            Outcome::Done(result) => {
                with_errors += !result.is_empty() as usize;
                total_ns += measured.ns;
                measured.ns.to_string()
            }
        };
        if let Some(out) = &mut times {
            let (c, tuples) = (entry.counts, entry.tuples());
            writeln!(
                out,
                "{index},{name},{},{},{},{},{},{tuples},{ns}",
                c.points, c.origins, c.loans, c.vars, c.paths
            )
            .or_die("--times");
        }
        if let Some(out) = &mut phases {
            let columns = match &measured.outcome {
                Outcome::Skipped(_) => ",,,,".to_string(),
                Outcome::Done(_) => {
                    let p = measured.phases;
                    let known = p.init + p.liveness + p.location_insensitive + p.borrowck;
                    let other = measured.ns.saturating_sub(known);
                    let (init, liveness) = (p.init, p.liveness);
                    format!("{init},{liveness},{},{},{other}", p.location_insensitive, p.borrowck)
                }
            };
            writeln!(out, "{index},{name},{ns},{columns}").or_die("--phases");
        }
        if let Some(out) = &mut results {
            let record = vph::results::Record {
                index,
                name: entry.name.clone(),
                outcome: measured.outcome,
            };
            record.write(out).or_die("--results");
        }
    });
    for (file, what) in [(results, "--results"), (times, "--times"), (phases, "--phases")] {
        if let Some(mut file) = file {
            file.flush().or_die(what);
        }
    }

    let skipped_total: usize = skipped.values().sum();
    println!(
        "{algo}: {} functions, {:.6} s in compute, {with_errors} with errors, {skipped_total} skipped{}",
        entries.len(),
        total_ns as f64 / 1e9,
        skipped.iter().map(|(why, n)| format!(" [{n} {why}]")).collect::<String>()
    );
}
