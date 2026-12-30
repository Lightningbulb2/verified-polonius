//! The process that runs the engine.
//!
//! It is started as `official --worker <bundle> <algo> <repeat> <budget ns> <timeout ns> <memory
//! bytes> <phases>` and reads lines `<index> <byte offset> <count>` from stdin, each naming a run of
//! consecutive functions. For every function it prints
//!
//! ```text
//! B                                   about to call the engine
//! T                                   still alive (now and then, between repeats)
//! R <ns> <init> <liveness> <li> <borrowck>
//! E/S/M lines                         as in a result file
//! .                                   end of this function
//! ```
//!
//! `X <reason>` replaces the `R` line for a function that finished but took longer than the cap,
//! and `! <message>` reports a broken bundle. Nothing is written or flushed while the clock runs.

use std::hint::black_box;
use std::io::{self, BufRead, Write};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use polonius_engine::Output;
use vph::cli::OrDie;
use vph::format::open_bundle;
use vph::results::FnResult;

use crate::{algorithm, Config, Phases};

pub const FLAG: &str = "--worker";

impl Config {
    /// The command line that [`Config::from_worker_args`] understands.
    pub fn worker_args(&self) -> Vec<String> {
        vec![
            FLAG.to_string(),
            self.bundle.clone(),
            self.algo.clone(),
            self.repeat.to_string(),
            self.budget.as_nanos().to_string(),
            self.timeout.as_nanos().to_string(),
            self.mem_bytes.to_string(),
            (self.phases as u8).to_string(),
        ]
    }

    fn from_worker_args(mut args: impl Iterator<Item = String>) -> Option<Config> {
        let mut next = || args.next();
        Some(Config {
            bundle: next()?,
            algo: next()?,
            repeat: next()?.parse().ok()?,
            budget: Duration::from_nanos(next()?.parse().ok()?),
            timeout: Duration::from_nanos(next()?.parse().ok()?),
            mem_bytes: next()?.parse().ok()?,
            phases: next()? == "1",
        })
    }
}

/// Caps the address space, so that an allocation beyond it fails and Rust aborts the process.
#[cfg(target_os = "linux")]
fn limit_memory(bytes: u64) {
    #[repr(C)]
    struct RLimit {
        current: u64,
        maximum: u64,
    }
    extern "C" {
        fn setrlimit(resource: i32, limit: *const RLimit) -> i32;
    }
    const RLIMIT_AS: i32 = 9;
    let limit = RLimit { current: bytes, maximum: bytes };
    // SAFETY: `limit` has the layout of `struct rlimit` on 64-bit Linux and outlives the call.
    if unsafe { setrlimit(RLIMIT_AS, &limit) } != 0 {
        vph::cli::die(format!("setrlimit: {}", io::Error::last_os_error()));
    }
}

#[cfg(not(target_os = "linux"))]
fn limit_memory(_bytes: u64) {}

/// Collects the engine's `info!` messages, which carry the duration of each phase.
struct PhaseLogger;

static MESSAGES: Mutex<Vec<(String, String)>> = Mutex::new(Vec::new());

impl log::Log for PhaseLogger {
    fn enabled(&self, metadata: &log::Metadata<'_>) -> bool {
        metadata.level() <= log::Level::Info
    }
    fn log(&self, record: &log::Record<'_>) {
        if self.enabled(record.metadata()) {
            let message = (record.target().to_string(), record.args().to_string());
            MESSAGES.lock().unwrap().push(message);
        }
    }
    fn flush(&self) {}
}

/// Parses what `Duration`'s `Debug` prints, e.g. `1.5ms`.
fn parse_duration(text: &str) -> Option<u64> {
    let unit = text.find(|c: char| !c.is_ascii_digit() && c != '.')?;
    let scale = match &text[unit..] {
        "ns" => 1.0,
        "µs" => 1e3,
        "ms" => 1e6,
        "s" => 1e9,
        _ => return None,
    };
    Some((text[..unit].parse::<f64>().ok()? * scale).round() as u64)
}

fn take_phases() -> Phases {
    let mut phases = Phases::default();
    for (target, message) in MESSAGES.lock().unwrap().drain(..) {
        let ns = message
            .rsplit(' ')
            .next()
            .and_then(parse_duration)
            .unwrap_or_else(|| panic!("no duration in the engine's message {message:?}"));
        match target.rsplit("::").next().unwrap() {
            // Two messages; the second one's timer includes the first.
            "initialization" => phases.init = phases.init.max(ns),
            "liveness" => phases.liveness = ns,
            "location_insensitive" => phases.location_insensitive = ns,
            "naive" | "datafrog_opt" => phases.borrowck = ns,
            other => panic!("message from an unknown phase {other}"),
        }
    }
    phases
}

pub fn main() {
    let args = std::env::args().skip(2);
    let config = Config::from_worker_args(args).ok_or("bad arguments").or_die("worker");
    let algo = algorithm(&config.algo).ok_or("unknown algorithm").or_die("worker");
    if config.phases {
        log::set_logger(&PhaseLogger).or_die("worker");
        log::set_max_level(log::LevelFilter::Info);
    }
    limit_memory(config.mem_bytes);
    let mut bundle = open_bundle(&config.bundle).or_die(&config.bundle);
    let mut out = io::BufWriter::new(io::stdout().lock());
    let gone = "writing to the supervisor";

    for line in io::stdin().lock().lines() {
        let line = line.or_die("reading from the supervisor");
        let fields: Option<Vec<u64>> = line.split(' ').map(|n| n.parse().ok()).collect();
        let Some(&[index, offset, count]) = fields.as_deref() else {
            vph::cli::die(format!("worker: bad request {line:?}"))
        };
        bundle.seek_to(index as usize, offset).or_die(&config.bundle);
        for i in index..index + count {
            let mut function = match bundle.next_fn() {
                Ok(Some(function)) => function,
                Ok(None) => vph::cli::die(format!("worker: no function {i}")),
                Err(e) => {
                    writeln!(out, "! {e}").and_then(|()| out.flush()).or_die(gone);
                    return;
                }
            };
            function.expand();
            writeln!(out, "B").and_then(|()| out.flush()).or_die(gone);

            let mut best = Duration::MAX;
            let mut phases = Phases::default();
            let mut result = FnResult::default();
            let began = Instant::now();
            let mut ticked = began;
            for round in 0..config.repeat {
                let start = Instant::now();
                let output = Output::compute(black_box(&function.facts), algo, false);
                let took = start.elapsed();
                let output = black_box(output);

                if round == 0 {
                    result = FnResult::from_output(&output);
                }
                if config.phases {
                    let these = take_phases();
                    if took < best {
                        phases = these;
                    }
                }
                best = best.min(took);
                if best > config.timeout || began.elapsed() > config.budget {
                    break;
                }
                if ticked.elapsed() > Duration::from_millis(100) {
                    writeln!(out, "T").and_then(|()| out.flush()).or_die(gone);
                    ticked = Instant::now();
                }
            }

            if best > config.timeout {
                writeln!(out, "X timeout\n.").or_die(gone);
            } else {
                let p = phases;
                let ns = best.as_nanos();
                let (init, live, li, check) = (p.init, p.liveness, p.location_insensitive, p.borrowck);
                write!(out, "R {ns} {init} {live} {li} {check}\n{}.\n", result.to_lines()).or_die(gone);
            }
            out.flush().or_die(gone);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn durations_are_parsed_exactly() {
        for ns in [0, 1, 999, 1_000, 12_345, 1_234_567, 999_999_999, 12_345_678_901] {
            let text = format!("{:?}", Duration::from_nanos(ns));
            assert_eq!(parse_duration(&text), Some(ns), "{text}");
        }
        assert_eq!(parse_duration("tuples,"), None);
    }

    #[test]
    fn worker_arguments_round_trip() {
        let config = Config {
            bundle: "a b.vpb".into(),
            algo: "opt".into(),
            repeat: 3,
            budget: Duration::from_millis(1500),
            timeout: Duration::from_secs(60),
            mem_bytes: 1 << 33,
            phases: true,
        };
        let back = Config::from_worker_args(config.worker_args().into_iter().skip(1)).unwrap();
        assert_eq!(format!("{config:?}"), format!("{back:?}"));
    }
}
