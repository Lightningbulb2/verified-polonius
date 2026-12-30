//! Hands functions to worker processes, enforces the caps and puts the answers back in order.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::process::ExitStatusExt;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::time::Duration;

use vph::cli::{die, OrDie};
use vph::format::FnEntry;
use vph::results::{FnResult, Outcome};

use crate::{Config, Measured, Phases};

/// Functions handed to a worker at a time when there are several workers.
const CHUNK: usize = 16;
/// How long a worker may take to load a function, which is not part of the measurement.
const LOADING: Duration = Duration::from_secs(120);
/// Slack before an overdue worker is killed; the worker itself judges close calls.
const GRACE: Duration = Duration::from_millis(500);

/// Runs every entry and calls `report` with the outcomes, in the order of `entries`.
pub fn run(
    config: &Config,
    entries: &[FnEntry],
    jobs: usize,
    mut report: impl FnMut(&FnEntry, Measured),
) {
    let chunk = if jobs == 1 { entries.len().max(1) } else { CHUNK };
    let chunks: Vec<&[FnEntry]> = entries.chunks(chunk).collect();
    let next = AtomicUsize::new(0);
    let (sender, receiver) = channel();
    std::thread::scope(|scope| {
        for _ in 0..jobs.min(chunks.len()) {
            let sender = sender.clone();
            let (chunks, next) = (&chunks, &next);
            scope.spawn(move || {
                let mut worker = None;
                loop {
                    let c = next.fetch_add(1, Ordering::Relaxed);
                    let Some(todo) = chunks.get(c) else { break };
                    run_chunk(config, &mut worker, todo, |i, measured| {
                        sender.send((c * chunk + i, measured)).unwrap();
                    });
                }
                if let Some(worker) = worker {
                    worker.stop();
                }
            });
        }
        drop(sender);
        let mut waiting = BTreeMap::new();
        let mut due = 0;
        for (position, measured) in receiver {
            waiting.insert(position, measured);
            while let Some(measured) = waiting.remove(&due) {
                report(&entries[due], measured);
                due += 1;
            }
        }
        assert_eq!(due, entries.len(), "every function must be accounted for");
    });
}

struct Worker {
    child: Child,
    requests: ChildStdin,
    lines: Receiver<String>,
    errors: std::thread::JoinHandle<String>,
}

/// Why no complete answer arrived.
enum Failure {
    Overdue,
    Died,
}

impl Worker {
    fn start(config: &Config) -> Worker {
        let program = std::env::current_exe().or_die("finding this program");
        let mut child = Command::new(program)
            .args(config.worker_args())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .or_die("starting a worker");
        let requests = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        let mut stderr = child.stderr.take().unwrap();
        let (sender, lines) = channel();
        std::thread::spawn(move || {
            for line in stdout.lines().map_while(Result::ok) {
                if sender.send(line).is_err() {
                    break;
                }
            }
        });
        let errors = std::thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = stderr.read_to_end(&mut bytes);
            String::from_utf8_lossy(&bytes).into_owned()
        });
        Worker { child, requests, lines, errors }
    }

    fn request(&mut self, run: &[FnEntry]) {
        // If the worker is already gone, the next read will notice.
        let _ = writeln!(self.requests, "{} {} {}", run[0].index, run[0].offset, run.len());
    }

    fn line(&self, patience: Duration) -> Result<String, Failure> {
        self.lines.recv_timeout(patience).map_err(|e| match e {
            RecvTimeoutError::Timeout => Failure::Overdue,
            RecvTimeoutError::Disconnected => Failure::Died,
        })
    }

    /// Reads one function's answer.
    fn answer(&self, timeout: Duration) -> Result<Measured, Failure> {
        let mut patience = LOADING;
        let mut measured = Measured {
            outcome: Outcome::Done(FnResult::default()),
            ns: 0,
            phases: Phases::default(),
        };
        loop {
            let line = self.line(patience)?;
            match line.split_at_checked(2).unwrap_or((&line, "")) {
                ("B" | "T", _) => patience = timeout + GRACE,
                (".", _) => return Ok(measured),
                ("! ", message) => die(message),
                ("X ", reason) => {
                    measured.outcome = Outcome::Skipped(reason.to_string());
                    patience = LOADING;
                }
                ("R ", numbers) => {
                    let n: Vec<u64> = numbers.split(' ').map(|n| n.parse().unwrap()).collect();
                    let [ns, init, liveness, location_insensitive, borrowck] = n[..] else {
                        die(format!("worker sent {line:?}"))
                    };
                    measured.ns = ns;
                    measured.phases = Phases { init, liveness, location_insensitive, borrowck };
                    patience = LOADING;
                }
                _ => {
                    let understood = match &mut measured.outcome {
                        Outcome::Done(result) => result.add_line(&line),
                        Outcome::Skipped(_) => false,
                    };
                    if !understood {
                        die(format!("worker sent {line:?}"));
                    }
                }
            }
        }
    }

    /// Lets the worker finish by closing its stdin.
    fn stop(self) {
        let Worker { mut child, requests, .. } = self;
        drop(requests);
        child.wait().or_die("waiting for a worker");
    }

    /// Ends a worker that failed on a function and says why.
    fn bury(self, failure: Failure) -> String {
        let Worker { mut child, errors, .. } = self;
        if let Failure::Overdue = failure {
            child.kill().or_die("stopping a worker");
        }
        let status = child.wait().or_die("waiting for a worker");
        let errors = errors.join().unwrap_or_default();
        if let Failure::Overdue = failure {
            return "timeout".to_string();
        }
        if errors.contains("memory allocation of") {
            return "memory".to_string();
        }
        let last = errors.lines().last().unwrap_or("no message");
        match (status.code(), status.signal()) {
            // The supervisor and the worker disagree about the bundle or the command line.
            (Some(2), _) => die(errors.trim()),
            (_, Some(signal)) => format!("crash signal {signal}: {last}"),
            (code, _) => format!("crash exit {}: {last}", code.unwrap_or(-1)),
        }
    }
}

/// Runs a list of functions, restarting the worker after every one it fails on.
fn run_chunk(
    config: &Config,
    worker: &mut Option<Worker>,
    todo: &[FnEntry],
    mut done: impl FnMut(usize, Measured),
) {
    let mut start = 0;
    while start < todo.len() {
        // A request covers consecutive functions only (`--only` can leave gaps).
        let mut end = start + 1;
        while end < todo.len() && todo[end].index == todo[end - 1].index + 1 {
            end += 1;
        }
        let w = worker.get_or_insert_with(|| Worker::start(config));
        w.request(&todo[start..end]);
        while start < end {
            match worker.as_ref().unwrap().answer(config.timeout) {
                Ok(measured) => done(start, measured),
                Err(failure) => {
                    let reason = worker.take().unwrap().bury(failure);
                    let outcome = Outcome::Skipped(reason);
                    done(start, Measured { outcome, ns: 0, phases: Phases::default() });
                    start += 1;
                    break;
                }
            }
            start += 1;
        }
    }
}
