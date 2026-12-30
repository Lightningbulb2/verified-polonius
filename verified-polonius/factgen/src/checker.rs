//! Runs the Lean checker, as a separate process with a memory limit and a time limit.

use crate::facts::{self, Facts};
use crate::input::Input;
use crate::oracle::Answer;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reply {
    Answer(Answer),
    /// `none`: the checker says that some id is out of range.
    Refused,
    /// The process ended or had to be stopped; how, and what it wrote to stderr.
    Died(String),
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub memory_kb: u64,
    pub time: Duration,
}

/// `program args..` under a limit on its address space.
fn limited(program: &Path, limits: Limits) -> Command {
    let mut command = Command::new("sh");
    command
        .args(["-c", "ulimit -v \"$1\" && ulimit -c 0 && shift && exec \"$@\"", "sh"])
        .arg(limits.memory_kb.to_string())
        .arg(program);
    command
}

/// A running `vpraw` (see `vpraw/vpraw.c`). It is started when needed and again after it died.
pub struct Checker {
    program: PathBuf,
    limits: Limits,
    running: Option<Running>,
    /// How often each branch ran for the last function (`vpraw-cov` only, otherwise empty).
    pub coverage: Vec<u8>,
    /// Also from `vpraw-cov`: how many origins mattered in the exact stage, and their slots.
    pub members: u32,
    pub slots: u32,
    counts_branches: bool,
}

struct Running {
    child: Arc<Mutex<Child>>,
    stdin: ChildStdin,
    stdout: ChildStdout,
    /// Milliseconds after `started` at which the watchdog kills the child; 0: not waiting.
    deadline: Arc<AtomicU64>,
    started: Instant,
}

impl Checker {
    pub fn new(program: &Path, limits: Limits) -> Checker {
        Checker {
            program: program.to_path_buf(),
            limits,
            running: None,
            coverage: Vec::new(),
            members: 0,
            slots: 0,
            counts_branches: false,
        }
    }

    /// For `vpraw-cov`, which sends its table of branches after each answer.
    pub fn counting(program: &Path, limits: Limits) -> Checker {
        let mut checker = Checker::new(program, limits);
        checker.counts_branches = true;
        checker
    }

    fn start(&self) -> Running {
        let mut child = limited(&self.program, self.limits)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot run {}: {e}", self.program.display()));
        let (stdin, stdout) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
        let child = Arc::new(Mutex::new(child));
        let deadline = Arc::new(AtomicU64::new(0));
        let started = Instant::now();
        let (weak, watched) = (Arc::downgrade(&child), deadline.clone());
        std::thread::spawn(move || loop {
            std::thread::sleep(Duration::from_millis(100));
            let Some(child) = weak.upgrade() else { break };
            let at = watched.load(Ordering::SeqCst);
            if at != 0 && started.elapsed().as_millis() as u64 > at {
                let _ = child.lock().unwrap().kill();
                break;
            }
        });
        Running { child, stdin, stdout, deadline, started }
    }

    pub fn check(&mut self, input: &Input) -> Reply {
        if self.running.is_none() {
            self.running = Some(self.start());
        }
        let r = self.running.as_mut().unwrap();
        let give_up = r.started.elapsed() + self.limits.time;
        r.deadline.store((give_up.as_millis() as u64).max(1), Ordering::SeqCst);
        let counts_branches = self.counts_branches;
        let (coverage, members, slots) = (&mut self.coverage, &mut self.members, &mut self.slots);
        let result = (|| {
            r.stdin.write_all(&input.request())?;
            let mut table = || {
                let mut length = [0; 4];
                r.stdout.read_exact(&mut length)?;
                let mut bytes = vec![0; u32::from_le_bytes(length) as usize];
                r.stdout.read_exact(&mut bytes)?;
                std::io::Result::Ok(bytes)
            };
            let answer = table()?;
            if counts_branches {
                *coverage = table()?;
                let mut number = || {
                    let at = coverage.len() - 4;
                    u32::from_le_bytes(coverage.split_off(at).try_into().unwrap())
                };
                (*slots, *members) = (number(), number());
            }
            std::io::Result::Ok(answer)
        })();
        r.deadline.store(0, Ordering::SeqCst);
        match result {
            Ok(bytes) => decode(&bytes),
            Err(_) => {
                let late = r.started.elapsed() > give_up;
                let how = self.stop().unwrap_err();
                Reply::Died(if late { format!("no answer after {:?}", self.limits.time) } else { how })
            }
        }
    }

    /// Ends the process. An error says how it ended if that was not the normal way, or what it wrote
    /// to stderr.
    pub fn stop(&mut self) -> Result<(), String> {
        let Some(Running { child, stdin, stdout, .. }) = self.running.take() else { return Ok(()) };
        drop((stdin, stdout));
        let mut child = child.lock().unwrap();
        let mut said = String::new();
        if let Some(mut stderr) = child.stderr.take() {
            let mut bytes = Vec::new();
            let _ = stderr.read_to_end(&mut bytes);
            said = String::from_utf8_lossy(&bytes).trim().chars().take(500).collect();
        }
        let status = child.wait().map_err(|e| e.to_string())?;
        if status.success() && said.is_empty() { Ok(()) } else { Err(format!("{status}: {said}")) }
    }
}

impl Drop for Checker {
    fn drop(&mut self) {
        let _ = self.stop();
    }
}

/// The encoding of `lean/VP/Ffi.lean`.
fn decode(bytes: &[u8]) -> Reply {
    let words: Vec<u32> =
        bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    if words == [1] {
        return Reply::Refused;
    }
    let mut at = 1;
    let mut table = |arity: usize| -> Option<Vec<&[u32]>> {
        let n = *words.get(at)? as usize;
        let rows = words.get(at + 1..at + 1 + n * arity)?;
        at += 1 + n * arity;
        Some(rows.chunks_exact(arity).collect())
    };
    let answer = (|| {
        Some(Answer {
            errors: table(2)?.iter().map(|r| (r[1], r[0])).collect(),
            subset_errors: table(3)?.iter().map(|r| (r[2], r[0], r[1])).collect(),
            move_errors: table(2)?.iter().map(|r| (r[1], r[0])).collect(),
        })
    })();
    match answer {
        Some(answer) if words[0] == 0 && at == words.len() => Reply::Answer(answer),
        _ => Reply::Died(format!("garbled answer: {:?}", &words[..words.len().min(20)])),
    }
}

/// Runs `vpcheck` on a bundle in `dir`. An error says how the run failed as a whole.
pub fn run_vpcheck(
    program: &Path,
    limits: Limits,
    dir: &Path,
    functions: &[Facts],
) -> Result<Vec<Reply>, String> {
    let (bundle, results) = (dir.join("in.vpb"), dir.join("out.res"));
    std::fs::write(&bundle, facts::write_bundle(functions)).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&results);
    let status = run_limited(program, limits, &[&bundle, Path::new("--results"), &results])?;
    if status != "exit status: 0: " {
        return Err(status);
    }
    let text = std::fs::read_to_string(&results).map_err(|e| e.to_string())?;
    parse_results(&text, functions)
}

/// Runs a program to its end, or for as long as it may; returns its status and stderr.
pub fn run_limited(program: &Path, limits: Limits, args: &[&Path]) -> Result<String, String> {
    let mut child = limited(program, limits)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {}: {e}", program.display()))?;
    let started = Instant::now();
    let mut stderr = child.stderr.take().unwrap();
    let reader = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = stderr.read_to_end(&mut bytes);
        String::from_utf8_lossy(&bytes).trim().chars().take(500).collect::<String>()
    });
    let mut pause = Duration::from_micros(200);
    loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            return Ok(format!("{status}: {}", reader.join().unwrap()));
        }
        if started.elapsed() > limits.time {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("not finished after {:?}", limits.time));
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(20));
    }
}

/// Reads a result file (`docs/FORMAT.md` section 2), which must list exactly these functions.
fn parse_results(text: &str, functions: &[Facts]) -> Result<Vec<Reply>, String> {
    let mut out: Vec<Reply> = Vec::new();
    let mut last = String::new();
    for line in text.lines() {
        let err = || format!("unexpected line in the results: {line}");
        let (tag, rest) = line.split_once(' ').ok_or_else(err)?;
        if tag == "F" {
            let i = out.len();
            if functions.get(i).map(|f| format!("{i} {}", f.name)).as_deref() != Some(rest) {
                return Err(err());
            }
            out.push(Reply::Answer(Answer::default()));
            last.clear();
            continue;
        }
        let reply = out.last_mut().ok_or_else(err)?;
        if line == "X malformed" {
            *reply = Reply::Refused;
            continue;
        }
        let Reply::Answer(answer) = reply else { return Err(err()) };
        let n: Vec<u32> =
            rest.split(' ').map(|w| w.parse().map_err(|_| err())).collect::<Result<_, _>>()?;
        // Sorted and without repetitions, as the format demands.
        let new = match (tag, &n[..]) {
            ("E", &[p, l]) => {
                let new = answer.errors.last().is_none_or(|x| *x < (p, l));
                answer.errors.insert((p, l));
                new && !matches!(last.as_str(), "S" | "M")
            }
            ("S", &[p, a, b]) => {
                let new = answer.subset_errors.last().is_none_or(|x| *x < (p, a, b));
                answer.subset_errors.insert((p, a, b));
                new && last != "M"
            }
            ("M", &[p, m]) => {
                let new = answer.move_errors.last().is_none_or(|x| *x < (p, m));
                answer.move_errors.insert((p, m));
                new
            }
            _ => return Err(err()),
        };
        if !new {
            return Err(format!("results out of order: {line}"));
        }
        last = tag.to_string();
    }
    if out.len() != functions.len() {
        return Err(format!("results for {} of {} functions", out.len(), functions.len()));
    }
    Ok(out)
}
