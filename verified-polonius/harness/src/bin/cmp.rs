//! `cmp <a.res> <b.res>`: compares two result files function by function.

use std::collections::BTreeSet;
use std::fs::File;
use std::io::BufReader;
use std::process::exit;

use vph::cli::{die, Args, OrDie};
use vph::results::{read_results, FnResult, Outcome, Record};

const USAGE: &str = "usage: cmp <a.res> <b.res> [--show N]

Compares two result files (docs/FORMAT.md, section 2) function by function. Functions marked X on
either side were not decided there; they are counted separately and are not differences.

  --show N   print at most N differing functions (default 10)

Exit status: 0 no difference, 1 at least one difference, 2 unusable input.";

/// Most differing lines printed per function.
const LINES: usize = 12;

fn load(path: &str) -> Vec<Record> {
    let records = read_results(BufReader::new(File::open(path).or_die(path))).or_die(path);
    for r in &records {
        if let Outcome::Done(result) = &r.outcome {
            if !result.is_normalized() {
                let (index, name) = (r.index, &r.name);
                die(format!("{path}: function {index} ({name}): lines are not sorted and unique"));
            }
        }
    }
    records
}

/// The lines only one side has, marked with the side.
fn describe(a: &FnResult, b: &FnResult) -> Vec<String> {
    let (a, b) = (a.to_lines(), b.to_lines());
    let (a_set, b_set): (BTreeSet<&str>, BTreeSet<&str>) = (a.lines().collect(), b.lines().collect());
    let only_a = a.lines().filter(|l| !b_set.contains(l)).map(|l| format!("  only in a: {l}"));
    let only_b = b.lines().filter(|l| !a_set.contains(l)).map(|l| format!("  only in b: {l}"));
    only_a.chain(only_b).collect()
}

fn main() {
    let args = Args::from_env(USAGE, &["--show"], &[]);
    let [a_path, b_path] = &args.positional[..] else { die("expected two result files") };
    let show = args.get_or("--show", 10usize);
    let (a, b) = (load(a_path), load(b_path));

    let (mut same, mut different) = (0usize, 0usize);
    let (mut skipped_a, mut skipped_b, mut skipped_both) = (0usize, 0usize, 0usize);
    if a.len() != b.len() {
        println!("a has {} functions, b has {}", a.len(), b.len());
        different += a.len().abs_diff(b.len());
    }
    for (x, y) in a.iter().zip(&b) {
        if (x.index, &x.name) != (y.index, &y.name) {
            println!("a has {} {} where b has {} {}", x.index, x.name, y.index, y.name);
            println!("the files do not list the same functions; stopping here");
            exit(1);
        }
        match (&x.outcome, &y.outcome) {
            (Outcome::Skipped(_), Outcome::Skipped(_)) => skipped_both += 1,
            (Outcome::Skipped(_), _) => skipped_a += 1,
            (_, Outcome::Skipped(_)) => skipped_b += 1,
            (Outcome::Done(p), Outcome::Done(q)) if p == q => same += 1,
            (Outcome::Done(p), Outcome::Done(q)) => {
                different += 1;
                if different <= show {
                    let lines = describe(p, q);
                    println!("DIFFERENT {} {} ({} lines)", x.index, x.name, lines.len());
                    for line in lines.iter().take(LINES) {
                        println!("{line}");
                    }
                    if lines.len() > LINES {
                        println!("  ...");
                    }
                }
            }
        }
    }
    println!(
        "{same} functions agree, {different} differ; not compared: {skipped_a} skipped in a only, \
         {skipped_b} in b only, {skipped_both} in both"
    );
    exit((different != 0) as i32);
}
