//! `stat <bundle>`: per-relation totals and size percentiles.

use vph::cli::{die, percentile, Args, OrDie};
use vph::format::{open_bundle, FnEntry, RELATIONS};

const USAGE: &str = "usage: stat <bundle> [--top N] [--markdown]

Prints how many tuples each relation holds over the whole bundle, percentiles of the function sizes
and the N largest functions (default 10).";

fn row(cells: &[String], widths: &[usize], markdown: bool) {
    let cells: Vec<String> = cells
        .iter()
        .zip(widths)
        .enumerate()
        .map(|(i, (c, &w))| if i == 0 { format!("{c:<w$}") } else { format!("{c:>w$}") })
        .collect();
    if markdown {
        println!("| {} |", cells.join(" | "));
    } else {
        println!("{}", cells.join("  "));
    }
}

fn table(header: &[&str], rows: Vec<Vec<String>>, markdown: bool) {
    let header: Vec<String> = header.iter().map(|s| s.to_string()).collect();
    let widths: Vec<usize> = (0..header.len())
        .map(|i| rows.iter().map(|r| r[i].len()).chain([header[i].len(), 3]).max().unwrap())
        .collect();
    row(&header, &widths, markdown);
    if markdown {
        let rule: Vec<String> = widths
            .iter()
            .enumerate()
            .map(|(i, &w)| if i == 0 { "-".repeat(w) } else { "-".repeat(w - 1) + ":" })
            .collect();
        row(&rule, &widths, true);
    }
    for r in &rows {
        row(r, &widths, markdown);
    }
    println!();
}

fn main() {
    let args = Args::from_env(USAGE, &["--top"], &["--markdown"]);
    let [bundle] = &args.positional[..] else { die("expected exactly one bundle") };
    let markdown = args.has("--markdown");
    let entries = open_bundle(bundle).and_then(|mut b| b.entries()).or_die(bundle);
    let total: usize = entries.iter().map(FnEntry::tuples).sum();
    println!("{bundle}: {} functions, {total} tuples\n", entries.len());

    let rows = RELATIONS
        .iter()
        .enumerate()
        .map(|(i, (name, _))| {
            let sum: usize = entries.iter().map(|e| e.lens[i]).sum();
            let max = entries.iter().map(|e| e.lens[i]).max().unwrap_or(0);
            let nonempty = entries.iter().filter(|e| e.lens[i] != 0).count();
            let share = 100.0 * sum as f64 / total.max(1) as f64;
            vec![
                name.to_string(),
                sum.to_string(),
                format!("{share:.1}%"),
                nonempty.to_string(),
                max.to_string(),
            ]
        })
        .collect();
    table(&["relation", "tuples", "share", "functions with any", "largest"], rows, markdown);

    let sizes: [(&str, fn(&FnEntry) -> usize); 6] = [
        ("points", |e| e.counts.points as usize),
        ("origins", |e| e.counts.origins as usize),
        ("loans", |e| e.counts.loans as usize),
        ("vars", |e| e.counts.vars as usize),
        ("paths", |e| e.counts.paths as usize),
        ("tuples", FnEntry::tuples),
    ];
    let rows = sizes
        .iter()
        .map(|(name, size)| {
            let mut v: Vec<usize> = entries.iter().map(size).collect();
            v.sort_unstable();
            let mean = v.iter().sum::<usize>() as f64 / v.len().max(1) as f64;
            let mut cells = vec![name.to_string(), format!("{mean:.1}")];
            cells.extend([50.0, 90.0, 99.0, 99.9, 100.0].map(|p| percentile(&v, p).to_string()));
            cells
        })
        .collect();
    table(&["per function", "mean", "p50", "p90", "p99", "p99.9", "max"], rows, markdown);

    let mut largest: Vec<&FnEntry> = entries.iter().collect();
    largest.sort_by_key(|e| (std::cmp::Reverse(e.tuples()), e.index));
    let rows = largest
        .iter()
        .take(args.get_or("--top", 10))
        .map(|e| {
            let c = e.counts;
            let mut cells = vec![e.name.clone(), e.index.to_string(), e.tuples().to_string()];
            cells.extend([c.points, c.origins, c.loans, c.vars, c.paths].map(|n| n.to_string()));
            cells
        })
        .collect();
    let header = ["largest functions", "index", "tuples", "points", "origins", "loans", "vars", "paths"];
    table(&header, rows, markdown);
}
