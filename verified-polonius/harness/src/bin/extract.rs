//! `extract <bundle>`: copies chosen functions into a smaller bundle, or prints their facts.

use std::fs::File;
use std::io::{self, BufWriter, Write};

use vph::cli::{die, Args, OrDie};
use vph::for_each_relation;
use vph::format::{open_bundle, BundleWriter, FnEntry, FnFacts, RELATIONS};

const USAGE: &str = "usage: extract <bundle> [filters] (-o out.vpb | --print)

Copies the functions that pass every filter into a new bundle, keeping their order and names, or
prints their facts as text.

  --only I,J,...     these function indices
  --match TEXT       names containing TEXT
  --min-tuples N     at least N facts
  --max-tuples N     at most N facts
  --every N          every N-th of the functions left by the other filters

  -o FILE            write a bundle
  --print            print the facts, one tuple per line";

fn print(out: &mut impl Write, index: usize, function: &FnFacts) -> io::Result<()> {
    let c = function.counts;
    writeln!(out, "function {index} {}", function.name)?;
    writeln!(
        out,
        "  {} points, {} origins, {} loans, {} vars, {} paths",
        c.points, c.origins, c.loans, c.vars, c.paths
    )?;
    for_each_relation!(ref function.facts, |i, rel| {
        for row in rel {
            // Tuples print their own parentheses, the one-column relation does not.
            let text = format!("{row:?}");
            let text = text.trim_start_matches('(').trim_end_matches(')');
            writeln!(out, "  {}({text})", RELATIONS[i].0)?;
        }
    });
    for (a, b) in &function.everywhere {
        writeln!(out, "  {}({a:?}, {b:?})", RELATIONS[18].0)?;
    }
    Ok(())
}

fn main() {
    let options = ["--only", "--match", "--min-tuples", "--max-tuples", "--every", "-o"];
    let args = Args::from_env(USAGE, &options, &["--print"]);
    let [bundle] = &args.positional[..] else { die("expected exactly one bundle") };
    let only: Option<Vec<usize>> = args
        .get("--only")
        .map(|list| list.split(',').map(|i| i.trim().parse().or_die("--only")).collect());
    let text = args.get("--match").unwrap_or("");
    let sizes = args.get_or("--min-tuples", 0usize)..=args.get_or("--max-tuples", usize::MAX);

    let mut reader = open_bundle(bundle).or_die(bundle);
    let chosen: Vec<FnEntry> = reader
        .entries()
        .or_die(bundle)
        .into_iter()
        .filter(|e| only.as_ref().is_none_or(|o| o.contains(&e.index)))
        .filter(|e| e.name.contains(text) && sizes.contains(&e.tuples()))
        .step_by(args.get_or("--every", 1usize).max(1))
        .collect();

    let mut writer = args.get("-o").map(|path| {
        let file = BufWriter::new(File::create(path).or_die(path));
        BundleWriter::new(file, reader.is_compact()).or_die(path)
    });
    if writer.is_none() && !args.has("--print") {
        die("nothing to do: give -o out.vpb or --print");
    }
    let mut stdout = BufWriter::new(io::stdout().lock());
    for entry in &chosen {
        reader.seek_to(entry.index, entry.offset).or_die(bundle);
        let function = reader.next_fn().or_die(bundle).expect("the entry exists");
        if args.has("--print") {
            print(&mut stdout, entry.index, &function).or_die("printing");
        }
        if let Some(writer) = &mut writer {
            writer.push(&function).or_die("writing the bundle");
        }
    }
    stdout.flush().or_die("printing");
    if let Some(writer) = writer {
        let count = writer.finish().or_die("writing the bundle");
        eprintln!("{count} functions extracted");
    }
}
