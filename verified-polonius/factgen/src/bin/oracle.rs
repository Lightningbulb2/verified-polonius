//! `oracle <bundle> [--results FILE]`: evaluates every function of a bundle with the independent
//! reference evaluator and writes a result file (`docs/FORMAT.md` section 2).
//! `<bundle>` may also be a `.txt` file in the readable form, and `-` is standard input.

use factgen::{facts, oracle, results};
use std::io::Read;

fn main() {
    if let Err(message) = run() {
        eprintln!("oracle: {message}");
        std::process::exit(1);
    }
}

fn run() -> Result<(), String> {
    let mut bundle = None;
    let mut results_file = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--results" => results_file = Some(args.next().ok_or("--results needs a file")?),
            _ if bundle.is_none() => bundle = Some(arg),
            _ => return Err(format!("unexpected argument `{arg}`")),
        }
    }
    let bundle = bundle.ok_or("usage: oracle <bundle> [--results FILE]")?;

    let mut bytes = Vec::new();
    if bundle == "-" {
        std::io::stdin().read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    } else {
        bytes = std::fs::read(&bundle).map_err(|e| format!("{bundle}: {e}"))?;
    }
    let functions = if bundle.ends_with(".txt") {
        facts::parse_text(std::str::from_utf8(&bytes).map_err(|e| e.to_string())?)?
    } else {
        facts::read_bundle(&bytes)?
    };

    let mut out = String::new();
    for (index, f) in functions.iter().enumerate() {
        results::write_block(&mut out, index, &f.name, &oracle::evaluate(f));
    }
    match results_file {
        Some(file) => std::fs::write(&file, out).map_err(|e| format!("{file}: {e}")),
        None => {
            print!("{out}");
            Ok(())
        }
    }
}
