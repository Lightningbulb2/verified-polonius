//! `gen <kind> --seed N --count K --size S [--start I] [-o out.vpb]`: writes generated facts as a
//! bundle, or as readable text when the output ends in `.txt` or `--text` is given. The text of a
//! `mir` function starts with the program it came from.

use factgen::{facts, instance, source, KINDS};
use std::io::Write;

fn main() {
    if let Err(message) = run() {
        eprintln!("gen: {message}");
        std::process::exit(1);
    }
}

fn run() -> Result<(), String> {
    let kinds: Vec<&str> = KINDS.iter().map(|k| k.0).collect();
    let usage = format!(
        "usage: gen <{}> [--seed N] [--start I] [--count K] [--size S] [--text] [-o FILE]",
        kinds.join("|")
    );
    let (mut kind, mut out) = (None, None);
    let (mut seed, mut start, mut count, mut size, mut text) = (1u64, 0u64, 1u64, None, false);
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut value = || args.next().ok_or(format!("`{arg}` needs a value\n{usage}"));
        let number = |s: String| s.parse::<u64>().map_err(|_| format!("bad number `{s}`"));
        match arg.as_str() {
            "--seed" => seed = number(value()?)?,
            "--start" => start = number(value()?)?,
            "--count" => count = number(value()?)?,
            "--size" => size = Some(number(value()?)? as u32),
            "--text" => text = true,
            "-o" => out = Some(value()?),
            _ if kind.is_none() && kinds.contains(&arg.as_str()) => kind = Some(arg),
            _ => return Err(usage),
        }
    }
    let kind = kind.ok_or(usage)?;
    let size = size.unwrap_or(KINDS.iter().find(|k| k.0 == kind).unwrap().1);

    let text = text || out.as_ref().is_some_and(|o| o.ends_with(".txt"));
    let bytes = if text {
        (start..start + count)
            .map(|i| {
                let source = source(&kind, seed, i, size);
                let source: String = source.lines().map(|line| format!("# {line}\n")).collect();
                source + &instance(&kind, seed, i, size).to_text()
            })
            .collect::<String>()
            .into_bytes()
    } else {
        let functions: Vec<facts::Facts> =
            (start..start + count).map(|i| instance(&kind, seed, i, size)).collect();
        facts::write_bundle(&functions)
    };
    match out {
        Some(file) => std::fs::write(&file, bytes).map_err(|e| format!("{file}: {e}")),
        None => std::io::stdout().write_all(&bytes).map_err(|e| e.to_string()),
    }
}
