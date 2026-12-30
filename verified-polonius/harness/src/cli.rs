//! Command-line and CSV helpers. Kept tiny because the harness has no dependencies of its own.

use std::borrow::Cow;
use std::collections::HashMap;
use std::process::exit;
use std::str::FromStr;

/// Parsed arguments: positional ones, `--option VALUE` pairs and `--switch`es.
#[derive(Debug, Default)]
pub struct Args {
    pub positional: Vec<String>,
    options: HashMap<String, String>,
    switches: Vec<String>,
}

impl Args {
    /// Parses the process arguments; prints `usage` and exits on `--help` or a mistake.
    pub fn from_env(usage: &str, options: &[&str], switches: &[&str]) -> Args {
        Args::parse(std::env::args().skip(1), options, switches).unwrap_or_else(|message| {
            if !message.is_empty() {
                eprintln!("error: {message}\n");
            }
            eprintln!("{usage}");
            exit(if message.is_empty() { 0 } else { 2 })
        })
    }

    fn parse(
        args: impl IntoIterator<Item = String>,
        options: &[&str],
        switches: &[&str],
    ) -> Result<Args, String> {
        let mut parsed = Args::default();
        let mut args = args.into_iter();
        while let Some(arg) = args.next() {
            if arg == "--help" || arg == "-h" {
                return Err(String::new());
            } else if options.contains(&arg.as_str()) {
                let value = args.next().ok_or_else(|| format!("{arg} needs a value"))?;
                parsed.options.insert(arg, value);
            } else if switches.contains(&arg.as_str()) {
                parsed.switches.push(arg);
            } else if arg.starts_with('-') && arg.len() > 1 {
                return Err(format!("unknown option {arg}"));
            } else {
                parsed.positional.push(arg);
            }
        }
        Ok(parsed)
    }

    pub fn get(&self, option: &str) -> Option<&str> {
        self.options.get(option).map(String::as_str)
    }

    /// The option's value, or `default` if it was not given; exits if it cannot be parsed.
    pub fn get_or<T: FromStr>(&self, option: &str, default: T) -> T {
        match self.get(option) {
            None => default,
            Some(text) => text
                .parse()
                .unwrap_or_else(|_| die(format!("cannot understand {option} {text}"))),
        }
    }

    pub fn has(&self, switch: &str) -> bool {
        self.switches.iter().any(|s| s == switch)
    }
}

/// Prints an error and exits with status 2.
pub fn die(message: impl std::fmt::Display) -> ! {
    eprintln!("error: {message}");
    exit(2)
}

/// Unwraps a result, or exits with a message saying which file or step failed.
pub trait OrDie<T> {
    fn or_die(self, what: &str) -> T;
}

impl<T, E: std::fmt::Display> OrDie<T> for Result<T, E> {
    fn or_die(self, what: &str) -> T {
        self.unwrap_or_else(|e| die(format!("{what}: {e}")))
    }
}

/// Quotes a CSV field if it needs it.
pub fn csv_field(text: &str) -> Cow<'_, str> {
    if text.contains([',', '"', '\n']) {
        Cow::Owned(format!("\"{}\"", text.replace('"', "\"\"")))
    } else {
        Cow::Borrowed(text)
    }
}

/// Splits one CSV line written with [`csv_field`].
pub fn csv_split(line: &str) -> Vec<String> {
    let mut fields = vec![String::new()];
    let mut quoted = false;
    let mut chars = line.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' if quoted && chars.peek() == Some(&'"') => {
                chars.next();
                fields.last_mut().unwrap().push('"');
            }
            '"' => quoted = !quoted,
            ',' if !quoted => fields.push(String::new()),
            c => fields.last_mut().unwrap().push(c),
        }
    }
    fields
}

/// The `p`-th percentile (nearest rank) of an ascending slice.
pub fn percentile<T: Copy + Default>(sorted: &[T], p: f64) -> T {
    if sorted.is_empty() {
        return T::default();
    }
    let rank = (p / 100.0 * sorted.len() as f64).ceil() as usize;
    sorted[rank.clamp(1, sorted.len()) - 1]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn csv_round_trip() {
        for name in ["plain", "a,b", "say \"hi\"", "\"", ",", ""] {
            let line = format!("1,{},2", csv_field(name));
            assert_eq!(csv_split(&line), ["1", name, "2"]);
        }
    }

    #[test]
    fn percentiles_use_the_nearest_rank() {
        let v: Vec<u32> = (1..=100).collect();
        assert_eq!((percentile(&v, 50.0), percentile(&v, 99.0), percentile(&v, 100.0)), (50, 99, 100));
        assert_eq!((percentile(&[7u32], 1.0), percentile::<u32>(&[], 50.0)), (7, 0));
    }

    #[test]
    fn arguments() {
        let parse = |line: &str| {
            Args::parse(line.split_whitespace().map(String::from), &["--k"], &["--fast"])
        };
        let a = parse("x --k 3 --fast y").unwrap();
        assert_eq!(a.positional, ["x", "y"]);
        assert_eq!((a.get_or("--k", 1), a.has("--fast")), (3, true));
        assert!(parse("--k").is_err());
        assert!(parse("--what").is_err());
    }
}
