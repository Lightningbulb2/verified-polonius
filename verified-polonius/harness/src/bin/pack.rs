//! `pack <facts-root-dir>... -o out.vpb`: turns `-Znll-facts` dumps into a fact bundle.
//! `pack a.vpb b.vpb... -o out.vpb`: concatenates bundles, or changes their form.

use std::fs::File;
use std::io::BufWriter;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use vph::cli::{die, Args, OrDie};
use vph::dump::{find_functions, read_function};
use vph::format::{encode, open_bundle, BundleWriter, Kind};

const USAGE: &str = "usage: pack <facts-root-dir | bundle.vpb>... -o out.vpb [--jobs N]

Finds every function dumped by `rustc -Znll-facts` below the given directories and writes them to
one bundle, rebuilding rustc's integer ids. Functions are named <root's name>/<path below root> and
sorted by name within each root. Existing bundles are copied. Inputs keep the order of the command
line.

Dumps that are incomplete or do not look like rustc's are listed on stderr and left out; the exit
status is then 1.

  -o FILE    output bundle
  --compact  write the compact form: a pair for each constraint that holds at all points. Without
             this, every constraint is written out for every point, as rustc does it
  --jobs N   reader threads (default 8)";

const KINDS: [Kind; 5] = [Kind::Point, Kind::Origin, Kind::Loan, Kind::Variable, Kind::Path];

struct Packed {
    bytes: Vec<u8>,
    tuples: usize,
    /// (id count, ids in use) per id space
    ids: [(usize, usize); 5],
}

fn pack_one(name: &str, dir: &Path, compact: bool) -> Result<Packed, String> {
    let (mut function, usage) = read_function(dir, name.to_string())?;
    let ids = KINDS.map(|kind| (function.counts.of(kind) as usize, usage.used(kind)));
    if compact {
        function.compact();
    }
    Ok(Packed { bytes: encode(&function, compact), tuples: function.tuples(), ids })
}

/// Reads a batch of functions on several threads, keeping their order.
fn pack_batch(batch: &[(String, PathBuf)], compact: bool, jobs: usize) -> Vec<Result<Packed, String>> {
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::with_capacity(batch.len()));
    std::thread::scope(|scope| {
        for _ in 0..jobs.min(batch.len()) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some((name, dir)) = batch.get(i) else { break };
                let packed = pack_one(name, dir, compact);
                done.lock().unwrap().push((i, packed));
            });
        }
    });
    let mut done = done.into_inner().unwrap();
    done.sort_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, packed)| packed).collect()
}

fn main() {
    let args = Args::from_env(USAGE, &["-o", "--jobs"], &["--compact"]);
    let output = args.get("-o").unwrap_or_else(|| die("missing -o out.vpb"));
    let jobs = args.get_or("--jobs", 8usize).max(1);
    let compact = args.has("--compact");
    if args.positional.is_empty() {
        die("no input given");
    }

    let file = BufWriter::with_capacity(1 << 20, File::create(output).or_die(output));
    let mut writer = BundleWriter::new(file, compact).or_die(output);

    let (mut failed, mut tuples) = (0usize, 0usize);
    let mut ids = [(0usize, 0usize); 5];
    for input in &args.positional {
        if Path::new(input).is_file() {
            let mut bundle = open_bundle(input).or_die(input);
            while let Some(mut function) = bundle.next_fn().or_die(input) {
                if compact { function.compact() } else { function.expand() }
                writer.push(&function).or_die(output);
                tuples += function.tuples();
            }
            continue;
        }
        let functions = find_functions(Path::new(input)).or_die("searching for dumps");
        for batch in functions.chunks(1024) {
            for ((name, _), packed) in batch.iter().zip(pack_batch(batch, compact, jobs)) {
                match packed {
                    Ok(p) => {
                        writer.push_encoded(&p.bytes).or_die(output);
                        tuples += p.tuples;
                        for (total, one) in ids.iter_mut().zip(p.ids) {
                            *total = (total.0 + one.0, total.1 + one.1);
                        }
                    }
                    Err(e) => {
                        failed += 1;
                        eprintln!("LOST {name}: {e}");
                    }
                }
            }
        }
    }
    let count = writer.finish().or_die(output);
    println!("{output}: {count} functions, {tuples} tuples, {failed} dumps lost");
    for (kind, (total, used)) in KINDS.iter().zip(ids).filter(|(_, (total, _))| *total != 0) {
        let share = 100.0 * used as f64 / total.max(1) as f64;
        println!("  {:<8} ids: {total:>12}   in use: {used:>12} ({share:.1}%)", format!("{kind:?}"));
    }
    if failed != 0 {
        std::process::exit(1);
    }
}
