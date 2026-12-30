//! Adversarial test inputs and an independent reference evaluator for the Polonius rules.
//! See `README.md`.

pub mod checker;
pub mod corrupt;
pub mod coverage;
pub mod evolve;
pub mod exh;
pub mod facts;
pub mod features;
pub mod fz;
pub mod input;
pub mod malformed;
pub mod mir;
pub mod mirgen;
pub mod mutants;
pub mod oracle;
pub mod pairs;
pub mod raw;
pub mod results;
pub mod rng;
pub mod scenarios;
pub mod shrink;
pub mod tiny;

#[cfg(feature = "engines")]
pub mod compare;
#[cfg(feature = "engines")]
pub mod engine;

use facts::Facts;
use rng::Rng;

/// Every kind `instance` understands, with its default size.
pub const KINDS: &[(&str, u32)] = &[
    ("tiny", 4),
    ("raw", 12),
    ("mir", 10),
    ("exh1", 0),
    ("exh2", 0),
    ("exh3", 0),
    ("exh4", 0),
    ("exh5", 0),
    ("exh6", 0),
    ("exh7", 0),
    ("exh8", 0),
    // These choose their own sizes.
    ("fz-mix", 0),
    ("fz-line", 0),
    ("fz-rows", 0),
    ("fz-slots", 0),
    ("fz-wide", 0),
    ("fz-many", 0),
];

/// Instance number `index` of a kind. A pure function of its arguments.
pub fn instance(kind: &str, seed: u64, index: u64, size: u32) -> Facts {
    let mut rng = Rng::for_instance(kind, seed, index);
    let mut f = match kind {
        "tiny" => tiny::tiny(&mut rng, size),
        "raw" => raw::raw(&mut rng, size),
        "mir" => mirgen::mir(&mut rng, size),
        _ if kind.starts_with("fz-") => {
            let mut f = match kind {
                "fz-mix" => fz::mix(&mut rng),
                "fz-line" => fz::line(&mut rng),
                "fz-rows" => fz::rows(&mut rng),
                "fz-slots" => fz::slots(&mut rng),
                "fz-wide" => fz::wide(&mut rng),
                "fz-many" => fz::many(&mut rng),
                _ => panic!("unknown kind `{kind}`"),
            };
            fz::disturb(&mut rng, &mut f);
            f
        }
        _ => {
            let family = exh::FAMILIES
                .iter()
                .position(|(name, _)| *name == kind)
                .unwrap_or_else(|| panic!("unknown kind `{kind}`"));
            exh::instance(family, index)
        }
    };
    if !kind.starts_with("exh") {
        pairs::use_pairs(&mut Rng::for_instance(&format!("{kind}-pairs"), seed, index), &mut f);
    }
    f.name = format!("{kind}-{seed}-{index}");
    f
}

/// The program an instance came from, if it came from one.
pub fn source(kind: &str, seed: u64, index: u64, size: u32) -> String {
    match kind {
        "mir" => mir::show(&mirgen::random_body(&mut Rng::for_instance(kind, seed, index), size)),
        _ => String::new(),
    }
}
