//! Damaged bundle files for `vpcheck`, and what must happen with them.

use crate::facts::{self, relations_in, Facts, RELATIONS};
use crate::instance;
use crate::rng::Rng;

/// A bundle of a few small functions with one or two pieces of damage.
pub fn damaged_bundle(seed: u64, index: u64) -> Vec<u8> {
    let mut rng = Rng::for_instance("bundle", seed, index);
    let functions: Vec<Facts> = (0..rng.range(1, 4))
        .map(|_| {
            let kind = rng.pick(&["fz-mix", "fz-line", "fz-rows"]);
            instance(kind, rng.next(), 0, 0)
        })
        .collect();
    let mut bytes = facts::write_bundle(&functions);
    for _ in 0..rng.range(1, 2) {
        damage(&mut rng, &mut bytes);
    }
    bytes
}

fn damage(rng: &mut Rng, bytes: &mut Vec<u8>) {
    if bytes.len() < 12 {
        return;
    }
    let size = bytes.len() as u32;
    let word = |rng: &mut Rng| 4 * rng.below(size / 4) as usize;
    let read = |bytes: &[u8], at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    match rng.weighted(&[25, 45, 10, 10, 10]) {
        0 => bytes.truncate(rng.below(size) as usize),
        1 => {
            let (at, other) = (word(rng), word(rng));
            let old = read(bytes, at);
            let new = match rng.below(9) {
                0 => 0,
                1 => old.wrapping_add(1),
                2 => old.wrapping_sub(1),
                3 => 1 << 31,
                4 => u32::MAX,
                5 => u32::MAX / 12 + 1, // times 12 this is a little more than 2^32
                6 => 1 << 30,
                7 => read(bytes, other),
                _ => rng.below(70),
            };
            bytes[at..at + 4].copy_from_slice(&new.to_le_bytes());
        }
        2 => bytes[rng.below(size) as usize] ^= 1 << rng.below(8),
        3 => {
            let at = rng.below(size) as usize;
            let end = (at + rng.range(1, 8) as usize).min(bytes.len());
            bytes.drain(at..end);
        }
        _ => {
            let at = rng.below(size) as usize;
            let new: Vec<u8> = (0..rng.range(1, 8)).map(|_| rng.next() as u8).collect();
            bytes.splice(at..at, new);
        }
    }
}

/// Reads a bundle as `docs/FORMAT.md` describes it, whatever the ids are. Returns the functions
/// before the first problem, and the problem.
pub fn read(bytes: &[u8]) -> (Vec<Facts>, Option<String>) {
    let mut out = Vec::new();
    let mut at = 0;
    let problem = read_into(bytes, &mut at, &mut out).err();
    (out, problem)
}

fn read_into(bytes: &[u8], at: &mut usize, out: &mut Vec<Facts>) -> Result<(), String> {
    let take = |at: &mut usize, n: u64| -> Result<&[u8], String> {
        if n > (bytes.len() - *at) as u64 {
            return Err(format!("ends early at byte {at}"));
        }
        *at += n as usize;
        Ok(&bytes[*at - n as usize..*at])
    };
    let word = |at: &mut usize| -> Result<u32, String> {
        Ok(u32::from_le_bytes(take(at, 4)?.try_into().unwrap()))
    };
    let relations = relations_in(word(at)?).ok_or("wrong magic number")?;
    for _ in 0..word(at)? {
        let length = word(at)?;
        let padded = take(at, (length as u64).div_ceil(4) * 4)?;
        let name = std::str::from_utf8(&padded[..length as usize]).unwrap_or("<bad utf-8>");
        let mut f = Facts { name: name.to_string(), ..Facts::default() };
        f.n_points = word(at)?;
        f.n_origins = word(at)?;
        f.n_loans = word(at)?;
        f.n_vars = word(at)?;
        f.n_paths = word(at)?;
        for (r, (_, columns)) in RELATIONS[..relations].iter().enumerate() {
            let rows = word(at)?;
            let table = take(at, rows as u64 * 4 * columns.len() as u64)?;
            let words: Vec<u32> =
                table.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
            f.set_words(r, &words);
        }
        out.push(f);
    }
    Ok(())
}
