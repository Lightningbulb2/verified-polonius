//! `bad`: valid instances with something broken. The checker promises that an answer is always
//! exactly right for the whole rows it was given, and that it refuses only if some id is out of
//! range.

use crate::facts::{Dom, Facts, DOMS, RELATIONS};
use crate::input::Input;
use crate::rng::Rng;
use crate::{fz, instance};

pub fn malformed(seed: u64, index: u64) -> Input {
    let mut rng = Rng::for_instance("bad", seed, index);
    let kind = rng.pick(&["fz-mix", "fz-mix", "fz-line", "fz-rows", "fz-rows", "fz-slots"]);
    let f = if rng.chance(3) {
        fz::wide(&mut rng)
    } else if rng.chance(3) {
        fz::many(&mut rng)
    } else {
        // Mostly small ones: they are fast, and one broken row matters more in them.
        instance(kind, rng.next(), 0, 0)
    };
    let mut input = Input::from(f);
    input.f.name = format!("bad-{seed}-{index}");
    for _ in 0..rng.range(1, 3) {
        break_something(&mut rng, &mut input);
    }
    input
}

fn break_something(rng: &mut Rng, input: &mut Input) {
    match rng.weighted(&[35, 10, 15, 25, 5, 10, 8]) {
        0 => break_id(rng, &mut input.f),
        1 => add_broken_row(rng, &mut input.f),
        2 => lower_count(rng, &mut input.f),
        3 => add_tail(rng, input),
        4 => cut_table(rng, input),
        5 => {
            // Not broken at all: a count that is larger than necessary.
            let dom = rng.pick(&DOMS);
            *input.f.count_mut(dom) += rng.range(1, 100);
        }
        _ => pass_through(rng, &mut input.f),
    }
}

/// An id that is not below `count`: just so, or far off, or one that wraps around in 32 bits.
fn out_of_range(rng: &mut Rng, count: u32) -> u32 {
    let far = [count + 1, count + 63, 2 * count + 64, 0x7fff_ffff, 0x8000_0000, u32::MAX - 1, u32::MAX];
    if rng.chance(45) {
        count
    } else {
        rng.pick(&far).max(count)
    }
}

fn break_id(rng: &mut Rng, f: &mut Facts) {
    // A few attempts to find a relation that has rows.
    for _ in 0..6 {
        let r = rng.below(RELATIONS.len() as u32) as usize;
        let columns = RELATIONS[r].1;
        let mut words = f.words(r);
        if words.is_empty() {
            continue;
        }
        let row = match rng.below(3) {
            0 => 0,
            1 => words.len() / columns.len() - 1,
            _ => rng.below((words.len() / columns.len()) as u32) as usize,
        };
        let column = rng.below(columns.len() as u32) as usize;
        words[row * columns.len() + column] = out_of_range(rng, f.count(columns[column]));
        f.set_words(r, &words);
        return;
    }
}

fn add_broken_row(rng: &mut Rng, f: &mut Facts) {
    let r = rng.below(RELATIONS.len() as u32) as usize;
    let columns = RELATIONS[r].1;
    let broken = rng.below(columns.len() as u32) as usize;
    let row: Vec<u32> = columns
        .iter()
        .enumerate()
        .map(|(i, &dom)| {
            let count = f.count(dom);
            if i == broken || count == 0 { out_of_range(rng, count) } else { rng.below(count) }
        })
        .collect();
    let mut words = f.words(r);
    let at = rng.below((words.len() / columns.len()) as u32 + 1) as usize * columns.len();
    words.splice(at..at, row);
    f.set_words(r, &words);
}

/// Two rows that lead from one item to another through one that is out of range. The answer depends on
/// both, so a checker that overlooks the range has to get lucky.
fn pass_through(rng: &mut Rng, f: &mut Facts) {
    let relations: Vec<usize> =
        (0..RELATIONS.len()).filter(|&r| RELATIONS[r].1.len() > 1 && RELATIONS[r].1[0] == RELATIONS[r].1[1]).collect();
    let r = rng.pick(&relations);
    let columns = RELATIONS[r].1;
    if columns.iter().any(|&dom| f.count(dom) == 0) {
        return;
    }
    let middle = out_of_range(rng, f.count(columns[0]));
    let mut from: Vec<u32> = columns.iter().map(|&dom| rng.below(f.count(dom))).collect();
    let mut to = from.clone();
    from[1] = middle;
    to[0] = middle;
    let mut words = f.words(r);
    words.extend(from);
    words.extend(to);
    f.set_words(r, &words);
}

fn lower_count(rng: &mut Rng, f: &mut Facts) {
    let dom = rng.pick(&DOMS);
    let count = f.count(dom);
    *f.count_mut(dom) = match rng.below(3) {
        0 => 0,
        1 => count.saturating_sub(1),
        _ => rng.below(count + 1),
    };
    if dom == Dom::Point && rng.chance(50) {
        // Less often for points: too few of them spoil nearly every relation.
        f.n_points = count;
    }
}

/// Bytes that do not make a whole row, after the last one.
fn add_tail(rng: &mut Rng, input: &mut Input) {
    let r = rng.below(RELATIONS.len() as u32) as usize;
    let row = 4 * RELATIONS[r].1.len() as u32;
    let mut bytes: Vec<u8> = (0..rng.range(1, row - 1)).map(|_| rng.next() as u8).collect();
    let words = input.f.words(r);
    if words.len() >= RELATIONS[r].1.len() && rng.chance(50) {
        // The beginning of a copy of the last row: looks like the continuation of a run.
        let last = &words[words.len() - RELATIONS[r].1.len()..];
        let copy: Vec<u8> = last.iter().flat_map(|w| w.to_le_bytes()).collect();
        bytes = copy[..bytes.len()].to_vec();
    }
    input.tails.retain(|(relation, _)| *relation != r);
    input.tails.push((r, bytes));
}

/// Cuts a table short in the middle of a row.
fn cut_table(rng: &mut Rng, input: &mut Input) {
    let r = rng.below(RELATIONS.len() as u32) as usize;
    let arity = RELATIONS[r].1.len();
    let words = input.f.words(r);
    if words.is_empty() {
        return;
    }
    let row = rng.below((words.len() / arity) as u32) as usize;
    let bytes: Vec<u8> =
        words[row * arity..(row + 1) * arity].iter().flat_map(|w| w.to_le_bytes()).collect();
    let keep = rng.range(1, 4 * arity as u32 - 1) as usize;
    input.f.set_words(r, &words[..row * arity]);
    input.tails.retain(|(relation, _)| *relation != r);
    input.tails.push((r, bytes[..keep].to_vec()));
}
