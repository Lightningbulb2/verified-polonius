//! Small random changes to valid facts, for coverage-guided testing: `fuzz evolve` keeps the
//! functions that make the checker do something new and goes on from these. Ids stay in range.

use crate::facts::{Dom, Facts, DOMS, RELATIONS};
use crate::fz;
use crate::rng::Rng;

/// Functions with more rows than this are not developed any further.
pub const MAX_ROWS: usize = 2500;

/// One to four changes. `other` is a second function to take rows from.
pub fn mutate(rng: &mut Rng, f: &Facts, other: &Facts) -> Facts {
    let mut f = f.clone();
    for _ in 0..1 + rng.weighted(&[5, 3, 1, 1]) {
        change(rng, &mut f, other);
    }
    f
}

fn change(rng: &mut Rng, f: &mut Facts, other: &Facts) {
    match rng.weighted(&[60, 12, 8, 8, 6, 6]) {
        0 => change_rows(rng, f),
        1 => clone_item(rng, f),
        2 => {
            // Another number of ids, never fewer than are used.
            let dom = rng.pick(&DOMS);
            let more = rng.pick(&[1, 1, 2, 30, 62, 63, 64]);
            *f.count_mut(dom) += more;
        }
        3 => borrow_rows(rng, f, other),
        4 => merge_items(rng, f),
        _ => fz::disturb(rng, f),
    }
}

/// A relation, with a preference for those that have rows.
fn some_relation(rng: &mut Rng, f: &Facts) -> usize {
    let mut r = 0;
    for _ in 0..3 {
        r = rng.below(RELATIONS.len() as u32) as usize;
        if !f.words(r).is_empty() {
            break;
        }
    }
    r
}

fn random_row(rng: &mut Rng, f: &Facts, columns: &[Dom]) -> Option<Vec<u32>> {
    columns.iter().map(|&d| (f.count(d) > 0).then(|| rng.below(f.count(d)))).collect()
}

fn change_rows(rng: &mut Rng, f: &mut Facts) {
    let r = some_relation(rng, f);
    let columns = RELATIONS[r].1;
    let words = f.words(r);
    let mut rows: Vec<Vec<u32>> = words.chunks_exact(columns.len()).map(<[u32]>::to_vec).collect();
    let n = rows.len() as u32;
    if n == 0 {
        rows.extend(random_row(rng, f, columns));
    } else {
        let at = rng.below(n) as usize;
        match rng.below(9) {
            0 => {
                let end = (at + rng.pick(&[1, 1, 2, 5])).min(rows.len());
                rows.drain(at..end);
            }
            1 => rows.insert(at, rows[rng.below(n) as usize].clone()),
            2 | 3 => {
                let column = rng.below(columns.len() as u32) as usize;
                let count = f.count(columns[column]);
                let old = rows[at][column];
                rows[at][column] = match rng.below(4) {
                    0 => rng.below(count),
                    1 => (old + 1) % count,
                    2 => old.checked_sub(1).unwrap_or(count - 1),
                    _ => rows[rng.below(n) as usize][column],
                };
            }
            4 => {
                if let Some(row) = random_row(rng, f, columns) {
                    rows.insert(at, row);
                }
            }
            5 => rows.swap(at, rng.below(n) as usize),
            6 => {
                let end = (at + rng.range(2, 6) as usize).min(rows.len());
                if rng.chance(50) { rows[at..end].reverse() } else { rows[at..end].rotate_left(1) }
            }
            _ => {
                // Go on where this row stops: the same at the following points.
                if let Some(column) = columns.iter().rposition(|c| *c == Dom::Point) {
                    let mut row = rows[at].clone();
                    for i in 1..=rng.pick(&[1, 1, 3, f.n_points as usize]) {
                        row[column] = (row[column] + 1) % f.n_points;
                        rows.insert(at + i, row.clone());
                    }
                }
            }
        }
    }
    f.set_words(r, &rows.concat());
}

/// New items that have the same rows as an old one: once, or until there are more than a word full.
fn clone_item(rng: &mut Rng, f: &mut Facts) {
    let dom = rng.pick(&DOMS);
    let count = f.count(dom);
    if count == 0 {
        return;
    }
    let copies = if rng.chance(75) || dom == Dom::Point { 1 } else { rng.range(55, 70) };
    let copies = if f.n_tuples() * copies as usize > 20 * MAX_ROWS { 1 } else { copies };
    let old = rng.below(count);
    *f.count_mut(dom) += copies;
    for (r, (_, columns)) in RELATIONS.iter().enumerate() {
        if !columns.contains(&dom) {
            continue;
        }
        let words = f.words(r);
        let mut new = words.clone();
        for row in words.chunks_exact(columns.len()) {
            if row.iter().zip(*columns).any(|(id, c)| *c == dom && *id == old) {
                for copy in 0..copies {
                    new.extend(row.iter().zip(*columns).map(|(id, c)| {
                        if *c == dom && *id == old { count + copy } else { *id }
                    }));
                }
            }
        }
        f.set_words(r, &new);
    }
}

/// Some rows of another function, made to fit.
fn borrow_rows(rng: &mut Rng, f: &mut Facts, other: &Facts) {
    let r = some_relation(rng, other);
    let columns = RELATIONS[r].1;
    if columns.iter().any(|&d| f.count(d) == 0) {
        return;
    }
    let theirs = other.words(r);
    let n = (theirs.len() / columns.len()) as u32;
    if n == 0 {
        return;
    }
    let from = rng.below(n) as usize;
    let to = (from + rng.range(1, 12) as usize).min(n as usize);
    let mut words = f.words(r);
    for row in theirs[from * columns.len()..to * columns.len()].chunks_exact(columns.len()) {
        words.extend(row.iter().zip(columns).map(|(id, &d)| id % f.count(d)));
    }
    f.set_words(r, &words);
}

/// Two items become one, everywhere or in one relation only.
fn merge_items(rng: &mut Rng, f: &mut Facts) {
    let dom = rng.pick(&DOMS);
    if f.count(dom) < 2 {
        return;
    }
    let (from, to) = (rng.below(f.count(dom)), rng.below(f.count(dom)));
    let only = rng.chance(40).then(|| rng.below(RELATIONS.len() as u32) as usize);
    for (r, (_, columns)) in RELATIONS.iter().enumerate() {
        if only.is_some_and(|only| only != r) {
            continue;
        }
        let mut words = f.words(r);
        for (i, word) in words.iter_mut().enumerate() {
            if columns[i % columns.len()] == dom && *word == from {
                *word = to;
            }
        }
        f.set_words(r, &words);
    }
}
