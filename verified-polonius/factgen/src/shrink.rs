//! Reduces a failing instance to a small one that still fails.

use crate::facts::{Dom, Facts, DOMS, RELATIONS};
use crate::raw::rename;
use std::collections::BTreeSet;

/// `fails` must hold for `f`; the result also satisfies it, and removing any single tuple, or
/// identifying any two ids other than points, makes it stop failing. Ids may be out of range: these
/// stay as they are. If all are in range, they are in range in the result, too.
pub fn shrink(f: &Facts, fails: &dyn Fn(&Facts) -> bool) -> Facts {
    let valid = f.validate().is_ok();
    let fails = &|g: &Facts| (!valid || g.validate().is_ok()) && fails(g);
    let mut best = f.clone();
    loop {
        let before = (best.n_tuples(), DOMS.map(|d| best.count(d)));
        remove_tuples(&mut best, fails);
        contract_edges(&mut best, fails);
        merge_ids(&mut best, fails);
        for dom in DOMS {
            let mut renumbered = best.clone();
            compact(&mut renumbered, dom);
            keep_if(&mut best, renumbered, fails);
            lower_count(&mut best, dom, fails);
        }
        if (best.n_tuples(), DOMS.map(|d| best.count(d))) == before {
            break;
        }
    }
    let tidy = sorted(&best);
    keep_if(&mut best, tidy, fails);
    best
}

fn keep_if(best: &mut Facts, candidate: Facts, fails: &dyn Fn(&Facts) -> bool) -> bool {
    let ok = candidate != *best && fails(&candidate);
    if ok {
        *best = candidate;
    }
    ok
}

/// Removes ever smaller runs of tuples.
fn remove_tuples(best: &mut Facts, fails: &dyn Fn(&Facts) -> bool) {
    for r in 0..RELATIONS.len() {
        let arity = RELATIONS[r].1.len();
        let mut run = best.words(r).len() / arity;
        while run > 0 {
            let mut at = 0;
            loop {
                let words = best.words(r);
                if at * arity >= words.len() {
                    break;
                }
                let end = ((at + run) * arity).min(words.len());
                let mut candidate = best.clone();
                candidate.set_words(r, &[&words[..at * arity], &words[end..]].concat());
                if !keep_if(best, candidate, fails) {
                    at += run;
                }
            }
            run /= 2;
        }
    }
}

/// The ids of a domain that occur in some row and are in range.
fn used(f: &Facts, dom: Dom) -> BTreeSet<u32> {
    let mut ids = BTreeSet::new();
    for (r, (_, columns)) in RELATIONS.iter().enumerate() {
        for (i, word) in f.words(r).into_iter().enumerate() {
            if columns[i % columns.len()] == dom && word < f.count(dom) {
                ids.insert(word);
            }
        }
    }
    ids
}

/// Replaces an id by another wherever it occurs.
fn replace(f: &mut Facts, dom: Dom, from: u32, to: u32) {
    for (r, (_, columns)) in RELATIONS.iter().enumerate() {
        let mut words = f.words(r);
        for (i, word) in words.iter_mut().enumerate() {
            if columns[i % columns.len()] == dom && *word == from {
                *word = to;
            }
        }
        f.set_words(r, &words);
    }
}

/// Makes the control flow shorter: the two ends of an edge become one point, without the edge.
fn contract_edges(best: &mut Facts, fails: &dyn Fn(&Facts) -> bool) {
    let mut at = 0;
    while at < best.cfg_edge.len() {
        let (p, q) = best.cfg_edge[at];
        let contracted = |from, to| {
            let mut candidate = best.clone();
            candidate.cfg_edge.retain(|edge| *edge != (p, q));
            replace(&mut candidate, Dom::Point, from, to);
            candidate
        };
        let candidates = [contracted(q, p), contracted(p, q)];
        if p == q || !candidates.into_iter().any(|c| keep_if(best, c, fails)) {
            at += 1;
        }
    }
}

/// Replaces one id by a smaller one, used or not. Points are left alone: merging them makes the
/// instance shorter but harder to read, because the edge between them turns into a loop.
fn merge_ids(best: &mut Facts, fails: &dyn Fn(&Facts) -> bool) {
    for dom in DOMS.into_iter().skip(1) {
        for from in used(best, dom).into_iter().rev() {
            let mut smaller: BTreeSet<u32> = used(best, dom);
            smaller.extend(0..from.min(200));
            for to in smaller.into_iter().take_while(|to| *to < from) {
                let mut candidate = best.clone();
                replace(&mut candidate, dom, from, to);
                if keep_if(best, candidate, fails) {
                    break;
                }
            }
        }
    }
}

/// Renumbers an id space without gaps.
fn compact(f: &mut Facts, dom: Dom) {
    let ids = used(f, dom);
    let mut new_id: Vec<u32> = (0..ids.last().map_or(0, |last| last + 1)).collect();
    for (next, id) in ids.iter().enumerate() {
        new_id[*id as usize] = next as u32;
    }
    rename(f, dom, &new_id);
    *f.count_mut(dom) = ids.len() as u32;
}

/// Lowers a count as far as possible, in ever smaller steps.
fn lower_count(best: &mut Facts, dom: Dom, fails: &dyn Fn(&Facts) -> bool) {
    let mut step = best.count(dom);
    while step > 0 {
        let mut candidate = best.clone();
        *candidate.count_mut(dom) = best.count(dom).saturating_sub(step);
        if !keep_if(best, candidate, fails) {
            step /= 2;
        }
    }
}

fn sorted(f: &Facts) -> Facts {
    let mut out = f.clone();
    for (r, (_, columns)) in RELATIONS.iter().enumerate() {
        let words = f.words(r);
        let mut rows: Vec<&[u32]> = words.chunks_exact(columns.len()).collect();
        rows.sort();
        rows.dedup();
        out.set_words(r, &rows.concat());
    }
    out
}
