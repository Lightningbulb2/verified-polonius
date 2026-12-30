//! The last step for every random kind. The generators know only `subset_base`; here some of the
//! subsets move to `subset_everywhere`, where a pair of origins stands for a row at every point.

use crate::facts::{Facts, Origin, Point};
use crate::rng::Rng;
use std::collections::{HashMap, HashSet};

pub fn use_pairs(rng: &mut Rng, f: &mut Facts) {
    let more = match rng.weighted(&[40, 25, 25, 10]) {
        // `subset_base` alone, as before.
        0 => return,
        // The same function in fewer rows.
        1 => 0,
        2 => rng.range(1, 3),
        // Many pairs that did not hold everywhere before.
        _ => rng.pick(&[5, 20, 100]),
    };
    let mut points: HashMap<(Origin, Origin), HashSet<Point>> = HashMap::new();
    let mut pairs = Vec::new();
    for &(a, b, p) in &f.subset_base {
        let of_pair = points.entry((a, b)).or_default();
        if of_pair.is_empty() {
            pairs.push((a, b));
        }
        of_pair.insert(p);
    }
    let share = rng.pick(&[100, 100, 60]);
    let moved: HashSet<(Origin, Origin)> = pairs
        .iter()
        .copied()
        .filter(|pair| points[pair].len() as u32 == f.n_points && rng.chance(share))
        .collect();
    f.subset_everywhere.extend(pairs.iter().filter(|pair| moved.contains(pair)));
    if !rng.chance(10) {
        // Otherwise they are in both tables.
        f.subset_base.retain(|&(a, b, _)| !moved.contains(&(a, b)));
    }
    if f.n_origins == 0 {
        return;
    }
    for _ in 0..more {
        let some = |rng: &mut Rng| rng.below(f.n_origins);
        let pair = match rng.below(8) {
            0..=3 if !pairs.is_empty() => rng.pick(&pairs),
            4 if !f.subset_everywhere.is_empty() => rng.pick(&f.subset_everywhere),
            5 => {
                let origin = some(rng);
                (origin, origin)
            }
            _ => (some(rng), some(rng)),
        };
        let at = rng.below(f.subset_everywhere.len() as u32 + 1) as usize;
        f.subset_everywhere.insert(at, pair);
    }
}
