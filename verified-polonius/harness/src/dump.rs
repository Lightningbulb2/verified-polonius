//! Reading the text dumps written by `rustc -Znll-facts`.
//!
//! rustc writes one directory per function with one `<relation>.facts` file per relation. Rows are
//! tab-separated and every column is a quoted string, e.g. `"'?12"`, `"bw3"`, `"Mid(bb0[3])"`,
//! `"_7"`, `"mp5"`. The numbers in those strings are rustc's own indices, except for points: rustc
//! passes a `LocationIndex` to the engine and prints it as a (block, statement) pair. The index is
//! rebuilt here the same way rustc's location table assigns it, block by block.

use std::fs;
use std::path::{Path as FsPath, PathBuf};

use crate::for_each_relation;
use crate::format::{Counts, Facts, FnFacts, Kind, Point, Row, RELATIONS};

/// `Start(bbB[S])` or `Mid(bbB[S])`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct RawPoint {
    block: u32,
    statement: u32,
    mid: bool,
}

/// rustc's location table, recovered from the points that occur in `cfg_edge`.
#[derive(Clone, Debug)]
struct PointTable {
    /// `before[b]` is the id of `Start(bb_b[0])`; one extra entry holds the total.
    before: Vec<u32>,
}

impl PointTable {
    /// Rebuilds the table and checks that `cfg_edge` has exactly the shape rustc generates: every
    /// location has one `Start -> Mid` edge, each statement falls through to the next location of
    /// its block, and only the last location of a block jumps, always to the start of a block.
    fn recover(edges: &[(RawPoint, RawPoint)]) -> Result<PointTable, String> {
        // Number of locations (statements plus terminator) of each block.
        let mut sizes: Vec<u32> = Vec::new();
        for point in edges.iter().flat_map(|(a, b)| [a, b]) {
            let block = point.block as usize;
            if block >= sizes.len() {
                if block > 1 << 26 {
                    return Err(format!("cfg_edge: implausible block number {block}"));
                }
                sizes.resize(block + 1, 0);
            }
            sizes[block] = sizes[block].max(point.statement + 1);
        }
        if let Some(block) = sizes.iter().position(|&n| n == 0) {
            return Err(format!("cfg_edge never mentions bb{block}, so later point ids are unknown"));
        }
        let mut before = Vec::with_capacity(sizes.len() + 1);
        let mut total = 0u32;
        for &n in &sizes {
            before.push(total);
            total = n.checked_mul(2).and_then(|n| n.checked_add(total)).ok_or("too many points")?;
        }
        before.push(total);
        let table = PointTable { before };

        let mut start_to_mid = vec![false; total as usize / 2];
        let mut fall_through = vec![false; total as usize / 2];
        for &(from, to) in edges {
            let last = from.statement + 1 == sizes[from.block as usize];
            let location = table.id(from)? as usize / 2;
            let slot = if !from.mid {
                let same = (from.block, from.statement) == (to.block, to.statement);
                (same && to.mid).then_some(&mut start_to_mid)
            } else if last {
                if to.mid || to.statement != 0 {
                    return Err(format!("cfg_edge: a block may not jump from {from:?} to {to:?}"));
                }
                continue;
            } else {
                let next = (from.block, from.statement + 1) == (to.block, to.statement);
                (next && !to.mid).then_some(&mut fall_through)
            };
            match slot {
                Some(seen) if !seen[location] => seen[location] = true,
                Some(_) => return Err(format!("cfg_edge: duplicate edge {from:?} -> {to:?}")),
                None => return Err(format!("cfg_edge: unexpected edge {from:?} -> {to:?}")),
            }
        }
        let missing = start_to_mid.iter().filter(|&&seen| !seen).count();
        if missing != 0 {
            return Err(format!("cfg_edge: {missing} locations have no Start -> Mid edge"));
        }
        let falls = fall_through.iter().filter(|&&seen| seen).count();
        if falls != start_to_mid.len() - sizes.len() {
            return Err("cfg_edge: a statement does not fall through to its successor".into());
        }
        Ok(table)
    }

    fn total(&self) -> u32 {
        *self.before.last().unwrap()
    }

    fn id(&self, point: RawPoint) -> Result<u32, String> {
        let block = point.block as usize;
        let known = block + 1 < self.before.len()
            && point.statement < (self.before[block + 1] - self.before[block]) / 2;
        if !known {
            return Err(format!("{point:?} does not occur in cfg_edge"));
        }
        Ok(self.before[block] + 2 * point.statement + point.mid as u32)
    }
}

fn number(digits: &[u8]) -> Option<u32> {
    if digits.is_empty() || (digits[0] == b'0' && digits.len() > 1) {
        return None;
    }
    digits.iter().try_fold(0u32, |n, &d| {
        if !d.is_ascii_digit() {
            return None;
        }
        n.checked_mul(10)?.checked_add((d - b'0') as u32)
    })
}

fn parse_point(text: &[u8]) -> Option<RawPoint> {
    let (mid, rest) = match text.strip_prefix(b"Start(bb") {
        Some(rest) => (false, rest),
        None => (true, text.strip_prefix(b"Mid(bb")?),
    };
    let rest = rest.strip_suffix(b"])")?;
    let bracket = rest.iter().position(|&b| b == b'[')?;
    Some(RawPoint { block: number(&rest[..bracket])?, statement: number(&rest[bracket + 1..])?, mid })
}

fn unquote(cell: &[u8]) -> Option<&[u8]> {
    cell.strip_prefix(b"\"")?.strip_suffix(b"\"")
}

/// The id printed in one column. Points need the location table.
fn parse_cell(kind: Kind, cell: &[u8], table: &PointTable) -> Result<u32, String> {
    let shown = || format!("cannot read {kind:?} from {:?}", String::from_utf8_lossy(cell));
    let text = unquote(cell).ok_or_else(shown)?;
    let prefix: &[u8] = match kind {
        Kind::Point => return table.id(parse_point(text).ok_or_else(shown)?),
        Kind::Origin => b"'?",
        Kind::Loan => b"bw",
        Kind::Variable => b"_",
        Kind::Path => b"mp",
    };
    text.strip_prefix(prefix).and_then(number).ok_or_else(shown)
}

/// Splits a file into its lines, insisting on a final newline so that truncation is noticed.
fn lines(bytes: &[u8]) -> Result<impl Iterator<Item = &[u8]>, String> {
    let body = match bytes {
        [] => bytes,
        [body @ .., b'\n'] => body,
        _ => return Err("last line is cut off".into()),
    };
    Ok(body.split(|&b| b == b'\n').filter(move |_| !bytes.is_empty()))
}

fn parse_rows<T: Row>(bytes: &[u8], table: &PointTable) -> Result<Vec<T>, String> {
    let kinds = T::kinds();
    let mut rows = Vec::new();
    let mut words = Vec::with_capacity(T::ARITY);
    for line in lines(bytes)? {
        words.clear();
        let mut cells = line.split(|&b| b == b'\t');
        for &kind in &kinds {
            words.push(parse_cell(kind, cells.next().ok_or("too few columns")?, table)?);
        }
        if cells.next().is_some() {
            return Err("too many columns".into());
        }
        rows.push(T::from_words(&words));
    }
    Ok(rows)
}

fn parse_cfg(bytes: &[u8]) -> Result<Vec<(RawPoint, RawPoint)>, String> {
    let mut edges = Vec::new();
    for line in lines(bytes)? {
        let mut cells = line.split(|&b| b == b'\t').map(|c| unquote(c).and_then(parse_point));
        match (cells.next(), cells.next(), cells.next()) {
            (Some(Some(a)), Some(Some(b)), None) => edges.push((a, b)),
            _ => return Err(format!("cannot read edge {:?}", String::from_utf8_lossy(line))),
        }
    }
    Ok(edges)
}

/// Largest id used in each id space, plus one, and the number of distinct ids used.
#[derive(Clone, Debug, Default)]
pub struct Usage {
    seen: [Vec<bool>; 5],
}

impl Usage {
    fn note<T: Row>(&mut self, rows: &[T]) {
        let kinds = T::kinds();
        let mut words = Vec::with_capacity(3);
        for row in rows {
            words.clear();
            row.put(&mut words);
            for (&kind, &word) in kinds.iter().zip(&words) {
                let seen = &mut self.seen[kind as usize];
                if word as usize >= seen.len() {
                    seen.resize(word as usize + 1, false);
                }
                seen[word as usize] = true;
            }
        }
    }

    fn count(&self, kind: Kind) -> u32 {
        self.seen[kind as usize].len() as u32
    }

    /// Ids that occur in at least one tuple.
    pub fn used(&self, kind: Kind) -> usize {
        self.seen[kind as usize].iter().filter(|&&s| s).count()
    }
}

/// Reads one function's dump. `Err` explains what is wrong with it.
pub fn read_function(dir: &FsPath, name: String) -> Result<(FnFacts, Usage), String> {
    let read = |relation: &str| {
        let file = dir.join(format!("{relation}.facts"));
        fs::read(&file).map_err(|e| format!("{relation}.facts: {e}"))
    };
    let table = PointTable::recover(&parse_cfg(&read("cfg_edge")?)?)?;
    let mut facts = Facts::default();
    let mut usage = Usage::default();
    for_each_relation!(mut facts, |i, rel| {
        let relation = RELATIONS[i].0;
        *rel = parse_rows(&read(relation)?, &table).map_err(|e| format!("{relation}: {e}"))?;
        usage.note(rel);
    });
    // Every point of the table occurs in cfg_edge, so the two counts must agree.
    if usage.count(Kind::Point) != table.total() || usage.used(Kind::Point) != table.total() as usize {
        return Err("location table does not match the points in use".into());
    }
    let counts = Counts {
        points: table.total(),
        origins: usage.count(Kind::Origin),
        loans: usage.count(Kind::Loan),
        vars: usage.count(Kind::Variable),
        paths: usage.count(Kind::Path),
    };
    let function = FnFacts { name, counts, facts, everywhere: Vec::new() };
    function.check_ranges()?;
    debug_assert!(function.facts.cfg_edge.iter().all(|&(Point(a), _)| a < counts.points));
    Ok((function, usage))
}

/// Finds every directory below `root` that holds `.facts` files. The function's name is its path
/// relative to `root`, prefixed with the last component of `root`.
pub fn find_functions(root: &FsPath) -> Result<Vec<(String, PathBuf)>, String> {
    let full = fs::canonicalize(root).map_err(|e| format!("{}: {e}", root.display()))?;
    let prefix = full.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let mut found = Vec::new();
    let mut todo = vec![(prefix, root.to_path_buf())];
    while let Some((name, dir)) = todo.pop() {
        let mut has_facts = false;
        for entry in fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
            let file_name = entry.file_name().to_string_lossy().into_owned();
            let kind = entry.file_type().map_err(|e| format!("{}: {e}", dir.display()))?;
            if kind.is_dir() {
                todo.push((format!("{name}/{file_name}"), entry.path()));
            } else if file_name.ends_with(".facts") {
                has_facts = true;
            }
        }
        if has_facts {
            found.push((name, dir));
        }
    }
    found.sort();
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn point(text: &str) -> RawPoint {
        parse_point(text.as_bytes()).unwrap()
    }

    /// bb0 has one statement and a terminator jumping to bb1, which only has a terminator.
    const CFG: &str = "\"Start(bb0[0])\"\t\"Mid(bb0[0])\"\n\"Mid(bb0[0])\"\t\"Start(bb0[1])\"\n\
        \"Start(bb0[1])\"\t\"Mid(bb0[1])\"\n\"Mid(bb0[1])\"\t\"Start(bb1[0])\"\n\
        \"Start(bb1[0])\"\t\"Mid(bb1[0])\"\n";

    #[test]
    fn point_ids_follow_the_location_table() {
        let table = PointTable::recover(&parse_cfg(CFG.as_bytes()).unwrap()).unwrap();
        assert_eq!(table.total(), 6);
        assert_eq!(table.id(point("Start(bb0[0])")), Ok(0));
        assert_eq!(table.id(point("Mid(bb0[1])")), Ok(3));
        assert_eq!(table.id(point("Start(bb1[0])")), Ok(4));
        assert!(table.id(point("Start(bb1[1])")).is_err());
        assert!(table.id(point("Start(bb2[0])")).is_err());
    }

    #[test]
    fn damaged_dumps_are_rejected() {
        let recover = |text: &str| PointTable::recover(&parse_cfg(text.as_bytes())?);
        assert!(recover(&CFG[..CFG.len() - 1]).is_err(), "no final newline");
        assert!(recover(&CFG.replace("bb1", "bb2")).is_err(), "bb1 is missing");
        let without_last: String = CFG.lines().take(4).map(|l| format!("{l}\n")).collect();
        assert!(recover(&without_last).is_err(), "bb1[0] has no Start -> Mid edge");
        assert!(recover(&format!("{CFG}{CFG}")).is_err(), "duplicate edges");
    }

    #[test]
    fn cells() {
        let table = PointTable { before: vec![0, 4] };
        let cell = |kind, text: &str| parse_cell(kind, text.as_bytes(), &table).ok();
        assert_eq!(cell(Kind::Origin, "\"'?12\""), Some(12));
        assert_eq!(cell(Kind::Loan, "\"bw3\""), Some(3));
        assert_eq!(cell(Kind::Variable, "\"_0\""), Some(0));
        assert_eq!(cell(Kind::Path, "\"mp5\""), Some(5));
        assert_eq!(cell(Kind::Point, "\"Mid(bb0[1])\""), Some(3));
        for wrong in ["bw3", "\"bw\"", "\"bw03\"", "\"bw3x\"", "\"bw99999999999\"", "\"_3\""] {
            assert_eq!(cell(Kind::Loan, wrong), None, "{wrong}");
        }
    }
}
