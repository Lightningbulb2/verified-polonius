//! A miniature MIR, and the translation of a function body into facts the way rustc does it.
//!
//! The translation follows `rustc_borrowck/src/polonius/legacy/*.rs`, `type_check/mod.rs`,
//! `places_conflict.rs` and `rustc_mir_dataflow/src/move_paths/builder.rs`:
//!
//! * statement `S` of block `B` owns the points `Start = 2 * k` and `Mid = 2 * k + 1`, where `k`
//!   counts all statements and terminators of the earlier blocks and of this one;
//! * loans are invalidated at `Start`; everything else (issuing, killing, uses, definitions, moves,
//!   assignments, subsets) happens at `Mid`, except that a call initializes its destination at the
//!   `Start` of the block it returns to;
//! * the regions of parameters and of the return place equal regions of the signature at *all*
//!   points;
//! * at the first point, parameters are assigned and all other locals are moved out;
//! * every universal region has a placeholder loan of its own, numbered after the real loans, and
//!   `'static: 'r` and `'r: 'fn_body` are known for every universal region `'r`.

use crate::facts::Facts;
use std::collections::HashMap;

pub type Region = u32;
pub type LocalId = usize;
pub type BlockId = usize;

/// `'static` is universal region 0 in every function.
pub const STATIC: Region = 0;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    /// `i32`: Copy, no regions.
    Int,
    /// `String`: must be moved, needs drop, no regions.
    Own,
    /// `&'r i32`: Copy.
    Shared(Region),
    /// `&'r mut i32`.
    Mut(Region),
    /// `struct Holder<'r>(&'r i32, String, i32)`. See `Body::holder_has_dtor`.
    Holder(Region),
    /// `&'a mut Holder<'b>`.
    MutHolder(Region, Region),
}

impl Ty {
    pub fn regions(self) -> Vec<Region> {
        match self {
            Ty::Int | Ty::Own => vec![],
            Ty::Shared(r) | Ty::Mut(r) | Ty::Holder(r) => vec![r],
            Ty::MutHolder(a, b) => vec![a, b],
        }
    }

    pub fn needs_drop(self) -> bool {
        matches!(self, Ty::Own | Ty::Holder(_))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Local(LocalId),
    /// Field of a local `Holder`.
    Field(LocalId, u8),
    Deref(LocalId),
    /// Field behind a `MutHolder`.
    DerefField(LocalId, u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Elem {
    Deref,
    Field(u8),
}

impl Place {
    pub fn local(self) -> LocalId {
        match self {
            Place::Local(l) | Place::Field(l, _) | Place::Deref(l) | Place::DerefField(l, _) => l,
        }
    }

    fn projection(self) -> Vec<Elem> {
        match self {
            Place::Local(_) => vec![],
            Place::Field(_, f) => vec![Elem::Field(f)],
            Place::Deref(_) => vec![Elem::Deref],
            Place::DerefField(_, f) => vec![Elem::Deref, Elem::Field(f)],
        }
    }

    fn goes_through_reference(self) -> bool {
        matches!(self, Place::Deref(_) | Place::DerefField(..))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    /// A constant; a reference constant is a `&'static i32`.
    Const,
}

#[derive(Clone, Debug)]
pub enum Rvalue {
    Use(Operand),
    /// `&'region [mut] place`
    Ref { region: Region, mutable: bool, place: Place },
    /// Reading the tag of an enum to `match` on it: a shallow read.
    Discriminant(Place),
    /// `Holder::<'region>(.., .., 0)`
    Holder { region: Region, fields: [Operand; 2] },
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Assign(Place, Rvalue),
    StorageLive(LocalId),
    StorageDead(LocalId),
    Nop,
}

#[derive(Clone, Debug)]
pub enum Term {
    Goto(BlockId),
    Switch(Operand, Vec<BlockId>),
    Drop { local: LocalId, next: BlockId, unwind: Option<BlockId> },
    /// `subsets` are the relations between the types of the arguments, the instantiated signature,
    /// and the destination: `(a, b)` for `'a: 'b`.
    Call {
        args: Vec<Operand>,
        dest: Place,
        subsets: Vec<(Region, Region)>,
        next: BlockId,
        unwind: Option<BlockId>,
    },
    Return,
    Resume,
    Unreachable,
}

impl Term {
    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Term::Goto(b) => vec![*b],
            Term::Switch(_, targets) => targets.clone(),
            Term::Drop { next, unwind, .. } | Term::Call { next, unwind, .. } => {
                std::iter::once(*next).chain(*unwind).collect()
            }
            Term::Return | Term::Resume | Term::Unreachable => vec![],
        }
    }

    fn successors_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            Term::Goto(b) => vec![b],
            Term::Switch(_, targets) => targets.iter_mut().collect(),
            Term::Drop { next, unwind, .. } | Term::Call { next, unwind, .. } => {
                std::iter::once(next).chain(unwind.as_mut()).collect()
            }
            Term::Return | Term::Resume | Term::Unreachable => vec![],
        }
    }
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub term: Term,
}

/// A function body. Local 0 is the return place, locals `1..=n_args` are the parameters.
#[derive(Clone, Debug)]
pub struct Body {
    pub locals: Vec<Ty>,
    pub n_args: usize,
    pub blocks: Vec<Block>,
    /// Number of universal regions: `'static`, the named lifetimes, and last the function body.
    pub n_universals: u32,
    /// `'a: 'b` declared by the user or implied by the parameter types.
    pub declared: Vec<(Region, Region)>,
    /// Region of a parameter or return type = region of the signature, at all points.
    pub signature: Vec<(Region, Region)>,
    /// `Holder` has `impl Drop`: dropping one uses its region, and nothing can be moved out of it.
    pub holder_has_dtor: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Depth {
    Shallow,
    Deep,
    Drop,
}

struct Loan {
    place: Place,
    mutable: bool,
}

impl Body {
    pub fn place_ty(&self, place: Place) -> Ty {
        let holder_field = |r, f| [Ty::Shared(r), Ty::Own, Ty::Int][f as usize];
        match (place, self.locals[place.local()]) {
            (Place::Local(_), ty) => ty,
            (Place::Field(_, f), Ty::Holder(r)) => holder_field(r, f),
            (Place::Deref(_), Ty::Shared(_) | Ty::Mut(_)) => Ty::Int,
            (Place::Deref(_), Ty::MutHolder(_, s)) => Ty::Holder(s),
            (Place::DerefField(_, f), Ty::MutHolder(_, s)) => holder_field(s, f),
            (place, ty) => panic!("no place {place:?} in a {ty:?}"),
        }
    }

    /// Removes the blocks that cannot be reached, as rustc does before borrow checking.
    pub fn remove_unreachable_blocks(&mut self) {
        let mut reached = vec![false; self.blocks.len()];
        let mut todo = vec![0];
        while let Some(b) = todo.pop() {
            if !std::mem::replace(&mut reached[b], true) {
                todo.extend(self.blocks[b].term.successors());
            }
        }
        let mut next = 0;
        let new_id: Vec<usize> = reached
            .iter()
            .map(|&r| {
                next += r as usize;
                next.wrapping_sub(1)
            })
            .collect();
        let mut keep = reached.iter();
        self.blocks.retain(|_| *keep.next().unwrap());
        for block in &mut self.blocks {
            for target in block.term.successors_mut() {
                *target = new_id[*target];
            }
        }
    }

    /// Borrows through a shared reference are not loans: nothing can invalidate them.
    fn is_tracked(&self, place: Place) -> bool {
        !(place.goes_through_reference() && matches!(self.locals[place.local()], Ty::Shared(_)))
    }

    /// `places_conflict::borrow_conflicts_with_place`.
    fn conflicts(&self, borrowed: Place, accessed: Place, depth: Depth) -> bool {
        if borrowed.local() != accessed.local() {
            return false;
        }
        let (borrowed, accessed) = (borrowed.projection(), accessed.projection());
        if borrowed.iter().zip(&accessed).any(|(b, a)| b != a) {
            return false; // different fields
        }
        for elem in borrowed.iter().skip(accessed.len()) {
            match (elem, depth) {
                // A shallow access does not reach behind a pointer, and neither does dropping a
                // reference.
                (Elem::Deref, Depth::Shallow | Depth::Drop) => return false,
                (Elem::Field(_), Depth::Drop) if self.holder_has_dtor => return true,
                _ => {}
            }
        }
        true
    }
}

/// `'a: 'b` relations needed to assign a `from` to a `to`.
pub fn relate(from: Ty, to: Ty) -> Vec<(Region, Region)> {
    match (from, to) {
        (Ty::Int, Ty::Int) | (Ty::Own, Ty::Own) => vec![],
        (Ty::Shared(a), Ty::Shared(b))
        | (Ty::Mut(a), Ty::Mut(b))
        | (Ty::Holder(a), Ty::Holder(b)) => vec![(a, b)],
        // Invariant behind `&mut`.
        (Ty::MutHolder(a, s), Ty::MutHolder(b, t)) => vec![(a, b), (s, t), (t, s)],
        _ => panic!("cannot assign a {from:?} to a {to:?}"),
    }
}

/// Everything rustc's fact generation would say about `body`.
pub fn facts_of(body: &Body) -> Facts {
    let mut e = Emitter::new(body);
    e.universal_regions();
    e.entry();
    e.signature();
    for b in 0..body.blocks.len() {
        for (s, stmt) in body.blocks[b].stmts.iter().enumerate() {
            e.statement(b, s, stmt);
        }
        e.terminator(b, &body.blocks[b].term);
    }
    e.types();
    e.finish()
}

struct Emitter<'a> {
    body: &'a Body,
    f: Facts,
    /// Statements and terminators before each block.
    before: Vec<u32>,
    /// Move paths of the fields that are assigned or moved on their own. The path of a local has the
    /// number of the local.
    field_paths: HashMap<(LocalId, u8), u32>,
    loans: Vec<Loan>,
    next_loan: u32,
    /// Regions are numbered again: universal regions first, then those of the locals, then those of
    /// the body in order of appearance.
    regions: HashMap<Region, u32>,
}

impl<'a> Emitter<'a> {
    fn new(body: &'a Body) -> Self {
        let mut before = Vec::new();
        let mut n = 0;
        for block in &body.blocks {
            before.push(n);
            n += block.stmts.len() as u32 + 1;
        }

        let mut e = Emitter {
            body,
            f: Facts { n_points: 2 * n, n_vars: body.locals.len() as u32, ..Facts::default() },
            before,
            field_paths: HashMap::new(),
            loans: Vec::new(),
            next_loan: 0,
            regions: (0..body.n_universals).map(|r| (r, r)).collect(),
        };
        for ty in &body.locals {
            for r in ty.regions() {
                e.region(r);
            }
        }

        // Loans and field paths must be known before the first fact is emitted.
        let mut n_paths = body.locals.len() as u32;
        let mut touch = |place: Place| {
            if let (Place::Field(l, f), false) = (place, body.holder_has_dtor) {
                e.field_paths.entry((l, f)).or_insert_with(|| {
                    n_paths += 1;
                    n_paths - 1
                });
            }
        };
        for block in &body.blocks {
            for stmt in &block.stmts {
                if let Stmt::Assign(place, rvalue) = stmt {
                    touch(*place);
                    for op in rvalue.operands() {
                        if let Operand::Move(place) = op {
                            touch(place);
                        }
                    }
                    if let Rvalue::Ref { place, mutable, .. } = *rvalue {
                        if body.is_tracked(place) {
                            e.loans.push(Loan { place, mutable });
                        }
                    }
                }
            }
            if let Term::Call { args, dest, .. } = &block.term {
                touch(*dest);
                for op in args {
                    if let Operand::Move(place) = op {
                        touch(*place);
                    }
                }
            }
        }
        e.f.n_paths = n_paths;
        e
    }

    fn region(&mut self, r: Region) -> u32 {
        let next = self.regions.len() as u32;
        *self.regions.entry(r).or_insert(next)
    }

    fn start(&self, b: BlockId, s: usize) -> u32 {
        2 * (self.before[b] + s as u32)
    }

    /// The move path of a place, and whether it is the path of exactly this place or of a parent.
    fn path(&self, place: Place) -> (u32, bool) {
        let local = place.local() as u32;
        match place {
            Place::Local(_) => (local, true),
            Place::Field(l, f) => match self.field_paths.get(&(l, f)) {
                Some(&path) => (path, true),
                None => (local, false),
            },
            Place::Deref(_) | Place::DerefField(..) => (local, false),
        }
    }

    fn universal_regions(&mut self) {
        let n = self.body.n_universals;
        let fn_body = n - 1;
        for u in 0..n {
            self.f.universal_region.push(u);
            self.f.placeholder.push((u, self.loans.len() as u32 + u));
            if u != STATIC {
                self.f.known_placeholder_subset.push((STATIC, u));
            }
            if u != fn_body {
                self.f.known_placeholder_subset.push((u, fn_body));
            }
        }
        self.f.known_placeholder_subset.extend(self.body.declared.iter().copied());
    }

    fn entry(&mut self) {
        for l in 0..self.body.locals.len() {
            self.f.path_is_var.push((l as u32, l as u32));
            if (1..=self.body.n_args).contains(&l) {
                self.f.path_assigned_at_base.push((l as u32, 0));
            } else {
                self.f.path_moved_at_base.push((l as u32, 0));
            }
        }
        let mut fields: Vec<_> = self.field_paths.iter().map(|(&(l, _), &path)| (path, l)).collect();
        fields.sort();
        for (path, l) in fields {
            self.f.child_path.push((path, l as u32));
        }
    }

    fn signature(&mut self) {
        for &(a, b) in &self.body.signature {
            let (a, b) = (self.region(a), self.region(b));
            for (x, y) in [(a, b), (b, a)] {
                for p in 0..self.f.n_points {
                    self.f.subset_base.push((x, y, p));
                }
            }
        }
    }

    fn types(&mut self) {
        let dropped: Vec<LocalId> = (0..self.body.locals.len())
            .filter(|&l| self.f.var_dropped_at.iter().any(|&(v, _)| v == l as u32))
            .collect();
        for (l, ty) in self.body.locals.iter().enumerate() {
            for r in ty.regions() {
                let r = self.region(r);
                self.f.use_of_var_derefs_origin.push((l as u32, r));
                if dropped.contains(&l) && self.body.holder_has_dtor {
                    self.f.drop_of_var_derefs_origin.push((l as u32, r));
                }
            }
        }
    }

    fn finish(mut self) -> Facts {
        self.f.n_origins = self.regions.len() as u32;
        self.f.n_loans = self.loans.len() as u32 + self.body.n_universals;
        self.f
    }

    fn subset(&mut self, (a, b): (Region, Region), mid: u32) {
        // `OutlivesConstraintSet::push` drops `'a: 'a`.
        if a != b {
            let pair = (self.region(a), self.region(b));
            self.f.subset_base.push((pair.0, pair.1, mid));
        }
    }

    /// Accesses conflicting with a loan invalidate it, wherever the loan may be live.
    fn access(&mut self, place: Place, depth: Depth, write: bool, start: u32) {
        for (loan, borrow) in self.loans.iter().enumerate() {
            if (write || borrow.mutable) && self.body.conflicts(borrow.place, place, depth) {
                self.f.loan_invalidated_at.push((start, loan as u32));
            }
        }
    }

    fn path_access(&mut self, place: Place, mid: u32) {
        self.f.path_accessed_at_base.push((self.path(place).0, mid));
    }

    fn consume(&mut self, operand: Operand, start: u32) {
        let mid = start + 1;
        match operand {
            Operand::Copy(place) => {
                self.f.var_used_at.push((place.local() as u32, mid));
                self.path_access(place, mid);
                self.access(place, Depth::Deep, false, start);
            }
            Operand::Move(place) => {
                self.f.var_used_at.push((place.local() as u32, mid));
                self.path_access(place, mid);
                self.f.path_moved_at_base.push((self.path(place).0, mid));
                self.access(place, Depth::Deep, true, start);
            }
            Operand::Const => {}
        }
    }

    /// Everything about writing to `dest` except its initialization.
    fn write(&mut self, dest: Place, depth: Depth, start: u32) {
        let (mid, local) = (start + 1, dest.local() as u32);
        if let Place::Local(_) = dest {
            self.f.var_defined_at.push((local, mid));
        } else {
            self.f.var_used_at.push((local, mid));
        }
        self.access(dest, depth, true, start);
        // Overwriting `x` or `*x` kills the loans of every path that starts with `x`; overwriting a
        // field kills the loans that overlap with it.
        for (loan, borrow) in self.loans.iter().enumerate() {
            let killed = match dest {
                Place::Local(l) | Place::Deref(l) => borrow.place.local() == l,
                _ => self.body.conflicts(borrow.place, dest, Depth::Deep),
            };
            if killed {
                self.f.loan_killed_at.push((loan as u32, mid));
            }
        }
    }

    fn operand_ty(&self, operand: Operand, dest: Ty) -> Ty {
        match (operand, dest) {
            (Operand::Copy(place) | Operand::Move(place), _) => self.body.place_ty(place),
            (Operand::Const, Ty::Shared(_)) => Ty::Shared(STATIC),
            (Operand::Const, dest) => dest,
        }
    }

    fn statement(&mut self, b: BlockId, s: usize, stmt: &Stmt) {
        let start = self.start(b, s);
        let mid = start + 1;
        self.f.cfg_edge.push((start, mid));
        self.f.cfg_edge.push((mid, mid + 1));
        match stmt {
            Stmt::Nop => {}
            Stmt::StorageLive(l) => self.f.var_defined_at.push((*l as u32, mid)),
            Stmt::StorageDead(l) => {
                self.f.var_defined_at.push((*l as u32, mid));
                self.access(Place::Local(*l), Depth::Shallow, true, start);
                for (loan, borrow) in self.loans.iter().enumerate() {
                    if borrow.place.local() == *l {
                        self.f.loan_killed_at.push((loan as u32, mid));
                    }
                }
            }
            Stmt::Assign(dest, rvalue) => {
                let dest_ty = self.body.place_ty(*dest);
                match *rvalue {
                    Rvalue::Use(operand) => {
                        self.consume(operand, start);
                        let ty = self.operand_ty(operand, dest_ty);
                        for pair in relate(ty, dest_ty) {
                            self.subset(pair, mid);
                        }
                    }
                    Rvalue::Discriminant(place) => {
                        self.f.var_used_at.push((place.local() as u32, mid));
                        self.path_access(place, mid);
                        self.access(place, Depth::Shallow, false, start);
                    }
                    Rvalue::Holder { region, fields } => {
                        for (operand, field_ty) in fields.iter().zip([Ty::Shared(region), Ty::Own]) {
                            self.consume(*operand, start);
                            for pair in relate(self.operand_ty(*operand, field_ty), field_ty) {
                                self.subset(pair, mid);
                            }
                        }
                        for pair in relate(Ty::Holder(region), dest_ty) {
                            self.subset(pair, mid);
                        }
                    }
                    Rvalue::Ref { region, mutable, place } => {
                        self.f.var_used_at.push((place.local() as u32, mid));
                        self.path_access(place, mid);
                        self.access(place, Depth::Deep, mutable, start);
                        if self.body.is_tracked(place) {
                            let (loan, region) = (self.next_loan, self.region(region));
                            self.next_loan += 1;
                            self.f.loan_issued_at.push((region, loan, mid));
                        }
                        if place.goes_through_reference() {
                            // Reborrow: the reference must outlive the new one.
                            let outer = self.body.locals[place.local()].regions()[0];
                            self.subset((outer, region), mid);
                        }
                        let ty = match (self.body.place_ty(place), mutable) {
                            (Ty::Int, false) => Ty::Shared(region),
                            (Ty::Int, true) => Ty::Mut(region),
                            (Ty::Holder(s), true) => Ty::MutHolder(region, s),
                            (ty, _) => panic!("no such borrow of a {ty:?}"),
                        };
                        for pair in relate(ty, dest_ty) {
                            self.subset(pair, mid);
                        }
                    }
                }
                self.write(*dest, Depth::Shallow, start);
                if let (path, true) = self.path(*dest) {
                    self.f.path_assigned_at_base.push((path, mid));
                }
            }
        }
    }

    fn terminator(&mut self, b: BlockId, term: &Term) {
        let start = self.start(b, self.body.blocks[b].stmts.len());
        let mid = start + 1;
        self.f.cfg_edge.push((start, mid));
        for next in term.successors() {
            self.f.cfg_edge.push((mid, self.start(next, 0)));
        }
        match term {
            Term::Goto(_) | Term::Unreachable => {}
            Term::Switch(operand, _) => self.consume(*operand, start),
            Term::Drop { local, .. } => {
                self.f.var_dropped_at.push((*local as u32, mid));
                self.access(Place::Local(*local), Depth::Drop, true, start);
            }
            Term::Call { args, dest, subsets, next, .. } => {
                for arg in args {
                    self.consume(*arg, start);
                }
                self.write(*dest, Depth::Deep, start);
                for &pair in subsets {
                    self.subset(pair, mid);
                }
                if let (path, true) = self.path(*dest) {
                    self.f.path_assigned_at_base.push((path, self.start(*next, 0)));
                }
            }
            Term::Return | Term::Resume => {
                if let Term::Return = term {
                    self.f.var_used_at.push((0, mid));
                }
                // Local variables are gone now.
                for (loan, borrow) in self.loans.iter().enumerate() {
                    if !borrow.place.goes_through_reference() {
                        self.f.loan_invalidated_at.push((start, loan as u32));
                    }
                }
            }
        }
    }
}

impl Rvalue {
    fn operands(&self) -> Vec<Operand> {
        match self {
            Rvalue::Use(op) => vec![*op],
            Rvalue::Holder { fields, .. } => fields.to_vec(),
            Rvalue::Ref { .. } | Rvalue::Discriminant(_) => vec![],
        }
    }
}

/// Prints the body like MIR, with the `Start` point of every statement. Region numbers are those of
/// the facts (`facts_of`), and `bwN` marks the loan a borrow creates.
pub fn show(body: &Body) -> String {
    use std::fmt::Write as _;
    let mut e = Emitter::new(body);
    // Emit everything once: that numbers the regions exactly as in the facts.
    e.signature();
    for b in 0..body.blocks.len() {
        for (s, stmt) in body.blocks[b].stmts.iter().enumerate() {
            e.statement(b, s, stmt);
        }
        e.terminator(b, &body.blocks[b].term);
    }
    let regions = e.regions;
    let r = |r: Region| match r {
        STATIC => "'static".to_string(),
        r if r == body.n_universals - 1 => "'fn_body".to_string(),
        r if r < body.n_universals => format!("'u{r}"),
        r => regions.get(&r).map_or("'_".to_string(), |r| format!("'{r}")),
    };
    let ty = |t: Ty| match t {
        Ty::Int => "i32".to_string(),
        Ty::Own => "String".to_string(),
        Ty::Shared(a) => format!("&{} i32", r(a)),
        Ty::Mut(a) => format!("&{} mut i32", r(a)),
        Ty::Holder(a) => format!("Holder<{}>", r(a)),
        Ty::MutHolder(a, b) => format!("&{} mut Holder<{}>", r(a), r(b)),
    };
    let place = |p: Place| match p {
        Place::Local(l) => format!("_{l}"),
        Place::Field(l, f) => format!("_{l}.{f}"),
        Place::Deref(l) => format!("*_{l}"),
        Place::DerefField(l, f) => format!("(*_{l}).{f}"),
    };
    let operand = |o: Operand| match o {
        Operand::Copy(p) => format!("copy {}", place(p)),
        Operand::Move(p) => format!("move {}", place(p)),
        Operand::Const => "const".to_string(),
    };
    let block = |b: Option<BlockId>| b.map_or(String::new(), |b| format!(" unwind bb{b}"));

    let mut out = String::new();
    let relations = |pairs: &[(Region, Region)]| {
        pairs.iter().map(|&(a, b)| format!("{}: {}", r(a), r(b))).collect::<Vec<_>>().join(", ")
    };
    writeln!(out, "declared: {}", relations(&body.declared)).unwrap();
    if body.holder_has_dtor {
        writeln!(out, "Holder has a destructor").unwrap();
    }
    for (l, &t) in body.locals.iter().enumerate() {
        let what = match l {
            0 => " // return place",
            l if l <= body.n_args => " // parameter",
            _ => "",
        };
        writeln!(out, "let _{l}: {};{what}", ty(t)).unwrap();
    }
    writeln!(out, "at every point: {} (and the reverse)", relations(&body.signature)).unwrap();
    let mut point = 0;
    let mut loan = 0;
    for (b, data) in body.blocks.iter().enumerate() {
        writeln!(out, "bb{b}:").unwrap();
        for stmt in &data.stmts {
            let text = match stmt {
                Stmt::Nop => "nop".to_string(),
                Stmt::StorageLive(l) => format!("StorageLive(_{l})"),
                Stmt::StorageDead(l) => format!("StorageDead(_{l})"),
                Stmt::Assign(dest, value) => {
                    let value = match value {
                        Rvalue::Use(op) => operand(*op),
                        Rvalue::Discriminant(p) => format!("discriminant({})", place(*p)),
                        Rvalue::Holder { region, fields } => format!(
                            "Holder::<{}>({}, {}, const)",
                            r(*region),
                            operand(fields[0]),
                            operand(fields[1])
                        ),
                        Rvalue::Ref { region, mutable, place: p } => {
                            let mutability = if *mutable { "mut " } else { "" };
                            let mut text = format!("&{} {mutability}{}", r(*region), place(*p));
                            if body.is_tracked(*p) {
                                write!(text, "  // bw{loan}").unwrap();
                                loan += 1;
                            }
                            text
                        }
                    };
                    format!("{} = {value}", place(*dest))
                }
            };
            writeln!(out, "  {point:3}  {text}").unwrap();
            point += 2;
        }
        let text = match &data.term {
            Term::Goto(b) => format!("goto bb{b}"),
            Term::Switch(op, targets) => {
                let targets: Vec<String> = targets.iter().map(|b| format!("bb{b}")).collect();
                format!("switch({}) -> [{}]", operand(*op), targets.join(", "))
            }
            Term::Drop { local, next, unwind } => {
                format!("drop(_{local}) -> bb{next}{}", block(*unwind))
            }
            Term::Call { args, dest, subsets, next, unwind } => format!(
                "{} = call({}) where {{{}}} -> bb{next}{}",
                place(*dest),
                args.iter().map(|&a| operand(a)).collect::<Vec<_>>().join(", "),
                relations(subsets),
                block(*unwind)
            ),
            Term::Return => "return".to_string(),
            Term::Resume => "resume".to_string(),
            Term::Unreachable => "unreachable".to_string(),
        };
        writeln!(out, "  {point:3}  {text}").unwrap();
        point += 2;
    }
    out
}
