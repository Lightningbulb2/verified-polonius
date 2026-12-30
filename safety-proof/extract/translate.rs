//! Translates a function from rustc's MIR into the language of `Safety/Lang.lean`, and writes it down together with the
//! facts of rustc, as numbers that `Testing/Real.lean` reads. A node of the translation is a statement or terminator of
//! the MIR, with the same number, so that both have the same points.
//!
//! What this file does is not proved. It says "no" (`Err`) to everything that the language does not have.
//!
//! What happens at a drop is written out, too (`drop_code`): rustc does this only after borrow checking. The nodes for it come
//! after those of the MIR, and rustc has no facts for them. `Testing/Read.lean` adds these.
//!
//! Type parameters and types whose inside is not known are black boxes (`Safety/Generic.lean`). Some operations are
//! written as calls of unknown functions, of which only the signature is known: constants with references in them,
//! changing a value into a trait object, filling an array with pointers, and the like.
use crate::arrays::{self, Changes, Index};
use crate::types::*;
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_borrowck::consumers::{BodyWithBorrowckFacts, TwoPhaseActivation};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir::visit::{MutatingUseContext, NonUseContext, PlaceContext, Visitor};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, GenericArgs, Ty, TyCtxt, TypeVisitableExt};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

pub struct Translate<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    facts: &'a BodyWithBorrowckFacts<'tcx>,
    types: Types<'tcx>,
    /// The relations between lifetimes at each point.
    rows: HashMap<usize, Vec<(usize, usize)>>,
    /// The same at all points.
    every: BTreeSet<(usize, usize)>,
    own: BTreeMap<usize, usize>,
    local: BTreeSet<usize>,
    sigs: Vec<String>,
    /// Relations that rustc checks in another way: `'static: 'a` and `T: 'a` for the lifetimes of a call.
    more: Vec<(usize, usize, usize)>,
    /// Nodes that do nothing here, but change a variable for rustc.
    idle: BTreeSet<usize>,
    /// Variables for borrows that only are there to check that the guards of a `match` do not change what is matched.
    fake: BTreeSet<usize>,
    remarks: BTreeSet<String>,
    /// The names of the functions that are called, in the order of `sigs`.
    names: Vec<String>,
    /// The number of nodes in the MIR, the code of those that come after them, and variables that only these use.
    count: usize,
    extra: Vec<String>,
    temps: Vec<T>,
    /// A variable for results that nobody looks at.
    unit: Option<usize>,
    /// Variables that are dropped with code. After a move from one of these it is written down that the variable is empty.
    dropped: BTreeSet<Local>,
    /// The drop that is written out is one of a whole variable. (To drop a part of one counts as a use of the variable.)
    dropped_whole: bool,
    /// Parts of variables that an instruction moves away.
    moved: Vec<Place<'tcx>>,
    /// Instructions that have been given a new node, because of a two-phase borrow or an index: the node in the MIR.
    late: BTreeSet<usize>,
    /// The references to elements of arrays that an instruction needs.
    changes: Changes<'tcx>,
    /// For new nodes one of the MIR where the same relations between lifetimes hold, and some more relations.
    like: HashMap<usize, (usize, Vec<(usize, usize)>)>,
}

fn ids(l: impl IntoIterator<Item = Vec<usize>>) -> String {
    let rows: Vec<_> = l.into_iter().collect();
    let mut s = format!("{} ", rows.len());
    for r in rows { for x in r { write!(s, "{x} ").unwrap() } }
    s
}

/// The lifetime `a` becomes `b`, and also the other way round behind a `&mut`.
fn relate(a: usize, both: bool, b: usize, point: usize) -> impl Iterator<Item = (usize, usize, usize)> {
    [(a, b, point), (b, a, point)].into_iter().take(1 + both as usize)
}

fn to_unwind(u: Option<usize>) -> String { u.map_or("0".into(), |u| format!("1 {u}")) }

/// What an operand is: code, or a constant that the language does not have.
type Arg = Option<String>;

/// Looks at what happens between a two-phase borrow of `place` and its first use.
struct Between<'a, 'tcx> {
    body: &'a Body<'tcx>,
    place: Place<'tcx>,
    /// The variable is read, or another one that could have borrowed from it before.
    read: bool,
    /// Variables whose storage begins here.
    new: BTreeSet<Local>,
    /// The place is another one afterwards: a pointer on the way to it was changed.
    changed: bool,
}

impl<'a, 'tcx> Visitor<'tcx> for Between<'a, 'tcx> {
    fn visit_statement(&mut self, s: &Statement<'tcx>, l: Location) {
        if let StatementKind::StorageLive(x) = s.kind { self.new.insert(x); }
        self.super_statement(s, l)
    }

    fn visit_place(&mut self, p: &Place<'tcx>, context: PlaceContext, _: Location) {
        if p.local != self.place.local {
            self.read |= context.is_use() && !self.new.contains(&p.local) && self.body.local_decls[p.local].ty.has_free_regions();
            return
        }
        let same = |a: &PlaceElem<'tcx>, b: &PlaceElem<'tcx>| match (a, b) {
            (ProjectionElem::Field(i, _), ProjectionElem::Field(j, _)) => i == j,
            (ProjectionElem::Downcast(_, i), ProjectionElem::Downcast(_, j)) => i == j,
            _ => true,
        };
        let (short, long) = (p.projection, self.place.projection);
        let before = short.len() < long.len() && short.iter().zip(long).all(|(a, b)| same(&a, &b)) && long[short.len()..].contains(&ProjectionElem::Deref);
        match context {
            PlaceContext::NonMutatingUse(_) => self.read = true,
            PlaceContext::MutatingUse(MutatingUseContext::Borrow | MutatingUseContext::RawBorrow) => self.read = true,
            PlaceContext::MutatingUse(_) => self.changed |= before,
            PlaceContext::NonUse(NonUseContext::StorageDead | NonUseContext::StorageLive) => self.changed = true,
            PlaceContext::NonUse(_) => {}
        }
    }
}

impl<'a, 'tcx> Translate<'a, 'tcx> {
    fn whole(&self, t: Ty<'tcx>) -> No<T> { self.types.whole(t) }
    fn num(&self, r: usize) -> usize { self.types.num(r) }

    fn write(&self, t: &T, s: &mut String) { t.write(s, &|r| self.num(r)) }

    fn place(&self, p: &Place<'tcx>) -> No<String> {
        let mut path = vec![];
        let mut at = PlaceTy::from_ty(self.body.local_decls[p.local].ty);
        for e in p.projection {
            let here = self.whole(at.ty)?;
            let inside = |what: &str| -> No<()> {
                if !matches!(here, T::Named(..)) { return Ok(()) }
                let kind = match at.ty.kind() {
                    ty::Array(..) | ty::Slice(_) => "an array with pointers".into(),
                    ty::Adt(d, _) if d.is_union() => "a union".into(),
                    ty::Adt(d, _) if d.did().is_local() => "a type that contains itself, or is large".into(),
                    ty::Adt(d, _) => format!("a library type ({})", self.tcx.def_path_str(d.did())),
                    _ => "another black box".to_string(),
                };
                Err(format!("{what} of {kind}"))
            };
            match e {
                ProjectionElem::Deref => {
                    if at.ty.is_raw_ptr() { return no("raw pointer followed") }
                    inside("inside")?;
                    path.push("D")
                }
                ProjectionElem::Downcast(_, v) => {
                    inside("part")?;
                    let ty::Adt(def, _) = self.types.reveal(at.ty).kind() else { return no("other place") };
                    for _ in 0..v.as_usize() { path.push("R") }
                    if v.as_usize() + 1 < def.variants().len() { path.push("L") }
                }
                ProjectionElem::Field(i, _) => {
                    inside("part")?;
                    match at.ty.kind() {
                        ty::Tuple(_) | ty::Closure(..) => {}
                        ty::Adt(d, _) if !at.ty.is_box() && !d.is_union() && !d.is_unsafe_cell() => {}
                        _ => return no("field of something else"),
                    }
                    for _ in 0..i.as_usize() { path.push("S") }
                    path.push("F")
                }
                ProjectionElem::ConstantIndex { offset, from_end, .. } if self.types.is_apart(at.ty) && !matches!(here, T::Named(..)) => {
                    let length = self.types.length(at.ty).ok_or("other place")?;
                    for _ in 0..if from_end { length - offset } else { offset } { path.push("S") }
                    path.push("F")
                }
                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. } | ProjectionElem::Subslice { .. } => {
                    inside("part")?;
                    let element = at.ty.builtin_index().ok_or("other place")?;
                    if here != T::Int { return no("other place") }
                    if self.whole(element)? != T::Int { return no("part of an array of structs") }
                }
                _ => return no("other place"),
            }
            at = at.projection_ty(self.tcx, e);
        }
        Ok(format!("{} {} {}", p.local.as_usize(), path.len(), path.iter().map(|s| format!("{s} ")).collect::<String>()))
    }

    fn place_ty(&self, p: &Place<'tcx>) -> Ty<'tcx> { self.types.reveal(p.ty(self.body, self.tcx).ty) }
    fn is_empty(&self, t: Ty<'tcx>) -> bool {
        self.tcx.layout_of(self.body.typing_env(self.tcx).as_query_input(t)).is_ok_and(|l| l.is_zst())
    }

    fn operand(&self, o: &Operand<'tcx>) -> No<Arg> {
        match o {
            Operand::Copy(p) => Ok(Some(format!("C {}", self.place(p)?))),
            Operand::Move(p) => Ok(Some(format!("M {}", self.place(p)?))),
            Operand::Constant(c) => {
                let t = c.const_.ty();
                if self.whole(t)? != T::Int { return Ok(None) }
                if t.is_fn() || t.is_unit() || t.is_never() || self.is_empty(t) { return Ok(Some("c 0 ".into())) }
                Ok(c.const_.try_eval_bits(self.tcx, self.body.typing_env(self.tcx)).map(|n| format!("c {n} ")))
            }
            _ => Ok(None),
        }
    }

    /// An expression that uses all these operands.
    fn all(&self, os: &[&Operand<'tcx>]) -> No<Arg> {
        let mut s = String::new();
        for o in os {
            let Some(o) = self.operand(o)? else { return Ok(None) };
            write!(s, "P o {o}").unwrap()
        }
        Ok(Some(s + "o c 0 "))
    }

    /// A number that is not known. The operands are used.
    fn number(&self, two: bool, os: &[&Operand<'tcx>]) -> No<Arg> {
        let mut s = format!("n {} ", two as u8);
        for o in os { if let Some(o) = self.operand(o)? { write!(s, "P o {o}").unwrap() } }
        Ok(Some(s + "o c 0 "))
    }

    /// For an element of an array of structs, or of something with pointers, that is only read: what the unknown function
    /// gets that reads it. This is the array itself if it holds no pointers, otherwise the shared reference to it.
    fn element(&self, p: &Place<'tcx>) -> No<Option<Operand<'tcx>>> {
        let Some(i) = p.projection.iter().position(|e| matches!(e, ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. } | ProjectionElem::Subslice { .. }))
            else { return Ok(None) };
        let before = |n: usize| Place { local: p.local, projection: self.tcx.mk_place_elems(&p.projection[..n]) };
        let array = self.whole(self.place_ty(&before(i)))?;
        if self.place(p).is_ok() { return Ok(None) }
        if array == T::Int { return Ok(Some(Operand::Copy(before(i)))) }
        if i == 0 || p.projection[i - 1] != ProjectionElem::Deref { return Ok(None) }
        let r = before(i - 1);
        Ok(if matches!(self.place_ty(&r).kind(), ty::Ref(_, _, m) if m.is_not()) { Some(Operand::Copy(r)) } else { None })
    }

    /// `None` for something that has to be the call of an unknown function.
    fn rvalue(&self, e: &Rvalue<'tcx>, to: &T) -> No<Arg> {
        let t = self.whole(e.ty(self.body, self.tcx))?;
        let make = |s: Arg| s.map(|s| format!("e {s}"));
        match e {
            Rvalue::Ref(_, BorrowKind::Shared, p) | Rvalue::Use(Operand::Copy(p) | Operand::Move(p), ..) if self.element(p)?.is_some() => return Ok(None),
            Rvalue::Ref(r, kind, p) => return match kind {
                BorrowKind::Shared => Ok(Some(format!("r {} {}", self.num(self.types.region(*r)?), self.place(p)?))),
                BorrowKind::Mut { .. } => Ok(Some(format!("m {} {}", self.num(self.types.region(*r)?), self.place(p)?))),
                _ => no("other borrow"),
            },
            Rvalue::Discriminant(p) => {
                let ty::Adt(def, _) = self.place_ty(p).kind() else { return no("discriminant of something else") };
                if matches!(self.whole(self.place_ty(p))?, T::Named(..)) { return no("discriminant of a black box") }
                if !def.is_enum() || def.variants().is_empty() { return no("discriminant of something else") }
                let values: Vec<_> = def.discriminants(self.tcx).map(|(_, d)| d.val.to_string()).collect();
                return Ok(Some(format!("t {}{} {} ", self.place(p)?, values.len(), values.join(" "))))
            }
            Rvalue::Cast(CastKind::Transmute | CastKind::BoxDerefTransmute, ..) => return no("transmute"),
            _ => {}
        }
        if !t.same(to) { return Ok(None) }
        match e {
            Rvalue::Use(o, ..) => match self.operand(o)? {
                Some(o) => Ok(Some(format!("e o {o}"))),
                None if t == T::Int => self.number(false, &[]),
                None => match o {
                    // a constant without any bits, such as `S {}`
                    Operand::Constant(c) if self.is_empty(c.const_.ty()) => Ok(make(t.zero())),
                    _ => Ok(None),
                },
            },
            // the number of a raw pointer: nothing follows it
            Rvalue::RawPtr(..) => self.number(false, &[]),
            Rvalue::BinaryOp(op, os) => {
                if !op.is_overflowing() && t != T::Int { return no("comparison with three results") }
                self.number(op.is_overflowing(), &[&os.0, &os.1])
            }
            Rvalue::UnaryOp(_, o) if t == T::Int => self.number(false, &[o]),
            Rvalue::UnaryOp(..) => no("other expression"),
            Rvalue::Repeat(o, _) => if t == T::Int { self.number(false, &[o]) } else { Ok(None) },
            Rvalue::Cast(kind, o, _) => {
                if t == T::Int { return self.number(false, &[o]) }
                // this can make the lifetime of a trait object shorter, also behind a `&mut`
                if matches!(kind, CastKind::PointerCoercion(..)) && t.has_box() { return Ok(None) }
                if !self.whole(o.ty(self.body, self.tcx))?.same(&t) { return Ok(None) }
                Ok(self.operand(o)?.map(|o| format!("e o {o}")))
            }
            Rvalue::Aggregate(kind, os) => {
                let fields = |os: &rustc_index::IndexVec<FieldIdx, Operand<'tcx>>| self.all(&os.iter().collect::<Vec<_>>());
                match **kind {
                    AggregateKind::Tuple => Ok(make(fields(os)?)),
                    AggregateKind::Array(_) if matches!(t, T::Pair(..)) => Ok(make(fields(os)?)),
                    AggregateKind::Array(_) | AggregateKind::RawPtr(..) =>
                        if t == T::Int { self.number(false, &os.iter().collect::<Vec<_>>()) } else { Ok(None) },
                    AggregateKind::Adt(id, v, args, _, None) => {
                        let def = self.tcx.adt_def(id);
                        if def.is_union() || def.is_unsafe_cell() { return no("other expression") }
                        if matches!(t, T::Named(..)) { return Ok(None) }
                        if def.is_struct() { return Ok(make(fields(os)?)) }
                        match fields(os)? { Some(f) => self.of_enum(def, v, args, f).map(Some), None => Ok(None) }
                    }
                    AggregateKind::Adt(..) => no("other expression"),
                    AggregateKind::Closure(..) => if matches!(t, T::Named(..)) { Ok(None) } else { Ok(make(fields(os)?)) },
                    AggregateKind::Coroutine(..) | AggregateKind::CoroutineClosure(..) => Ok(None),
                }
            }
            Rvalue::ThreadLocalRef(_) => Ok(None),
            _ => no("other expression"),
        }
    }

    fn of_enum(&self, def: ty::AdtDef<'tcx>, v: VariantIdx, args: GenericArgs<'tcx>, inside: String) -> No<String> {
        let mut rest = self.whole(Ty::new_adt(self.tcx, def, args))?.unfold();
        let mut s = "e ".to_string();
        for i in 0..=v.as_usize() {
            if i + 1 == def.variants().len() { break }
            let T::Sum(a, b) = rest else { return no("other expression") };
            if i < v.as_usize() { s.push_str("R "); self.write(&a, &mut s) } else { s.push_str("L "); self.write(&b, &mut s) }
            rest = *b;
        }
        Ok(s + &inside)
    }

    /// The operands of an expression that is written as the call of an unknown function.
    fn operands<'b>(e: &'b Rvalue<'tcx>) -> Vec<&'b Operand<'tcx>> {
        match e {
            Rvalue::Use(o, ..) | Rvalue::Repeat(o, _) | Rvalue::Cast(_, o, _) | Rvalue::UnaryOp(_, o) => vec![o],
            Rvalue::BinaryOp(_, os) => vec![&os.0, &os.1],
            Rvalue::Aggregate(_, os) => os.iter().collect(),
            _ => vec![],
        }
    }

    /// What is reached from `a` at a node.
    fn after(&self, node: usize, a: usize, back: bool) -> BTreeSet<usize> {
        let empty = vec![];
        let (node, more) = self.like.get(&node).map_or((node, &empty), |(n, l)| (*n, l));
        let rows = self.rows.get(&(2 * node + 1)).unwrap_or(&empty);
        let mut seen = BTreeSet::from([a]);
        let mut todo = vec![a];
        while let Some(x) = todo.pop() {
            for &(p, q) in rows.iter().chain(more) {
                let (p, q) = if back { (q, p) } else { (p, q) };
                if p == x && seen.insert(q) { todo.push(q) }
            }
        }
        seen
    }

    /// The call of a function with the types `inputs` and `output`. Lifetimes in them that rustc does not know are
    /// those that the call chooses. The result is the number of the signature, and the lifetimes for it.
    fn function(&mut self, node: usize, inputs: Vec<Ty<'tcx>>, output: Ty<'tcx>, given: Vec<Ty<'tcx>>, to: Ty<'tcx>,
        callee: Option<(DefId, GenericArgs<'tcx>)>, name: String) -> No<String> {
        let mut all = inputs.clone();
        all.push(output);
        let required = self.types.required(&all, callee);
        let inputs: Vec<T> = inputs.iter().map(|t| self.whole(*t)).collect::<No<_>>()?;
        let output = self.whole(output)?;
        // each lifetime that this call chooses is related to those of the arguments and of the result
        let mut can: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        let mut meet = |u: usize, with: BTreeSet<usize>| {
            can.entry(u).and_modify(|c| *c = c.intersection(&with).copied().collect()).or_insert(with);
        };
        for (g, a) in inputs.iter().zip(given) {
            let a = self.whole(a)?;
            if !g.same(&a) { return no("call with arguments of another type") }
            for ((u, both), (a, _)) in g.places().into_iter().zip(a.places()) {
                if !self.types.is_new(u) { continue }
                meet(u, self.after(node, a, false));
                if both { meet(u, self.after(node, a, true)) }
            }
        }
        let d = self.whole(to)?;
        // rustc does not write down what it finds out about the lifetimes of `impl Trait`
        let hidden = self.types.reveal(to) != to;
        if !output.same(&d) { return Err(format!("call with a result of another type ({output:?}, {d:?})").chars().take(300).collect()) }
        for ((u, both), (d, _)) in output.places().into_iter().zip(d.places()) {
            if !self.types.is_new(u) || hidden { continue }
            meet(u, self.after(node, d, true));
            if both { meet(u, self.after(node, d, false)) }
        }
        if hidden { for ((u, _), (d, _)) in output.places().into_iter().zip(d.places()) { can.entry(u).or_insert(BTreeSet::from([d])); } }
        let choose = |r: usize| -> Option<usize> {
            if !self.types.is_new(r) { return Some(r) }
            let c = can.get(&r)?;
            let free = |c: &&usize| **c > self.types.ordinary && **c < GHOST;
            c.iter().find(|c| free(c) && !self.local.contains(c)).or(c.iter().find(free)).or(c.iter().next()).copied()
        };
        if hidden { for ((u, both), (d, _)) in output.places().into_iter().zip(d.places()) { self.more.extend(relate(choose(u).unwrap_or(d), both, d, 2 * node + 1)) } }
        let mut rho = vec![0];
        let mut index: BTreeMap<usize, usize> = BTreeMap::from([(0, 0)]);
        let mut add = |r: usize, chosen: usize, rho: &mut Vec<usize>| { index.entry(r).or_insert_with(|| { rho.push(chosen); rho.len() - 1 }); };
        for t in inputs.iter().chain([&output]) {
            for (r, _) in t.places() { add(r, choose(r).ok_or("lifetime of a call not found")?, &mut rho) }
        }
        if let Some((_, args)) = callee {
            for r in args.regions().chain(args.types().flat_map(|t| self.types.free(t))) {
                if let Ok(r) = self.types.region(r) { if !self.types.is_new(r) { add(r, r, &mut rho) } }
            }
        }
        let mut ghosts = vec![];
        for (t, r) in required {
            let (Ok(r), Ok(ts)) = (self.types.region(r), self.types.ghosts_in(t)) else { continue };
            let Some(chosen) = choose(r) else { continue };
            for t in ts { add(r, chosen, &mut rho); add(t, t, &mut rho); ghosts.push((t, r)) }
        }
        let mut bounds: BTreeSet<(usize, usize)> = (1..rho.len()).filter(|&i| rho[i] < GHOST).map(|i| (0, i)).collect();
        for (t, r) in ghosts { bounds.insert((index[&t], index[&r])); self.more.push((t, rho[index[&r]], 2 * node + 1)) }
        for (i, &a) in rho.iter().enumerate() {
            if a >= GHOST { continue }
            self.more.push((0, a, 2 * node + 1));
            let after = self.after(node, a, false);
            for (j, b) in rho.iter().enumerate() { if i != j && after.contains(b) { bounds.insert((i, j)); } }
        }
        let mut s = format!("{} {}", rho.len(), ids(bounds.iter().map(|&(a, b)| vec![a, b])));
        write!(s, "{} ", inputs.len()).unwrap();
        for t in inputs.iter().chain([&output]) { t.write(&mut s, &|r| index[&r]) }
        self.sigs.push(s);
        self.names.push(name);
        Ok(format!("{} {}", self.sigs.len(), ids(rho.into_iter().map(|r| vec![self.num(r)]))))
    }

    /// `vec![a, b]` allocates a box, and then writes `[a, b]` into it. This is the second step. Here, the box is made then.
    fn fills(&self, p: &Place<'tcx>) -> bool {
        let t = self.body.local_decls[p.local].ty;
        t.is_box() && matches!(t.expect_boxed_ty().kind(), ty::Adt(d, _) if Some(d.did()) == self.tcx.lang_items().maybe_uninit()) &&
            matches!(p.projection[..], [ProjectionElem::Deref, ProjectionElem::Field(..), ProjectionElem::Field(..)])
    }
    fn filled(&self, x: Local) -> bool {
        self.body.basic_blocks.iter().flat_map(|b| &b.statements).any(|s| matches!(&s.kind, StatementKind::Assign(a) if a.0.local == x && self.fills(&a.0)))
    }

    fn assign(&mut self, p: &Place<'tcx>, e: &Rvalue<'tcx>, node: usize, next: usize) -> No<String> {
        let next = self.emptied(&Self::operands(e), next);
        if self.fills(p) {
            return self.unknown(&Self::operands(e), self.body.local_decls[p.local].ty, &p.local.into(), node, next)
        }
        let to = self.whole(self.place_ty(p))?;
        if self.place_ty(p) != p.ty(self.body, self.tcx).ty {
            let from = self.whole(e.ty(self.body, self.tcx))?;
            if from.same(&to) { for ((a, both), (b, _)) in from.places().into_iter().zip(to.places()) { self.more.extend(relate(a, both, b, 2 * node + 1)) } }
        }
        if let Some(e) = self.rvalue(e, &to)? { return Ok(format!("A {}{e}{next} ", self.place(p)?)) }
        let element = match e { Rvalue::Ref(_, _, q) | Rvalue::Use(Operand::Copy(q) | Operand::Move(q), ..) => self.element(q)?, _ => None };
        let t = e.ty(self.body, self.tcx);
        match &element {
            Some(o) => self.unknown(&[o], t, p, node, next),
            None => self.unknown(&Self::operands(e), t, p, node, next),
        }
    }

    /// The call of an unknown function that gets these operands, and at a second node the assignment of its result. It stands for something
    /// that never panics, so a panic in it would end the program.
    fn unknown(&mut self, os: &[&Operand<'tcx>], t: Ty<'tcx>, to: &Place<'tcx>, node: usize, next: usize) -> No<String> {
        let (mut args, mut inputs) = (vec![], vec![]);
        for o in os { if let Some(s) = self.operand(o)? { args.push(s); inputs.push(o.ty(self.body, self.tcx)) } }
        // rustc relates the type of the variable to that of the value, but not always with the same shape
        let d = to.ty(self.body, self.tcx).ty;
        let whole = self.whole(d)?;
        let t = if self.whole(t)?.same(&whole) { t } else { d };
        let x = self.variable(whole);
        let last = self.node(format!("A {}e o M {x} 0 {next} ", self.place(to)?));
        let call = self.node(String::new());
        let like = self.like.get(&node).cloned().unwrap_or((node, vec![]));
        self.like.insert(call, like);
        let f = self.function(call, inputs.clone(), t, inputs, d, None, "?".into())?;
        self.extra[call - self.count] = format!("K {x} {f}{} {}{last} 0 ", args.len(), args.concat());
        self.late.insert(node);
        Ok(format!("G {call} "))
    }

    fn call(&mut self, func: &Operand<'tcx>, args: &[&Operand<'tcx>], to: Local, node: usize, next: usize, unwind: Option<usize>) -> No<String> {
        let t = func.ty(self.body, self.tcx);
        let callee = match t.kind() {
            ty::FnDef(f, args) => Some((*f, args.no_bound_vars().ok_or("call with bound lifetimes")?)),
            ty::FnPtr(..) => None,
            _ => return no("call of something else"),
        };
        let sig = t.fn_sig(self.tcx);
        let name = callee.map(|(f, _)| self.tcx.def_path_str(f)).unwrap_or_default();
        // these two occur in what `format_args!` and `vec!` stand for
        if sig.safety().is_unsafe() && !name.ends_with("Arguments::<'a>::new") && !name.ends_with("box_assume_init_into_vec_unsafe") {
            return no("call of an unsafe function")
        }
        if sig.skip_binder().inputs().len() != args.len() { return no("call with another number of arguments") }
        let boxes = self.body.local_decls[to].ty.is_box();
        if boxes && name.ends_with("boxed::Box::<T>::new_uninit") && self.filled(to) { self.idle.insert(node); return Ok(format!("G {next} ")) }
        if boxes && name.ends_with("boxed::Box::<T>::new") {
            if let Some(o) = self.operand(args[0])? { return Ok(format!("A {} 0 x {o}{next} ", to.as_usize())) }
        }
        let types = self.types.signature(sig)?;
        // a constant that the language does not have is left out: it is inside of the function
        let (mut code, mut inputs, mut given) = (vec![], vec![], vec![]);
        for (o, t) in args.iter().zip(&types) {
            if let Some(s) = self.operand(o)? { code.push(s); inputs.push(*t); given.push(o.ty(self.body, self.tcx)) }
        }
        let f = self.function(node, inputs, *types.last().unwrap(), given, self.body.local_decls[to].ty, callee, if name.is_empty() { "?".into() } else { name })?;
        Ok(format!("K {} {f}{} {}{next} {} ", to.as_usize(), code.len(), code.concat(), to_unwind(unwind)))
    }

    fn node(&mut self, code: String) -> usize { self.extra.push(code); self.count + self.extra.len() - 1 }
    fn variable(&mut self, t: T) -> usize { self.temps.push(t); self.facts.body.local_decls.len() + self.temps.len() - 1 }
    fn unit(&mut self) -> usize {
        if self.unit.is_none() { self.unit = Some(self.variable(T::Int)) }
        self.unit.unwrap()
    }

    /* Drops, written out as in `elaborate_drop.rs` of rustc. */

    /// Where the program goes on after a node with these operands. A later drop of a variable that was moved away finds nothing. For
    /// the facts, the code of the drop is a use of the variable nevertheless. So this says that the variable is empty from here on,
    /// as `StorageDead` and `StorageLive`. rustc looks for this itself (`var_maybe_partly_initialized_on_exit`).
    fn emptied(&mut self, os: &[&Operand<'tcx>], next: usize) -> usize {
        let mut next = next;
        for o in os {
            let Operand::Move(p) = o else { continue };
            if !p.projection.is_empty() || !self.dropped.contains(&p.local) { continue }
            let x = p.local.as_usize();
            next = self.node(format!("+ {x} {next} "));
            next = self.node(format!("- {x} {next} "));
        }
        next
    }

    /// Two-phase borrows, as in `v.push(v.len())`: rustc allows to read `v` until the new reference is used for the first time, also
    /// through older references. If that can happen, the borrow is made only then, at a new node before that one. The reference is the same as long as the pointers on
    /// the way to `v` are. The result has the nodes of the borrows, and those of the first uses.
    fn two_phase(&self, node: &dyn Fn(Location) -> usize) -> Vec<(usize, usize)> {
        let blocks = &self.facts.body.basic_blocks;
        let mut out = vec![];
        for l in self.facts.borrow_set.iter() {
            let TwoPhaseActivation::ActivatedAt(to) = l.activation_location() else { continue };
            let from = l.reserve_location();
            // the locations after `from`, up to `to`
            let mut seen = vec![];
            let mut todo = vec![from.successor_within_block()];
            while let Some(mut at) = todo.pop() {
                loop {
                    if at == to || at == from || seen.contains(&at) { break }
                    seen.push(at);
                    if at.statement_index == blocks[at.block].statements.len() {
                        todo.extend(blocks[at.block].terminator().successors().map(|b| b.start_location()));
                        break
                    }
                    at = at.successor_within_block();
                }
            }
            // those from which the program can still get there
            let mut before = BTreeSet::from([to.block]);
            let mut todo = vec![to.block];
            while let Some(b) = todo.pop() {
                for &q in &blocks.predecessors()[b] { if b != from.block && before.insert(q) { todo.push(q) } }
            }
            let mut look = Between { body: &self.facts.body, place: l.borrowed_place(), read: false, new: Default::default(), changed: false };
            for at in seen {
                let changed = look.changed;
                look.visit_location(&self.facts.body, at);
                if !before.contains(&at.block) { look.changed = changed }
            }
            if look.read && !look.changed { out.push((node(from), node(to))) }
        }
        out
    }

    /// The variables of `dropped`: only those with a `StorageLive` of their own, and with lifetimes that can end.
    fn find_dropped(&mut self) -> No<()> {
        let blocks = &self.body.basic_blocks;
        let stored: BTreeSet<Local> = blocks.iter().flat_map(|b| &b.statements)
            .filter_map(|s| if let StatementKind::StorageLive(x) = s.kind { Some(x) } else { None }).collect();
        for b in blocks.iter() {
            let TerminatorKind::Drop { place, .. } = b.terminator().kind else { continue };
            if stored.contains(&place.local) && !self.whole(self.body.local_decls[place.local].ty)?.places().is_empty() && self.runs_code(&place)? {
                self.dropped.insert(place.local);
            }
        }
        Ok(())
    }

    /// Makes the references to elements of arrays that node `n` of the MIR needs, and goes on at `next`. The result is the first node.
    fn references(&mut self, n: usize, list: Vec<Index<'tcx>>, next: usize) -> No<usize> {
        let mut next = next;
        for Index { r, array, mutable, by, parts, life } in list.into_iter().rev() {
            let make = |r, t| if mutable { Ty::new_mut_ref(self.tcx, r, t) } else { Ty::new_imm_ref(self.tcx, r, t) };
            let own = self.types.fresh();
            let given = make(life, self.place_ty(&array));
            // the signature of the unknown function: all lifetimes are its own
            let inside = ty::fold_regions(self.tcx, self.place_ty(&array), |_, _| self.types.fresh());
            let (input, one) = (make(own, inside), make(own, inside.builtin_index().ok_or("other place")?));
            let output = if parts == 1 { one } else { Ty::new_tup(self.tcx, &vec![one; parts]) };
            let whole = self.whole(given)?;
            let x = self.variable(whole);
            let call = self.node(String::new());
            self.like.insert(call, (n, vec![]));
            let int = self.tcx.types.usize;
            let (inputs, all) = if by.is_some() { (vec![input, int], vec![given, int]) } else { (vec![input], vec![given]) };
            let f = self.function(call, inputs, output, all, self.body.local_decls[r].ty, None, "?".into())?;
            let index = by.map_or(String::new(), |i| format!("C {} 0 ", i.as_usize()));
            self.extra[call - self.count] = format!("K {} {f}{} M {x} 0 {index}{next} 0 ", r.as_usize(), 1 + by.is_some() as usize);
            let place = self.place(&array)?;
            let region = self.num(self.types.region(life)?);
            next = self.node(format!("A {x} 0 {} {region} {place}{call} ", if mutable { "m" } else { "r" }));
        }
        Ok(next)
    }

    fn needs_drop(&self, t: Ty<'tcx>) -> bool { t.needs_drop(self.tcx, self.body.typing_env(self.tcx)) }

    /// The fields of a value, in all variants of an enum.
    fn fields(&self, p: &Place<'tcx>) -> No<Vec<Place<'tcx>>> {
        let mut out = vec![];
        let mut add = |p: Place<'tcx>, ts: Vec<Ty<'tcx>>| for (i, t) in ts.into_iter().enumerate() { out.push(self.tcx.mk_place_field(p, FieldIdx::from_usize(i), t)) };
        match *self.place_ty(p).kind() {
            ty::Tuple(ts) => add(*p, ts.iter().collect()),
            ty::Closure(_, args) => add(*p, args.as_closure().upvar_tys().iter().collect()),
            ty::Array(..) if self.types.is_apart(self.place_ty(p)) => {
                let n = self.types.length(self.place_ty(p)).unwrap_or(0);
                out.extend((0..n).map(|offset| p.project_deeper(&[ProjectionElem::ConstantIndex { offset, min_length: n, from_end: false }], self.tcx)))
            }
            ty::Adt(def, args) => for (i, v) in def.variants().iter_enumerated() {
                add(if def.is_enum() { self.tcx.mk_place_downcast(*p, def, i) } else { *p }, self.types.variant(v, args)?)
            },
            _ => return no("drop of something else"),
        }
        Ok(out)
    }

    /// Whether the function moves a part of `p` away, here or elsewhere. Then the rest of `p` is dropped part by part.
    fn opened(&self, p: &Place<'tcx>) -> bool {
        let n = p.projection.len();
        self.moved.iter().any(|m| m.projection.len() > n && arrays::same(PlaceRef { local: m.local, projection: &m.projection[..n] }, p.as_ref()))
    }

    /// Whether a drop of the value runs code, and does not only free boxes.
    fn runs_code(&self, p: &Place<'tcx>) -> No<bool> { self.has_code(p, &mut vec![]) }
    /// `seen` are the types that this place was reached through, or that have been looked at.
    fn has_code(&self, p: &Place<'tcx>, seen: &mut Vec<Ty<'tcx>>) -> No<bool> {
        let t = self.place_ty(p);
        if !self.needs_drop(t) || seen.contains(&t) { return Ok(false) }
        seen.push(t);
        match (self.whole(t)?, t.kind()) {
            (T::Int | T::Named(..), _) => Ok(true),
            (T::Box(_), _) => self.has_code(&self.tcx.mk_place_deref(*p), seen),
            (_, ty::Adt(def, _)) if self.tcx.adt_destructor(def.did()).is_some() => Ok(true),
            _ => { for q in self.fields(p)? { if self.has_code(&q, seen)? { return Ok(true) } } Ok(false) }
        }
    }

    /// The code for a drop of the value in `p`, if there is one. It goes on at `next`, or at `clean` if the program is
    /// unwinding after a panic. The result is where the code begins, in both cases. The second one is only made if it is
    /// `wanted`. `at` is the node of the drop. If `p` is in a variant of an enum, then it is `maybe` not there.
    fn drop_code(&mut self, at: usize, p: &Place<'tcx>, maybe: bool, next: usize, clean: Option<usize>, wanted: bool) -> No<(usize, Option<usize>)> {
        let t = self.place_ty(p);
        if !self.needs_drop(t) { return Ok((next, clean)) }
        let place = self.place(p)?;
        let clean_too = clean.filter(|_| wanted);
        let whole = self.whole(t)?;
        let by_parts = matches!(whole, T::Recur(..)) && self.opened(p);
        if !self.runs_code(p)? || !by_parts && self.promised(t, &whole)? {
            let mut one = |next: usize| {
                let d = self.node(format!("D {place}{next} "));
                if maybe { self.node(format!("? {place}{d} {next} ")) } else { d }
            };
            return Ok((one(next), clean_too.map(one)))
        }
        // The code is in a function that gets the value: for a black box, and for a type that contains itself, where rustc
        // writes such a function, too, and it calls itself. If only a part of such a value may be there, then it is taken apart.
        if matches!(whole, T::Int | T::Named(..) | T::Recur(..)) && !by_parts {
            let mut one = |next: usize, unwind: Option<usize>| -> No<usize> {
                let call = self.node(String::new());
                self.like.insert(call, (at, vec![]));
                let none = self.tcx.types.unit;
                let f = self.function(call, vec![t], none, vec![t], none, None, format!("drop of {t}"))?;
                let to = self.unit();
                self.extra[call - self.count] = format!("K {to} {f}1 M {place}{next} {} ", to_unwind(unwind));
                Ok(self.node(format!("? {place}{call} {next} ")))
            };
            let first = one(next, clean)?;
            return Ok((first, match clean_too { Some(c) => Some(one(c, None)?), None => None }))
        }
        if let T::Box(_) = whole {
            let (d, c) = (self.node(format!("D {place}{next} ")), clean.map(|c| self.node(format!("D {place}{c} "))));
            let (d, c) = self.drop_code(at, &self.tcx.mk_place_deref(*p), true, d, c, wanted)?;
            if !maybe { return Ok((d, c)) }
            return Ok((self.node(format!("? {place}{d} {next} ")), clean_too.map(|clean| self.node(format!("? {place}{} {clean} ", c.unwrap())))))
        }
        let own = matches!(t.kind(), ty::Adt(def, _) if self.tcx.adt_destructor(def.did()).is_some());
        // after its own code the value is gone, also if it has no parts that are dropped
        let (mut n, mut c) = if own { (self.node(format!("D {place}{next} ")), clean.map(|c| self.node(format!("D {place}{c} ")))) } else { (next, clean) };
        let fields = self.fields(p)?;
        // also if the whole is certainly there, or was moved away as a whole: then there is no such part
        for (i, q) in fields.iter().enumerate().rev() { (n, c) = self.drop_code(at, q, true, n, c, wanted || own || i > 0)? }
        if !own { return Ok((n, c)) }
        let first = self.destructor(at, p, n, c)?;
        let first = self.node(format!("? {place}{first} {next} "));
        Ok((first, match clean_too {
            Some(clean) => { let d = self.destructor(at, p, c.unwrap(), None)?; Some(self.node(format!("? {place}{d} {clean} "))) }
            None => None,
        }))
    }

    /// `x = &mut p; Drop::drop(x)`
    fn destructor(&mut self, at: usize, p: &Place<'tcx>, next: usize, unwind: Option<usize>) -> No<usize> {
        let t = self.place_ty(p);
        let ty::Adt(def, _) = t.kind() else { return no("drop of something else") };
        let own = self.tcx.adt_destructor(def.did()).unwrap().did;
        // Behind `&mut`, lifetimes cannot be made shorter. New ones that are equal to the others here keep this to this place.
        let r = self.types.fresh();
        let to = Ty::new_mut_ref(self.tcx, r, ty::fold_regions(self.tcx, t, |_, _| self.types.fresh()));
        let whole = self.whole(to)?;
        let r = self.types.region(r)?;
        let old = self.whole(t)?.places();
        let relations = old.iter().zip(whole.places().iter().skip(1)).flat_map(|(a, b)| [(a.0, b.0), (b.0, a.0), (b.0, r)]).collect();
        let x = self.variable(whole);
        let drop = self.tcx.associated_item_def_ids(self.tcx.lang_items().drop_trait().unwrap())[0];
        let args = self.tcx.mk_args(&[t.into()]);
        let types = self.types.signature(self.tcx.fn_sig(drop).instantiate(self.tcx, args).skip_norm_wip())?;
        let call = self.node(String::new());
        self.like.insert(call, (at, relations));
        let f = self.function(call, vec![types[0]], types[1], vec![to], self.tcx.types.unit, Some((drop, args)), self.tcx.def_path_str(own))?;
        let unit = self.unit();
        self.extra[call - self.count] = format!("K {unit} {f}1 M {x} 0 {next} {} ", to_unwind(unwind));
        let place = self.place(p)?;
        Ok(self.node(format!("A {x} 0 m {} {place}{call} ", self.num(r))))
    }

    /// A type of a library promises that its drop does not use some of its lifetimes (`may_dangle`, as in `Vec<&'a T>`), and they
    /// may have ended. Then the value cannot be given to a function. It has no code here.
    fn promised(&mut self, t: Ty<'tcx>, whole: &T) -> No<bool> {
        if !self.dropped_whole || !matches!(whole, T::Named(..) | T::Recur(..)) || whole.places().is_empty() { return Ok(false) }
        let used = self.types.dropped(t)?;
        let alive = |r: usize| used.contains(&r) || r < self.types.ordinary || self.every.iter().any(|&(a, u)| a == r && u < self.types.ordinary);
        let promised = whole.places().iter().any(|(r, _)| !alive(*r));
        if promised { self.remarks.insert("drop of a library type that promises not to use a lifetime".into()); }
        Ok(promised)
    }

    fn whole_function(&mut self) -> No<String> {
        let facts = self.facts.input_facts.as_ref().unwrap();
        let table = self.facts.location_table.as_ref().unwrap();
        let node = |l: Location| table.start_index(l).index() / 2;
        let body = self.body;
        // for two-phase borrows that are made later: the new node, and the one after it. All jumps to that one go to the new one.
        let mut late: HashMap<usize, (usize, usize)> = HashMap::new();
        let mut instead: HashMap<usize, usize> = HashMap::new();
        for (from, to) in self.two_phase(&node) {
            let new = self.node(String::new());
            self.like.insert(new, (from, vec![]));
            late.insert(from, (new, instead.insert(to, new).unwrap_or(to)));
        }
        self.late = late.keys().copied().collect();
        let go = |n: usize| instead.get(&n).copied().unwrap_or(n);
        let start = |b: BasicBlock| go(node(Location { block: b, statement_index: 0 }));
        if body.spread_arg.is_some() { return no("other calling convention") }
        let mut why = BTreeSet::new();
        let mut vars = vec![];
        for (x, d) in body.local_decls.iter_enumerated() {
            if x.index() >= self.facts.body.local_decls.len() {
                let t = self.whole(d.ty)?;
                self.variable(t);
                continue
            }
            match self.whole(d.ty) {
                Ok(t) => { if t.places().iter().any(|(r, _)| self.types.is_new(*r)) { why.insert("new lifetime in a type".into()); } vars.push(t) }
                Err(e) => { why.insert(e); vars.push(T::Int) }
            }
        }
        self.local.extend(vars.iter().flat_map(|t| t.places()).map(|r| r.0));
        // lifetimes of the parameters and of the result
        let universal = self.types.ordinary;
        let points = 2 * body.basic_blocks.iter().map(|b| b.statements.len() + 1).sum::<usize>();
        for (a, _) in vars[..=body.arg_count].iter().flat_map(|t| t.places()) {
            if a < universal || self.own.contains_key(&a) { continue }
            match (0..universal).find(|&u| self.every.contains(&(a, u)) && self.every.contains(&(u, a))) {
                Some(u) => { self.own.insert(a, u); }
                None => { why.insert("lifetime of a parameter not found".into()); }
            }
        }
        if why.is_empty() { self.find_dropped()? }
        let mut code = vec![String::new(); points / 2];
        for (block, data) in body.basic_blocks.iter_enumerated() {
            for (i, s) in data.statements.iter().enumerate() {
                let n = node(Location { block, statement_index: i });
                let next = go(n + 1);
                if let (Some(list), StatementKind::Assign(a)) = (self.changes.indices.remove(&Location { block, statement_index: i }), &s.kind) {
                    let (at, after) = late.get(&n).copied().unwrap_or((n, next));
                    let new = self.node(String::new());
                    self.like.insert(new, (n, vec![]));
                    let c = self.assign(&a.0, &a.1, new, after).and_then(|c| { self.extra[new - self.count] = c; self.references(n, list, new) });
                    match c {
                        Ok(first) if at == n => code[n] = format!("G {first} "),
                        Ok(first) => { self.extra[at - self.count] = format!("G {first} "); code[n] = format!("G {next} ") }
                        Err(e) => { why.insert(e); }
                    }
                    self.late.insert(n);
                    continue
                }
                let c = match &s.kind {
                    StatementKind::Assign(a) => match &a.1 {
                        // only there to check the guards of a `match`
                        Rvalue::Ref(_, BorrowKind::Fake(_), _) => { self.idle.insert(n); self.fake.insert(a.0.local.index()); Ok(format!("G {next} ")) }
                        e => match late.get(&n) {
                            Some(&(new, after)) => self.assign(&a.0, e, new, after).map(|c| { self.extra[new - self.count] = c; format!("G {next} ") }),
                            None => self.assign(&a.0, e, n, next),
                        },
                    },
                    StatementKind::StorageLive(x) => Ok(format!("+ {} {next} ", x.as_usize())),
                    StatementKind::StorageDead(x) => Ok(format!("- {} {next} ", x.as_usize())),
                    StatementKind::FakeRead(..) | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType(..) | StatementKind::Coverage(_)
                    | StatementKind::ConstEvalCounter | StatementKind::Nop | StatementKind::BackwardIncompatibleDropHint { .. } => Ok(format!("G {next} ")),
                    _ => no("other statement"),
                };
                match c { Ok(c) => code[n] = c, Err(e) => { why.insert(e); } }
            }
            let n = node(Location { block, statement_index: data.statements.len() });
            let c = self.terminator(data.terminator(), n, &start).and_then(|c| match self.changes.indices.remove(&Location { block, statement_index: data.statements.len() }) {
                Some(list) => { self.late.insert(n); let new = self.node(c); Ok(format!("G {} ", self.references(n, list, new)?)) }
                None => Ok(c),
            });
            match c { Ok(c) => code[n] = c, Err(e) => { why.insert(e); } }
        }
        if !why.is_empty() { return Err(why.into_iter().collect::<Vec<_>>().join("; ")) }

        let borrows: Vec<usize> = self.facts.borrow_set.iter().map(|l| node(l.reserve_location())).collect();
        let lifetimes = self.types.lifetimes();
        let mut bounds: BTreeSet<(usize, usize)> = facts.known_placeholder_subset.iter().map(|r| (r.0.index(), r.1.index()))
            .filter(|r| r.0 < universal && r.1 < universal).collect();
        bounds.extend(self.types.declared().into_iter().map(|(t, r)| (self.num(t), r)));
        let mut s = format!("{lifetimes} {}", ids(bounds.into_iter().map(|r| vec![r.0, r.1])));
        write!(s, "{} ", body.arg_count).unwrap();
        for t in &vars[1..=body.arg_count] { self.write(t, &mut s) }
        self.write(&vars[0], &mut s);
        write!(s, "{} ", vars.len() - 1 - body.arg_count + self.temps.len()).unwrap();
        for t in vars[1 + body.arg_count..].iter().chain(&self.temps) { self.write(t, &mut s) }
        write!(s, "{} {}{}", code.len() + self.extra.len(), code.concat(), self.extra.concat()).unwrap();
        write!(s, "{} ", lifetimes - universal).unwrap();
        s += &ids(self.own.iter().map(|(a, u)| vec![self.num(*a), *u]));
        write!(s, "{} {}", self.sigs.len(), self.sigs.concat()).unwrap();
        s += &ids(borrows.iter().map(|n| vec![*n]));
        write!(s, "{points} {} {} {} ", self.types.total(), facts.placeholder.len() + self.facts.borrow_set.len(), vars.len()).unwrap();
        // at these points nothing happens here
        let nothing = |point: usize| self.idle.contains(&(point / 2)) || self.late.contains(&(point / 2));
        for (l, life) in &self.changes.taken {
            let StatementKind::Assign(a) = &body.basic_blocks[l.block].statements[l.statement_index].kind else { continue };
            if let Rvalue::Ref(r, ..) = a.1 { self.more.push((self.types.region(*life)?, self.types.region(r)?, 2 * node(*l) + 1)) }
        }
        // the loans of something behind a new reference: an assignment to the old variable does not end them here
        let behind: BTreeSet<usize> = self.facts.borrow_set.iter().enumerate().filter(|(_, b)| {
            let l = b.reserve_location();
            let StatementKind::Assign(a) = &body.basic_blocks[l.block].statements[l.statement_index].kind else { return false };
            matches!(a.1, Rvalue::Ref(_, _, p) if p.local != b.borrowed_place().local)
        }).map(|(i, _)| i).collect();
        // these write through a new reference
        let filled: BTreeSet<usize> = self.changes.filled.iter().map(|l| node(*l)).collect();
        // no fake borrows, and no uses of their variables
        s += &ids(facts.loan_issued_at.iter().filter(|r| !self.idle.contains(&borrows[r.1.index()])).map(|r| vec![self.num(r.0.index()), r.1.index(), r.2.index()]));
        s += &ids((0..lifetimes).map(|r| vec![r]));
        s += &ids(facts.cfg_edge.iter().map(|r| vec![r.0.index(), r.1.index()]));
        s += &ids(facts.loan_killed_at.iter().filter(|r| !nothing(r.1.index()) && !behind.contains(&r.0.index()) && !filled.contains(&(r.1.index() / 2)) && !self.idle.contains(&borrows[r.0.index()])).map(|r| vec![r.0.index(), r.1.index()]));
        let base: BTreeSet<(usize, usize, usize)> = self.rows.iter().flat_map(|(p, rows)| rows.iter().map(move |r| (r.0, r.1, *p)))
            .chain(self.more.iter().copied()).filter(|r| r.0 != r.1 && !self.every.contains(&(r.0, r.1))).collect();
        s += &ids(base.into_iter().map(|r| vec![self.num(r.0), self.num(r.1), r.2]));
        s += &ids(self.every.iter().map(|r| vec![self.num(r.0), self.num(r.1)]));
        let invalidated: BTreeSet<(usize, usize)> = facts.loan_invalidated_at.iter().filter(|r| !nothing(r.0.index())).map(|r| (r.0.index(), r.1.index())).collect();
        s += &ids(invalidated.into_iter().map(|r| vec![r.0, r.1]));
        s += &ids(facts.var_used_at.iter().filter(|r| !self.fake.contains(&r.0.index())).map(|r| vec![r.0.index(), r.1.index()]));
        s += &ids(facts.var_defined_at.iter().filter(|r| !nothing(r.1.index())).map(|r| vec![r.0.index(), r.1.index()]));
        s += &ids(facts.var_dropped_at.iter().map(|r| vec![r.0.index(), r.1.index()]));
        s += &ids(facts.use_of_var_derefs_origin.iter().map(|r| vec![r.0.index(), self.num(r.1.index())]));
        s += &ids(facts.drop_of_var_derefs_origin.iter().map(|r| vec![r.0.index(), self.num(r.1.index())]));
        s += &ids(facts.placeholder.iter().filter(|r| r.0.index() < universal).map(|r| vec![r.0.index(), r.1.index()]));
        // `forward_only` as in `directions` of vp-rustc, for the lifetimes that the translated types have
        let mut ways: BTreeMap<usize, bool> = BTreeMap::new();
        for d in &body.local_decls { for (r, v) in self.types.variances(d.ty) { *ways.entry(r).or_insert(true) &= v == ty::Covariant } }
        s += &ids(ways.iter().filter(|(r, only)| **only && self.local.contains(r)).map(|(r, _)| vec![self.num(*r)]));
        Ok(s)
    }

    fn terminator(&mut self, t: &Terminator<'tcx>, n: usize, start: &dyn Fn(BasicBlock) -> usize) -> No<String> {
        let cleanup = |u: &UnwindAction| match u { UnwindAction::Cleanup(b) => Some(start(*b)), _ => None };
        Ok(match &t.kind {
            TerminatorKind::Goto { target, .. } => format!("G {} ", start(*target)),
            TerminatorKind::FalseEdge { real_target, .. } | TerminatorKind::FalseUnwind { real_target, .. } => format!("G {} ", start(*real_target)),
            TerminatorKind::Return => "X ".into(),
            TerminatorKind::UnwindResume => "Z ".into(),
            TerminatorKind::Unreachable => "U ".into(),
            TerminatorKind::SwitchInt { discr, targets } => {
                let Some(o) = self.operand(discr)? else { return no("switch on an unknown constant") };
                let cases: Vec<_> = targets.iter().map(|(v, b)| format!("{v} {} ", start(b))).collect();
                format!("S {o}{} {}{} ", cases.len(), cases.concat(), start(targets.otherwise()))
            }
            TerminatorKind::Assert { cond, expected, target, unwind, .. } => {
                let Some(c) = cleanup(unwind) else { return no("assert without a node for a panic") };
                let Some(o) = self.operand(cond)? else { return no("switch on an unknown constant") };
                let (zero, other) = if *expected { (c, start(*target)) } else { (start(*target), c) };
                format!("S {o}1 0 {zero} {other} ")
            }
            TerminatorKind::Drop { place, target, unwind, .. } => {
                let next = start(*target);
                let owned = !place.iter_projections().any(|(p, e)| e == ProjectionElem::Deref && p.ty(self.body, self.tcx).ty.is_ref());
                if !self.runs_code(place)? || !owned {
                    // To take the value out of a reference is not possible in the language.
                    if !owned && self.runs_code(place)? { self.remarks.insert("drop behind a reference, without its code".into()); }
                    return Ok(format!("D {}{next} ", self.place(place)?))
                }
                if let UnwindAction::Continue = unwind { return no("drop without a node for a panic") }
                self.dropped_whole = place.projection.is_empty();
                format!("G {} ", self.drop_code(n, place, false, next, cleanup(unwind), false)?.0)
            }
            TerminatorKind::Call { func, args, destination, target, unwind, .. } => {
                let args: Vec<_> = args.iter().map(|a| &a.node).collect();
                // a function that does not return: it does not matter where the program goes on after it
                let Some(next) = target.map(start).or(cleanup(unwind)) else { return no("call without a next node") };
                if !destination.projection.is_empty() { return no("call into a part of a variable") }
                // At a call where nothing has to be cleaned up there is a node, too, with `resume`. Without one, the loans of the
                // variables would not end if the function that is called panics.
                if let UnwindAction::Continue = unwind { return no("call without a node for a panic") }
                let next = self.emptied(&args, next);
                let unwind = cleanup(unwind).map(|u| self.emptied(&args, u));
                self.call(func, &args, destination.local, n, next, unwind)?
            }
            _ => return no("other jump"),
        })
    }
}

fn moved<'tcx>(body: &Body<'tcx>) -> Vec<Place<'tcx>> {
    struct Look<'tcx>(Vec<Place<'tcx>>);
    impl<'tcx> Visitor<'tcx> for Look<'tcx> {
        fn visit_operand(&mut self, o: &Operand<'tcx>, _: Location) {
            if let Operand::Move(p) = o { if !p.projection.is_empty() { self.0.push(*p) } }
        }
    }
    let mut look = Look(vec![]);
    look.visit_body(body);
    look.0
}

/// The function as numbers, remarks about it, and what the test in Testing/Link.lean needs: see `Types::parameters`, the number
/// of variables that rustc knows, and the names of the functions that it calls. The last result is `Types::outer`.
pub fn translate<'tcx>(tcx: TyCtxt<'tcx>, id: LocalDefId, facts: &BodyWithBorrowckFacts<'tcx>, hidden: Option<&'tcx Hidden<'tcx>>) -> No<(String, String, String, usize)> {
    let input = facts.input_facts.as_ref().unwrap();
    let mut rows: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
    for r in &input.subset_base { rows.entry(r.2.index()).or_default().push((r.0.index(), r.1.index())) }
    let mut often: HashMap<(usize, usize), usize> = HashMap::new();
    for l in rows.values_mut() { l.sort(); l.dedup(); for r in l { *often.entry(*r).or_default() += 1 } }
    let points = 2 * facts.body.basic_blocks.iter().map(|b| b.statements.len() + 1).sum::<usize>();
    let every: BTreeSet<(usize, usize)> = often.into_iter().filter(|(_, n)| *n == points).map(|(r, _)| r).collect();
    let mut found = Found::default();
    // which types are black boxes, and which have a lifetime of their own, is only known at the end
    for _ in 0..12 {
        let types = Types::new(tcx, id, facts, hidden, found.clone());
        let (body, changes) = arrays::change(tcx, facts, &types);
        let mut t = Translate { tcx, body: &body, changes, facts, types, rows: rows.clone(), every: every.clone(), own: Default::default(),
            local: Default::default(), sigs: vec![], more: vec![], idle: Default::default(), fake: Default::default(), remarks: Default::default(), names: vec![],
            count: points / 2, extra: vec![], temps: vec![], unit: None, dropped: Default::default(), dropped_whole: false, moved: moved(&body), late: Default::default(), like: Default::default() };
        let result = t.whole_function();
        let link = format!("{};;{};;{}", t.types.parameters().join(" "), facts.body.local_decls.len(), t.names.join(";;"));
        let outer = t.types.outer;
        let now = t.types.found.into_inner();
        if now == found {
            return result.map(|s| (s, t.remarks.into_iter().collect::<Vec<_>>().join("; "), link, outer))
        }
        found = now;
    }
    no("types that do not settle")
}
