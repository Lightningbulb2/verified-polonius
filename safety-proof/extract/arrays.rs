//! Arrays and slices whose elements have parts or pointers. The language has no arrays, so this changes the MIR first:
//!
//! * An array that is only taken apart (`let [a, b] = pair`), and never indexed with a variable, is a tuple (`apart`).
//! * Otherwise `a[i]` becomes `*r`, where `r` is a new variable. Before the instruction, `r` gets the result of an unknown function
//!   that turns `&a` into a reference to an element, or `&mut a` into a mutable one (`Index`).
use crate::types::*;
use rustc_borrowck::consumers::BodyWithBorrowckFacts;
use rustc_abi::FieldIdx;
use rustc_index::IndexVec;
use rustc_middle::mir::visit::{MutVisitor, MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Ty, TyCtxt};
use std::collections::{HashMap, HashSet};

/// `r = &array[by]`, or `&mut`. If the code takes several elements one after the other (`let [a, b] = slice`), then `r` is a tuple with
/// `parts` references. They all have the lifetime `life`.
pub struct Index<'tcx> { pub r: Local, pub array: Place<'tcx>, pub mutable: bool, pub by: Option<Local>, pub parts: usize, pub life: ty::Region<'tcx> }

/// What changes: the references that the instructions at these places need; the assignments to something that was dropped just before; and
/// the borrows that go through a part of `r` above, with its lifetime.
#[derive(Default)]
pub struct Changes<'tcx> { pub indices: HashMap<Location, Vec<Index<'tcx>>>, pub filled: Vec<Location>, pub taken: Vec<(Location, ty::Region<'tcx>)> }

/// The same place. (The types of fields can have other names for lifetimes.)
pub fn same<'tcx>(a: PlaceRef<'tcx>, b: PlaceRef<'tcx>) -> bool {
    a.local == b.local && a.projection.len() == b.projection.len() && a.projection.iter().zip(b.projection).all(|p| match p {
        (ProjectionElem::Field(i, _), ProjectionElem::Field(j, _)) => i == j,
        (a, b) => a == b,
    })
}

/// The types of arrays, without lifetimes, that are tuples in this function.
pub fn apart<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> HashSet<Ty<'tcx>> {
    struct Look<'a, 'tcx> { tcx: TyCtxt<'tcx>, body: &'a Body<'tcx>, apart: HashSet<Ty<'tcx>>, indexed: HashSet<Ty<'tcx>> }
    impl<'a, 'tcx> Visitor<'tcx> for Look<'a, 'tcx> {
        fn visit_place(&mut self, p: &Place<'tcx>, _: PlaceContext, _: Location) {
            for (before, e) in p.iter_projections() {
                let t = before.ty(self.body, self.tcx).ty;
                if !t.is_array() { continue }
                match e {
                    ProjectionElem::ConstantIndex { .. } => { self.apart.insert(self.tcx.erase_and_anonymize_regions(t)); }
                    ProjectionElem::Index(_) | ProjectionElem::Subslice { .. } => { self.indexed.insert(self.tcx.erase_and_anonymize_regions(t)); }
                    _ => {}
                }
            }
        }
    }
    let mut look = Look { tcx, body, apart: HashSet::new(), indexed: HashSet::new() };
    look.visit_body(body);
    look.apart.difference(&look.indexed).copied().collect()
}

struct Change<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    types: &'a Types<'tcx>,
    decls: IndexVec<Local, LocalDecl<'tcx>>,
    out: Changes<'tcx>,
    /// Where something is dropped to put a new value there, the assignment uses the same reference. So do the instructions that take other
    /// elements of the same slice. This has the old place, and the new one.
    known: HashMap<Location, (Place<'tcx>, Place<'tcx>)>,
    /// The other elements of the slice that are taken next.
    others: Vec<(Location, Place<'tcx>)>,
    /// The whole right-hand side is a copy: an unknown function can do it (`Translate::element`).
    copy: bool,
}

impl<'a, 'tcx> Change<'a, 'tcx> {
    /// The first index that needs a reference: its position, and the type of the elements.
    fn find(&self, p: &Place<'tcx>, context: PlaceContext) -> Option<(usize, Ty<'tcx>)> {
        let ty = |n: usize| self.types.reveal(PlaceRef { local: p.local, projection: &p.projection[..n] }.ty(&self.decls, self.tcx).ty);
        for (i, e) in p.projection.iter().enumerate() {
            if !matches!(e, ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }) { continue }
            let array = ty(i);
            if self.types.is_apart(array) { continue }
            let element = array.builtin_index()?;
            let (all, one) = (self.types.whole(array).ok()?, self.types.whole(element).ok()?);
            if all == T::Int && one == T::Int { continue }
            let behind = i > 0 && p.projection[i - 1] == ProjectionElem::Deref && matches!(ty(i - 1).kind(), ty::Ref(_, _, m) if m.is_not());
            match context {
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy) if self.copy && (all == T::Int || behind) => return None,
                PlaceContext::NonMutatingUse(NonMutatingUseContext::SharedBorrow) if behind => return None,
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Move) => return None,
                _ => return Some((i, element)),
            }
        }
        None
    }
}

impl<'a, 'tcx> MutVisitor<'tcx> for Change<'a, 'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> { self.tcx }

    fn visit_statement(&mut self, s: &mut Statement<'tcx>, l: Location) {
        match &s.kind {
            StatementKind::Assign(a) if matches!(a.1, Rvalue::Ref(_, BorrowKind::Fake(_), _)) => {}
            StatementKind::Assign(a) => {
                self.copy = matches!(a.1, Rvalue::Use(Operand::Copy(_), ..));
                self.super_statement(s, l);
                self.copy = false
            }
            _ => {}
        }
    }

    fn visit_place(&mut self, p: &mut Place<'tcx>, context: PlaceContext, l: Location) {
        if let Some((old, new)) = self.known.get(&l) {
            if same(old.as_ref(), p.as_ref()) {
                *p = *new;
                if context == PlaceContext::MutatingUse(MutatingUseContext::Store) { self.out.filled.push(l) }
            }
        }
        while let Some((i, element)) = self.find(p, context) {
            let mutable = context.is_mutating_use();
            let life = self.types.fresh();
            let t = if mutable { Ty::new_mut_ref(self.tcx, life, element) } else { Ty::new_imm_ref(self.tcx, life, element) };
            let array = Place { local: p.local, projection: self.tcx.mk_place_elems(&p.projection[..i]) };
            let by = match p.projection[i] { ProjectionElem::Index(x) => Some(x), _ => None };
            // which elements are taken, and for each borrow that comes next the number of its element
            let mut elements = vec![p.projection[i]];
            let mut others: Vec<(Location, Place<'tcx>, usize)> = vec![];
            if mutable && by.is_none() {
                for (at, q) in std::mem::take(&mut self.others) {
                    if q.projection.len() <= i || !same(PlaceRef { local: q.local, projection: &q.projection[..i] }, array.as_ref()) { break }
                    let e = q.projection[i];
                    if !matches!(e, ProjectionElem::ConstantIndex { .. }) { break }
                    let k = elements.iter().position(|x| *x == e).unwrap_or_else(|| { elements.push(e); elements.len() - 1 });
                    others.push((at, q, k));
                }
            }
            let parts = elements.len();
            let r = self.decls.push(LocalDecl::new(if parts == 1 { t } else { Ty::new_tup(self.tcx, &vec![t; parts]) }, rustc_span::DUMMY_SP));
            let new = |k: usize, q: &Place<'tcx>| {
                let mut path = if parts == 1 { vec![] } else { vec![ProjectionElem::Field(FieldIdx::from_usize(k), t)] };
                path.push(ProjectionElem::Deref);
                path.extend(q.projection[i + 1..].iter().copied());
                Place { local: r, projection: self.tcx.mk_place_elems(&path) }
            };
            for (at, q, k) in others { self.known.insert(at, (q, new(k, &q))); self.out.taken.push((at, life)) }
            self.out.indices.entry(l).or_default().push(Index { r, array, mutable, by, parts, life });
            *p = new(0, p);
        }
    }
}

/// The function with these changes. New variables come after those of rustc.
pub fn change<'tcx>(tcx: TyCtxt<'tcx>, facts: &BodyWithBorrowckFacts<'tcx>, types: &Types<'tcx>) -> (Body<'tcx>, Changes<'tcx>) {
    let mut body = facts.body.clone();
    let mut c = Change { tcx, types, decls: body.local_decls.clone(), out: Changes::default(), known: HashMap::new(), others: vec![], copy: false };
    let blocks = body.basic_blocks.as_mut_preserves_cfg();
    for b in 0..blocks.len() {
        let b = BasicBlock::from_usize(b);
        let l = Location { block: b, statement_index: blocks[b].statements.len() };
        let Some(t) = &mut blocks[b].terminator else { continue };
        let old = if let TerminatorKind::Drop { place, .. } = &t.kind { Some(*place) } else { None };
        c.visit_terminator(t, l);
        if let (Some(old), TerminatorKind::Drop { place, .. }) = (old, &t.kind) {
            if old != *place { for s in t.successors() { c.known.insert(s.start_location(), (old, *place)); } }
        }
    }
    for b in 0..blocks.len() {
        let b = BasicBlock::from_usize(b);
        for i in 0..blocks[b].statements.len() {
            let borrowed = |s: &Statement<'tcx>| match &s.kind {
                StatementKind::Assign(a) => match a.1 { Rvalue::Ref(_, BorrowKind::Mut { .. }, p) => Some(p), _ => None },
                _ => None,
            };
            // the places that are borrowed next
            c.others = if borrowed(&blocks[b].statements[i]).is_none() { vec![] } else {
                blocks[b].statements.iter().enumerate().skip(i + 1).filter(|(_, s)| !matches!(s.kind, StatementKind::StorageLive(_)))
                    .map_while(|(j, s)| Some((Location { block: b, statement_index: j }, borrowed(s)?))).collect()
            };
            c.visit_statement(&mut blocks[b].statements[i], Location { block: b, statement_index: i })
        }
    }
    body.local_decls = c.decls;
    (body, c.out)
}
