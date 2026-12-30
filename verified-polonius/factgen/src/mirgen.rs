//! `mir`: random structured programs over the miniature MIR of `mir.rs`.
//!
//! The generator writes code the way a front end does: nested scopes with `StorageLive`,
//! `StorageDead` and drops, `if`, `loop`/`while`, `break`, early `return`, and calls whose
//! signatures relate the regions of arguments and results. It mostly picks initialized variables of
//! the right type, so that many programs are fine and the wrong ones are wrong for one or two
//! reasons, as in real code.

use crate::facts::Facts;
use crate::mir::{facts_of, relate, Block, BlockId, Body, LocalId, Operand, Place, Region, Rvalue};
use crate::mir::{Stmt, Term, Ty, STATIC};
use crate::rng::Rng;

pub fn mir(rng: &mut Rng, size: u32) -> Facts {
    facts_of(&random_body(rng, size))
}

struct Loop {
    exit: BlockId,
    /// Scopes that stay open when the loop is left.
    outer_scopes: usize,
    breaks: u32,
}

struct Gen<'r> {
    rng: &'r mut Rng,
    locals: Vec<Ty>,
    /// Certainly initialized here, as far as this simple forward analysis can tell.
    init: Vec<bool>,
    n_args: usize,
    named: u32,
    blocks: Vec<(Vec<Stmt>, Option<Term>)>,
    cur: BlockId,
    /// Locals declared in each open scope.
    scopes: Vec<Vec<LocalId>>,
    loops: Vec<Loop>,
    next_region: Region,
    holder_has_dtor: bool,
    return_block: BlockId,
    unwind: Option<BlockId>,
    /// The current position cannot be reached (after `return` or `break`).
    dead: bool,
}

/// Something that can be assigned to a variable.
enum Source {
    Value(Rvalue),
    /// `first(copy y)` with `fn first<'x>(&'x i32) -> &'x i32`
    First(LocalId),
    /// `first_mut(&mut *y)` with `fn first_mut<'x>(&'x mut i32) -> &'x mut i32`
    FirstMut(LocalId),
    /// `make()` with `fn make() -> String`
    Make,
}

pub fn random_body(rng: &mut Rng, size: u32) -> Body {
    let named = rng.weighted(&[10, 40, 35, 15]) as u32;
    let n_universals = named + 2;
    let mut g = Gen {
        holder_has_dtor: rng.chance(45),
        rng,
        locals: vec![],
        init: vec![],
        n_args: 0,
        named,
        blocks: vec![(vec![], None)],
        cur: 0,
        scopes: vec![],
        loops: vec![],
        next_region: n_universals,
        return_block: 0,
        unwind: None,
        dead: false,
    };
    let (mut signature, mut declared) = (vec![], vec![]);

    // The return type, then the parameters.
    let ret = g.rng.weighted(&[25, 8, 27, 25, 15]);
    g.signature_local([0, 1, 2, 3, 4][ret], &mut signature, &mut declared);
    g.n_args = g.rng.weighted(&[1, 4, 5, 3]);
    for _ in 0..g.n_args {
        let ty = g.rng.weighted(&[10, 8, 24, 30, 12, 16]);
        g.signature_local(ty, &mut signature, &mut declared);
        *g.init.last_mut().unwrap() = true;
    }
    for a in 1..=named {
        for b in 1..=named {
            if a != b && g.rng.chance(12) {
                declared.push((a, b));
            }
        }
    }

    g.return_block = g.new_block();
    if g.rng.chance(45) {
        g.unwind = Some(g.new_block());
    }

    g.scopes.push(vec![]);
    for _ in 0..g.rng.range(1, 3) {
        g.declare_something();
    }
    g.ops(size as i32);
    if !g.dead {
        if g.rng.chance(95) {
            g.assign_to(0);
        }
        g.leave_function();
    }
    g.finish(signature, declared, n_universals)
}

impl Gen<'_> {
    // ----- the skeleton -----

    /// A parameter or the return place. Its regions equal regions of the signature.
    fn signature_local(
        &mut self,
        kind: usize,
        signature: &mut Vec<(Region, Region)>,
        declared: &mut Vec<(Region, Region)>,
    ) {
        let ty = self.ty(kind);
        let universal: Vec<Region> = ty
            .regions()
            .iter()
            .map(|_| {
                if self.named == 0 || self.rng.chance(5) {
                    STATIC
                } else {
                    self.rng.range(1, self.named)
                }
            })
            .collect();
        for (&r, &u) in ty.regions().iter().zip(&universal) {
            signature.push((r, u));
        }
        if let [outer, inner] = universal[..] {
            // `&'outer mut Holder<'inner>` implies `'inner: 'outer`.
            if outer != inner {
                declared.push((inner, outer));
            }
        }
        self.locals.push(ty);
        self.init.push(false);
    }

    fn finish(
        mut self,
        signature: Vec<(Region, Region)>,
        declared: Vec<(Region, Region)>,
        n_universals: u32,
    ) -> Body {
        self.blocks[self.return_block].1 = Some(Term::Return);
        if let Some(cleanup) = self.unwind {
            // Drops the variables of the outermost scope and the parameters, then goes on unwinding.
            self.cur = cleanup;
            let locals: Vec<LocalId> =
                self.scopes[0].iter().rev().copied().chain(1..=self.n_args).collect();
            for l in locals {
                if self.locals[l].needs_drop() {
                    let next = self.new_block();
                    self.terminate(Term::Drop { local: l, next, unwind: None }, next);
                }
            }
            self.blocks[self.cur].1 = Some(Term::Resume);
        }
        let blocks = self
            .blocks
            .into_iter()
            .map(|(stmts, term)| Block { stmts, term: term.unwrap_or(Term::Unreachable) })
            .collect();
        let mut body = Body {
            locals: self.locals,
            n_args: self.n_args,
            blocks,
            n_universals,
            declared,
            signature,
            holder_has_dtor: self.holder_has_dtor,
        };
        if self.rng.chance(92) {
            body.remove_unreachable_blocks();
        }
        body
    }

    fn fresh(&mut self) -> Region {
        self.next_region += 1;
        self.next_region - 1
    }

    fn new_block(&mut self) -> BlockId {
        self.blocks.push((vec![], None));
        self.blocks.len() - 1
    }

    /// Ends the current block and goes on in `next`.
    fn terminate(&mut self, term: Term, next: BlockId) {
        self.blocks[self.cur].1 = Some(term);
        self.cur = next;
    }

    fn push(&mut self, stmt: Stmt) {
        self.blocks[self.cur].0.push(stmt);
    }

    /// A type with fresh regions.
    fn ty(&mut self, kind: usize) -> Ty {
        match kind {
            0 => Ty::Int,
            1 => Ty::Own,
            2 => Ty::Shared(self.fresh()),
            3 => Ty::Mut(self.fresh()),
            4 => Ty::Holder(self.fresh()),
            _ => Ty::MutHolder(self.fresh(), self.fresh()),
        }
    }

    // ----- scopes -----

    fn declare(&mut self, ty: Ty) -> LocalId {
        let l = self.locals.len();
        self.locals.push(ty);
        self.init.push(false);
        self.scopes.last_mut().unwrap().push(l);
        self.push(Stmt::StorageLive(l));
        l
    }

    fn maybe_unwind(&mut self) -> Option<BlockId> {
        self.unwind.filter(|_| self.rng.chance(60))
    }

    /// Drops and kills the locals of all scopes from the innermost down to number `down_to`, without
    /// closing those scopes: this also serves `break` and `return`.
    fn exit_scopes(&mut self, down_to: usize) {
        for i in (down_to..self.scopes.len()).rev() {
            for l in self.scopes[i].clone().into_iter().rev() {
                self.drop_local(l);
                self.push(Stmt::StorageDead(l));
            }
        }
    }

    fn drop_local(&mut self, l: LocalId) {
        // The front end omits some drops of variables that were certainly moved.
        if self.locals[l].needs_drop() && (self.init[l] || self.rng.chance(60)) {
            let next = self.new_block();
            let unwind = self.maybe_unwind();
            self.terminate(Term::Drop { local: l, next, unwind }, next);
        }
    }

    fn scoped(&mut self, inside: impl FnOnce(&mut Self)) {
        self.scopes.push(vec![]);
        inside(self);
        if !self.dead {
            self.exit_scopes(self.scopes.len() - 1);
        }
        self.scopes.pop();
    }

    fn leave_function(&mut self) {
        self.exit_scopes(0);
        for l in 1..=self.n_args {
            self.drop_local(l);
        }
        self.terminate(Term::Goto(self.return_block), self.return_block);
        self.dead = true;
    }

    // ----- picking variables -----

    /// The visible variables of a type, almost always only initialized ones.
    fn vars(&mut self, want: impl Fn(Ty) -> bool) -> Vec<LocalId> {
        let sloppy = self.rng.chance(6);
        (1..=self.n_args)
            .chain(self.scopes.iter().flatten().copied())
            .filter(|&l| want(self.locals[l]) && (self.init[l] || sloppy))
            .collect()
    }

    fn var(&mut self, want: impl Fn(Ty) -> bool) -> Option<LocalId> {
        let vars = self.vars(want);
        if vars.is_empty() {
            None
        } else {
            Some(self.rng.pick(&vars))
        }
    }

    // ----- assignments and calls -----

    fn moved(&mut self, operand: Operand) {
        if let Operand::Move(place) = operand {
            self.init[place.local()] = false;
        }
    }

    fn assign(&mut self, dest: Place, value: Rvalue) {
        match &value {
            Rvalue::Use(op) => self.moved(*op),
            Rvalue::Holder { fields, .. } => {
                for op in *fields {
                    self.moved(op);
                }
            }
            _ => {}
        }
        self.push(Stmt::Assign(dest, value));
        if let Place::Local(l) = dest {
            self.init[l] = true;
        }
    }

    fn call(&mut self, args: Vec<Operand>, dest: LocalId, subsets: Vec<(Region, Region)>) {
        for &arg in &args {
            self.moved(arg);
        }
        let next = self.new_block();
        let unwind = self.maybe_unwind();
        self.terminate(Term::Call { args, dest: Place::Local(dest), subsets, next, unwind }, next);
        self.init[dest] = true;
    }

    /// A temporary holding `&mut *y`, `&mut y` or `&mut y.2`, ready to be passed to a call.
    fn reborrowed(&mut self, place: Place) -> (LocalId, Ty) {
        let region = self.fresh();
        let ty = match place {
            Place::Local(l) if matches!(self.locals[l], Ty::Holder(_)) => self.ty(5),
            Place::Deref(l) if matches!(self.locals[l], Ty::MutHolder(..)) => self.ty(5),
            _ => self.ty(3),
        };
        let temp = self.declare(ty);
        self.assign(Place::Local(temp), Rvalue::Ref { region, mutable: true, place });
        (temp, ty)
    }

    /// All the ways to make a value of the type of `dest` from what is visible.
    fn sources(&mut self, dest: LocalId) -> Vec<Source> {
        use Place::*;
        use Source::*;
        let ints = self.vars(|t| t == Ty::Int);
        let owned = self.vars(|t| t == Ty::Own);
        let shared = self.vars(|t| matches!(t, Ty::Shared(_)));
        let muts = self.vars(|t| matches!(t, Ty::Mut(_)));
        let holders = self.vars(|t| matches!(t, Ty::Holder(_)));
        let mut_holders = self.vars(|t| matches!(t, Ty::MutHolder(..)));
        let copy = |place| Value(Rvalue::Use(Operand::Copy(place)));
        let moved = |place| Value(Rvalue::Use(Operand::Move(place)));
        let region = self.fresh();
        let borrow = |place, mutable| Value(Rvalue::Ref { region, mutable, place });
        let others = |v: &[LocalId]| v.iter().copied().filter(|&l| l != dest).collect::<Vec<_>>();
        // Places of type `i32` that can be borrowed mutably.
        let places = || {
            let mut out: Vec<Place> = ints.iter().map(|&l| Local(l)).collect();
            out.extend(muts.iter().map(|&l| Deref(l)));
            out.extend(holders.iter().map(|&l| Field(l, 2)));
            out.extend(mut_holders.iter().map(|&l| DerefField(l, 2)));
            out
        };

        let mut out = Vec::new();
        match self.locals[dest] {
            Ty::Int => {
                out.push(Value(Rvalue::Use(Operand::Const)));
                out.extend(places().into_iter().filter(|p| *p != Local(dest)).map(copy));
                out.extend(shared.iter().map(|&l| copy(Deref(l))));
            }
            Ty::Own => {
                out.push(Value(Rvalue::Use(Operand::Const)));
                out.push(Make);
                out.extend(others(&owned).into_iter().map(|l| moved(Local(l))));
                if !self.holder_has_dtor {
                    out.extend(holders.iter().map(|&l| moved(Field(l, 1))));
                }
            }
            Ty::Shared(_) => {
                out.extend(places().into_iter().map(|p| borrow(p, false)));
                out.extend(shared.iter().map(|&l| borrow(Deref(l), false)));
                out.extend(others(&shared).into_iter().map(|l| copy(Local(l))));
                out.extend(holders.iter().map(|&l| copy(Field(l, 0))));
                out.extend(mut_holders.iter().map(|&l| copy(DerefField(l, 0))));
                out.extend(shared.iter().map(|&l| First(l)));
                if out.is_empty() || self.rng.chance(15) {
                    out.push(Value(Rvalue::Use(Operand::Const)));
                }
            }
            Ty::Mut(_) => {
                out.extend(places().into_iter().map(|p| borrow(p, true)));
                out.extend(others(&muts).into_iter().map(|l| moved(Local(l))));
                out.extend(muts.iter().map(|&l| FirstMut(l)));
            }
            Ty::Holder(_) => {
                let reference = match shared.as_slice() {
                    [] => Operand::Const,
                    _ => Operand::Copy(Local(self.rng.pick(&shared))),
                };
                let string = match owned.as_slice() {
                    [] => Operand::Const,
                    _ if self.rng.chance(50) => Operand::Const,
                    _ => Operand::Move(Local(self.rng.pick(&owned))),
                };
                for _ in 0..2 {
                    out.push(Value(Rvalue::Holder { region, fields: [reference, string] }));
                }
                out.extend(others(&holders).into_iter().map(|l| moved(Local(l))));
            }
            Ty::MutHolder(..) => {
                out.extend(holders.iter().map(|&l| borrow(Local(l), true)));
                out.extend(mut_holders.iter().map(|&l| borrow(Deref(l), true)));
                out.extend(others(&mut_holders).into_iter().map(|l| moved(Local(l))));
            }
        }
        out
    }

    /// Assigns something suitable to a variable. Returns false if nothing suitable is visible.
    fn assign_to(&mut self, dest: LocalId) -> bool {
        let mut sources = self.sources(dest);
        if dest == 0 && self.rng.chance(85) {
            // Mostly do not return a reference to a local variable.
            sources.retain(|source| match source {
                Source::Value(Rvalue::Ref { place, .. }) => {
                    matches!(place, Place::Deref(_) | Place::DerefField(..))
                }
                _ => true,
            });
        }
        if sources.is_empty() {
            return false;
        }
        let source = sources.swap_remove(self.rng.below(sources.len() as u32) as usize);
        let dest_ty = self.locals[dest];
        match source {
            Source::Value(value) => self.assign(Place::Local(dest), value),
            Source::Make => self.call(vec![], dest, vec![]),
            Source::First(y) => {
                let x = self.fresh();
                let mut subsets = relate(self.locals[y], Ty::Shared(x));
                subsets.extend(relate(Ty::Shared(x), dest_ty));
                self.call(vec![Operand::Copy(Place::Local(y))], dest, subsets);
            }
            Source::FirstMut(y) => self.first_mut(Place::Deref(y), dest),
        }
        true
    }

    /// `dest = first_mut(&mut place)`
    fn first_mut(&mut self, place: Place, dest: LocalId) {
        let (temp, ty) = self.reborrowed(place);
        let x = self.fresh();
        let mut subsets = relate(ty, Ty::Mut(x));
        subsets.extend(relate(Ty::Mut(x), self.locals[dest]));
        self.call(vec![Operand::Move(Place::Local(temp))], dest, subsets);
    }

    fn declare_something(&mut self) {
        let kind = self.rng.weighted(&[30, 10, 20, 22, 14, 8]);
        let ty = self.ty(kind);
        let l = self.declare(ty);
        if self.rng.chance(85) {
            self.assign_to(l);
        }
    }

    // ----- one step of the program -----

    fn ops(&mut self, budget: i32) {
        let mut left = budget;
        while left > 0 && !self.dead {
            left -= self.op(left);
        }
    }

    /// Generates one construct and returns what it cost.
    fn op(&mut self, left: i32) -> i32 {
        let in_loop = !self.loops.is_empty() as u32;
        let nest = (left >= 3 && self.scopes.len() < 5) as u32;
        let weights =
            [14, 24, 8, 7, 11, 8, 5, 1, 12 * nest, 8 * nest, 8 * nest, 6 * in_loop, 3, 2];
        match self.rng.weighted(&weights) {
            0 => self.declare_something(),
            1 => {
                // Overwrite a variable, initialized or not.
                let all: Vec<LocalId> =
                    (1..=self.n_args).chain(self.scopes.iter().flatten().copied()).collect();
                if !all.is_empty() {
                    let l = self.rng.pick(&all);
                    self.assign_to(l);
                }
            }
            2 => self.write_through_reference(),
            3 => self.write_field(),
            4 => self.use_something(),
            5 => self.push_into_holder(),
            6 => self.give_away(),
            7 => self.require_static(),
            8 => {
                self.if_else(left / 2);
                return 2 + left / 2;
            }
            9 => {
                self.repeat(left / 2);
                return 2 + left / 2;
            }
            10 => {
                self.conditional_return_of_borrow(left / 2);
                return 3 + left / 2;
            }
            11 => self.break_if(),
            12 => {
                if self.assign_to(0) || self.rng.chance(20) {
                    self.leave_function();
                }
            }
            _ => self.push(Stmt::Nop),
        }
        1
    }

    /// `*y = 0`, `(*m).2 = 0` or `(*m).0 = z`; the last lets `'z` flow into a type behind a pointer.
    fn write_through_reference(&mut self) {
        let muts = self.vars(|t| matches!(t, Ty::Mut(_)));
        let mut_holders = self.vars(|t| matches!(t, Ty::MutHolder(..)));
        let shared = self.vars(|t| matches!(t, Ty::Shared(_)));
        let mut options: Vec<(Place, Operand)> =
            muts.iter().map(|&l| (Place::Deref(l), Operand::Const)).collect();
        for &m in &mut_holders {
            options.push((Place::DerefField(m, 2), Operand::Const));
            for &z in &shared {
                options.push((Place::DerefField(m, 0), Operand::Copy(Place::Local(z))));
            }
        }
        if !options.is_empty() {
            let (place, operand) = self.rng.pick(&options);
            self.assign(place, Rvalue::Use(operand));
        }
    }

    /// `h.0 = z`, `h.1 = String::new()` or `h.2 = 0`. The first keeps older subsets of `'h` alive
    /// while a new reference flows in.
    fn write_field(&mut self) {
        let Some(h) = self.var(|t| matches!(t, Ty::Holder(_))) else { return };
        match self.var(|t| matches!(t, Ty::Shared(_))) {
            Some(z) if self.rng.chance(70) => {
                self.assign(Place::Field(h, 0), Rvalue::Use(Operand::Copy(Place::Local(z))));
            }
            _ => {
                let field = self.rng.range(1, 2) as u8;
                self.assign(Place::Field(h, field), Rvalue::Use(Operand::Const));
            }
        }
    }

    /// `consume(x)`: any use that relates to nothing else.
    fn use_something(&mut self) {
        let Some(l) = self.var(|_| true) else { return };
        let ty = self.locals[l];
        let x = self.fresh();
        let (operand, subsets) = match ty {
            Ty::Int => (Operand::Copy(Place::Local(l)), vec![]),
            Ty::Shared(r) if self.rng.chance(60) => (Operand::Copy(Place::Local(l)), vec![(r, x)]),
            Ty::Shared(_) => (Operand::Copy(Place::Deref(l)), vec![]),
            Ty::Mut(_) => (Operand::Copy(Place::Deref(l)), vec![]),
            Ty::Holder(r) => (Operand::Copy(Place::Field(l, 0)), vec![(r, x)]),
            Ty::MutHolder(_, s) => (Operand::Copy(Place::DerefField(l, 0)), vec![(s, x)]),
            Ty::Own => return,
        };
        let unit = self.declare(Ty::Int);
        self.call(vec![operand], unit, subsets);
    }

    /// `h.push(z)` with `fn push<'s>(&mut Holder<'s>, &'s i32)`.
    fn push_into_holder(&mut self) {
        let Some(z) = self.var(|t| matches!(t, Ty::Shared(_))) else { return };
        let Some(h) = self.var(|t| matches!(t, Ty::Holder(_) | Ty::MutHolder(..))) else { return };
        let place = match self.locals[h] {
            Ty::Holder(_) => Place::Local(h),
            _ => Place::Deref(h),
        };
        let (temp, temp_ty) = self.reborrowed(place);
        let (outer, s) = (self.fresh(), self.fresh());
        let mut subsets = relate(temp_ty, Ty::MutHolder(outer, s));
        subsets.extend(relate(self.locals[z], Ty::Shared(s)));
        let unit = self.declare(Ty::Int);
        let args = vec![Operand::Move(Place::Local(temp)), Operand::Copy(Place::Local(z))];
        self.call(args, unit, subsets);
    }

    /// `drop(x)`: moves a value into a call.
    fn give_away(&mut self) {
        let Some(l) = self.var(|t| t.needs_drop() || matches!(t, Ty::Mut(_))) else { return };
        let x = self.fresh();
        let subsets = self.locals[l].regions().into_iter().map(|r| (r, x)).collect();
        let unit = self.declare(Ty::Int);
        self.call(vec![Operand::Move(Place::Local(l))], unit, subsets);
    }

    /// `spawn(z)` with `fn spawn(&'static i32)`.
    fn require_static(&mut self) {
        let Some(z) = self.var(|t| matches!(t, Ty::Shared(_))) else { return };
        let subsets = relate(self.locals[z], Ty::Shared(STATIC));
        let unit = self.declare(Ty::Int);
        self.call(vec![Operand::Copy(Place::Local(z))], unit, subsets);
    }

    fn condition(&mut self) -> Operand {
        let refs = self.vars(|t| matches!(t, Ty::Shared(_) | Ty::Mut(_)));
        let ints = self.vars(|t| t == Ty::Int);
        let mut options: Vec<Operand> = ints.iter().map(|&l| Operand::Copy(Place::Local(l))).collect();
        options.extend(refs.iter().map(|&l| Operand::Copy(Place::Deref(l))));
        options.push(Operand::Const);
        self.rng.pick(&options)
    }

    /// Generates alternatives that start from the same state and meet again in `join`.
    fn branches(&mut self, blocks: Vec<BlockId>, mut arm: impl FnMut(&mut Self, usize)) {
        let join = self.new_block();
        let before = self.init.clone();
        let mut after: Option<Vec<bool>> = None;
        for (i, block) in blocks.into_iter().enumerate() {
            self.cur = block;
            self.dead = false;
            self.init[..before.len()].copy_from_slice(&before);
            arm(self, i);
            if !self.dead {
                self.terminate(Term::Goto(join), join);
                let here = &self.init[..before.len()];
                after = Some(match after {
                    None => here.to_vec(),
                    Some(a) => a.iter().zip(here).map(|(x, y)| *x && *y).collect(),
                });
            }
        }
        self.cur = join;
        self.dead = after.is_none();
        self.init[..before.len()].copy_from_slice(&after.unwrap_or(before));
    }

    fn if_else(&mut self, budget: i32) {
        let condition = self.condition();
        let targets = vec![self.new_block(), self.new_block()];
        self.terminate(Term::Switch(condition, targets.clone()), targets[0]);
        let both = self.rng.chance(60);
        self.branches(targets, |g, i| {
            if i == 0 || both {
                g.scoped(|g| g.ops(if both { budget / 2 } else { budget }.max(1)));
            }
        });
    }

    /// `while condition { .. }` or `loop { .. }`.
    fn repeat(&mut self, budget: i32) {
        let (header, exit) = (self.new_block(), self.new_block());
        self.terminate(Term::Goto(header), header);
        let endless = self.rng.chance(30);
        if !endless {
            let condition = self.condition();
            let body = self.new_block();
            self.terminate(Term::Switch(condition, vec![body, exit]), body);
        }
        let before = self.init.clone();
        self.loops.push(Loop { exit, outer_scopes: self.scopes.len(), breaks: 0 });
        self.scoped(|g| {
            g.ops(budget.max(1));
            if endless && !g.dead && g.loops.last().unwrap().breaks == 0 {
                g.break_if();
            }
        });
        if !self.dead {
            self.terminate(Term::Goto(header), exit);
        }
        let breaks = self.loops.pop().unwrap().breaks;
        self.dead = endless && breaks == 0;
        self.cur = exit;
        for (now, before) in self.init.iter_mut().zip(before) {
            *now = *now && before;
        }
    }

    fn break_if(&mut self) {
        let Some(innermost) = self.loops.last_mut() else { return };
        innermost.breaks += 1;
        let (exit, outer) = (innermost.exit, innermost.outer_scopes);
        let condition = self.condition();
        let (leave, stay) = (self.new_block(), self.new_block());
        self.terminate(Term::Switch(condition, vec![leave, stay]), leave);
        self.exit_scopes(outer);
        self.terminate(Term::Goto(exit), stay);
    }

    /// The shape of NLL problem case #3:
    ///
    ///   match first_mut(&mut *p) {
    ///       Some(v) => return v,          // the loan must live here ...
    ///       None => { *p = ..; .. }       // ... but not here
    ///   }
    fn conditional_return_of_borrow(&mut self, budget: i32) {
        let muts = self.vars(|t| matches!(t, Ty::Mut(_)));
        let ints = self.vars(|t| t == Ty::Int);
        let place = if !muts.is_empty() && self.rng.chance(85) {
            Place::Deref(self.rng.pick(&muts))
        } else if !ints.is_empty() {
            Place::Local(self.rng.pick(&ints))
        } else {
            return;
        };
        self.scoped(|g| {
            let ty = g.ty(3);
            let found = g.declare(ty);
            g.first_mut(place, found);
            let tag = g.declare(Ty::Int);
            g.assign(Place::Local(tag), Rvalue::Discriminant(Place::Local(found)));
            let targets = vec![g.new_block(), g.new_block()];
            let term = Term::Switch(Operand::Copy(Place::Local(tag)), targets.clone());
            g.terminate(term, targets[0]);
            g.branches(targets, |g, i| {
                if i == 0 {
                    let region = g.fresh();
                    let value = match g.locals[0] {
                        Ty::Mut(_) if g.rng.chance(50) => {
                            Some(Rvalue::Use(Operand::Move(Place::Local(found))))
                        }
                        Ty::Mut(_) => {
                            Some(Rvalue::Ref { region, mutable: true, place: Place::Deref(found) })
                        }
                        Ty::Shared(_) => {
                            Some(Rvalue::Ref { region, mutable: false, place: Place::Deref(found) })
                        }
                        _ => None,
                    };
                    match value {
                        Some(value) if g.rng.chance(80) => {
                            g.assign(Place::Local(0), value);
                            g.leave_function();
                        }
                        _ => g.scoped(|g| g.ops(1)),
                    }
                } else {
                    g.scoped(|g| {
                        if g.rng.chance(60) {
                            // Touch the borrowed place again.
                            if g.rng.chance(50) {
                                g.assign(place, Rvalue::Use(Operand::Const));
                            } else {
                                g.reborrowed(place);
                            }
                        }
                        g.ops(budget);
                    });
                }
            });
        });
    }
}
