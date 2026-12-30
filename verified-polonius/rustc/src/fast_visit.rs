//! Visits a body that has no errors, except for those that Polonius finds, in a single walk.
//!
//! Visiting all accesses needs the results of dataflow analyses. Computing these and then going
//! through the body again is a lot of work, and nearly always its only outcome is which `mut`s are
//! needed. `visit_except_loans` does all of this at once, in reverse postorder: the state of the
//! walk is what `MaybeUninitializedPlaces` and `EverInitializedPlaces` compute, and each access is
//! checked where it occurs. The states only grow while the walk goes around loops, so what is wrong
//! for some state of a block is wrong for the final one, and the final one is checked too.
//!
//! The walk gives up at the first access that may have to be reported. The dataflow analyses and the
//! `ResultsVisitor` of `MirBorrowckCtxt` start afresh then, and it is only them that report.
//!
//! # Parts of locals
//!
//! `MoveData` has a move path for each place that is assigned or moved, and each of these paths may
//! be uninitialized. Here only the places that are moved or dropped, the "parts", have a bit of their
//! own. Any other path always has the same bit as the closest part around it, or as its local: it
//! could only differ after an assignment to a place in something uninitialized, which is an error.
//! This is also why a part can be added as soon as it is found: its bit has been known until then.
//! Only if there are many parts, they are looked for before the walk.

use std::iter::{from_fn, zip};

use rustc_data_structures::fx::FxIndexSet;
use rustc_hir::CRATE_HIR_ID;
use rustc_index::IndexVec;
use rustc_lint_defs::builtin::TAIL_EXPR_DROP_ORDER;
use rustc_middle::mir::visit::{
    MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor,
};
use rustc_middle::mir::{
    AggregateKind, AssertKind, BasicBlock, Body, BorrowKind, InlineAsmOperand, Local, Location,
    MutBorrowKind, Mutability, NonDivergingIntrinsic, Operand, Place, PlaceElem, ProjectionElem,
    RawPtrKind, Rvalue, START_BLOCK, Statement, StatementKind, Terminator, TerminatorKind,
    UnwindAction,
};
use smallvec::{SmallVec, smallvec};

use crate::{LocalMutationIsAllowed, MirBorrowckCtxt};

/// The states at the entries of blocks may have this many words, otherwise the sparse sets of the
/// dataflow analyses are better.
const MAX_WORDS: usize = 1 << 20;

/// A local may have this many parts, because they are tried one after the other.
const MAX_PARTS_OF_LOCAL: usize = 1 << 10;

impl<'tcx> MirBorrowckCtxt<'_, '_, 'tcx> {
    /// Does what visiting all accesses does if there is nothing to report, except perhaps conflicts with loans: these
    /// are left to `visit_loan_errors`. Otherwise returns `false`, and nothing has happened.
    pub(crate) fn visit_except_loans(&mut self) -> bool {
        // An access can only conflict with a loan if Polonius says so. The same is true for a `yield` and for the
        // end of the function. So the walk does not look for conflicts.
        let knows_conflicts = self.borrow_set.len() == 0 || self.polonius_output.is_some();
        if !knows_conflicts || self.infcx.tcx.sess.opts.unstable_opts.dump_mir_dataflow {
            return false;
        }

        for has_many_parts in [false, true] {
            let mut walk = Walk::new(self);
            if walk.visit_body(has_many_parts).is_some() {
                return true;
            }
            let has_too_many_parts = walk.has_too_many_parts;
            self.used_mut.clear();
            self.used_mut_upvars.clear();
            self.move_errors.clear();
            if !has_too_many_parts {
                break;
            }
        }
        false
    }
}

/// 64 elements of the two sets of a state.
#[derive(Clone, Copy)]
struct Word {
    /// Places that may be uninitialized: locals, and after them the parts.
    uninit: u64,
    /// Locals that may have been initialized before.
    ever_init: u64,
}

fn bit(index: usize) -> (usize, u64) {
    (index / 64, 1 << (index % 64))
}

/// What is known about a block.
#[derive(Clone, Copy)]
struct Entry {
    /// Where the state at the entry of the block starts in `entry_states`, or `NONE` if it is not
    /// there, or `UNUSED` if it does not matter for the block and for all that comes after it.
    state: u32,
    /// The last round in which the block was visited.
    round: u32,
    /// Whether an edge comes back to the block. Any other block needs its state only once.
    is_loop: bool,
}

const NONE: u32 = u32::MAX;
const UNUSED: u32 = u32::MAX - 1;

/// A part of a local.
struct Part<'tcx> {
    place: Place<'tcx>,
    /// The projection of the place up to the first union: a union is always moved as a whole.
    projection: &'tcx [PlaceElem<'tcx>],
    /// The part of the same local that was found before this one, or `NONE`.
    previous: u32,
}

/// Finds the places that are moved or dropped and are not a local.
struct FindParts<'tcx>(FxIndexSet<Place<'tcx>>);

impl<'tcx> Visitor<'tcx> for FindParts<'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
        if let PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
        | PlaceContext::MutatingUse(MutatingUseContext::Drop) = context
            && !place.projection.is_empty()
        {
            self.0.insert(*place);
        }
    }
}

struct Walk<'w, 'a, 'diag, 'tcx> {
    mbcx: &'w mut MirBorrowckCtxt<'a, 'diag, 'tcx>,
    body: &'a Body<'tcx>,

    /// The number of words of a state.
    words: usize,
    entries: SmallVec<[Entry; 8]>,
    entry_states: SmallVec<[Word; 4]>,
    /// Where `entry_states` has space for another state.
    free: SmallVec<[u32; 4]>,
    /// The current state also flows to this block. Usually it is the next one to be visited, and
    /// nothing has to be stored.
    next: Option<BasicBlock>,

    /// The body is visited until nothing changes, so usually once.
    round: u32,
    again: bool,
    /// Whether `used_mut` may lack temporaries that are initialized again and again in a loop.
    lacks_temporaries: bool,
    all_temporaries_matter: bool,

    /// The parts, in the order of their bits.
    parts: Vec<Part<'tcx>>,
    /// The part of each local that was found last, or `NONE`. Empty as long as there are no parts.
    last_parts: IndexVec<Local, u32>,
    has_too_many_parts: bool,

    /// Whether the lint `tail_expr_drop_order` is on, once it matters.
    has_drop_lint: Option<bool>,
}

/// `None`: there may be something to report.
type NoError = Option<()>;

fn check(no_error: bool) -> NoError {
    no_error.then_some(())
}

/// How a part of a local is related to another place in this local.
#[derive(PartialEq)]
enum Relation {
    Disjoint,
    /// The part is the place or inside of it.
    Inside,
    /// The place is inside of the part.
    Around,
    Unknown,
}

fn relation<'tcx>(part: &[PlaceElem<'tcx>], place: &[PlaceElem<'tcx>]) -> Relation {
    use ProjectionElem::*;
    for elems in zip(part, place) {
        let is_same = match elems {
            (Deref, Deref) => true,
            (Field(a, _), Field(b, _)) => a == b,
            (Downcast(_, a), Downcast(_, b)) => a == b,
            (
                ConstantIndex { offset: a, from_end: false, .. },
                ConstantIndex { offset: b, from_end: false, .. },
            ) => a == b,
            _ => return Relation::Unknown,
        };
        if !is_same {
            return Relation::Disjoint;
        }
    }
    if place.len() <= part.len() { Relation::Inside } else { Relation::Around }
}

impl<'w, 'a, 'diag, 'tcx> Walk<'w, 'a, 'diag, 'tcx> {
    fn new(mbcx: &'w mut MirBorrowckCtxt<'a, 'diag, 'tcx>) -> Self {
        let body = mbcx.body;
        let entry = Entry { state: NONE, round: 0, is_loop: false };
        Walk {
            mbcx,
            body,
            words: 0,
            entries: smallvec![entry; body.basic_blocks.len()],
            entry_states: SmallVec::new(),
            free: SmallVec::new(),
            next: None,
            round: 0,
            again: false,
            lacks_temporaries: false,
            all_temporaries_matter: false,
            parts: Vec::new(),
            last_parts: IndexVec::new(),
            has_too_many_parts: false,
            has_drop_lint: None,
        }
    }

    fn visit_body(&mut self, has_many_parts: bool) -> NoError {
        let blocks = self.body.basic_blocks.reverse_postorder();
        for &block in blocks.iter().rev() {
            if self.is_state_unused(block) {
                self.entries[block.index()].state = UNUSED;
            }
        }

        let mut places = FindParts(FxIndexSet::default());
        if has_many_parts {
            for &block in blocks {
                if self.entries[block.index()].state != UNUSED {
                    places.visit_basic_block_data(block, &self.body.basic_blocks[block]);
                }
            }
        }
        self.words = (self.body.local_decls.len() + places.0.len().max(16)).div_ceil(64);
        let word = Word { uninit: 0, ever_init: 0 };
        let mut state: SmallVec<[Word; 4]> = smallvec![word; self.words];
        let state = &mut state[..];
        for &place in &places.0 {
            self.add_part(state, place)?;
        }

        loop {
            self.round += 1;
            self.again = false;
            self.lacks_temporaries = false;
            state.fill(Word { uninit: !0, ever_init: 0 });
            for arg in self.body.args_iter() {
                self.init_local(state, arg);
            }
            self.next = Some(START_BLOCK);

            for &block in blocks {
                if self.entries[block.index()].state == UNUSED {
                    self.visit_block_without_state(block)?;
                } else {
                    self.enter_block(state, block)?;
                    self.visit_block(state, block)?;
                }
            }
            if let Some(next) = self.next.take() {
                self.flow_to(state, next)?;
            }

            if self.lacks_temporaries && !self.again {
                // The temporaries in `used_mut` only matter for the variables that are not in it.
                let mut variables = self.body.mut_vars_and_args_iter();
                self.again = variables.any(|local| !self.mbcx.used_mut.contains(&local));
                self.all_temporaries_matter = true;
            }
            if !self.again {
                return Some(());
            }
        }
    }

    /// Whether nothing in the block and after it depends on the state. This is so for most blocks of
    /// the unwind paths and at the end of the body.
    fn is_state_unused(&self, block: BasicBlock) -> bool {
        let data = &self.body.basic_blocks[block];
        let terminator = data.terminator();
        data.statements.iter().all(|statement| {
            matches!(statement.kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_))
        }) && matches!(
            terminator.kind,
            TerminatorKind::Goto { .. }
                | TerminatorKind::Drop { .. }
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::UnwindResume
                | TerminatorKind::UnwindTerminate(_)
        ) && terminator.successors().all(|block| self.entries[block.index()].state == UNUSED)
    }

    fn visit_block_without_state(&mut self, block: BasicBlock) -> NoError {
        let data = &self.body.basic_blocks[block];
        match data.terminator().kind {
            TerminatorKind::Drop { place, .. } => self.check_drop(place),
            _ => Some(()),
        }
    }

    /// Changes the state from the one after the last block to the one at the entry of `block`.
    fn enter_block(&mut self, state: &mut [Word], block: BasicBlock) -> NoError {
        let is_next = self.next == Some(block);
        if let Some(next) = self.next.take()
            && !is_next
        {
            self.flow_to(state, next)?;
        }

        let terminator = &self.body.basic_blocks[block].terminator().kind;
        let entry = &mut self.entries[block.index()];
        entry.round = self.round;
        entry.is_loop |= matches!(terminator, TerminatorKind::FalseUnwind { .. });
        if entry.state != NONE {
            let start = entry.state as usize;
            let entry_state = &mut self.entry_states[start..start + state.len()];
            if is_next {
                for (state, entry_state) in zip(state, entry_state) {
                    entry_state.uninit |= state.uninit;
                    entry_state.ever_init |= state.ever_init;
                    *state = *entry_state;
                }
            } else {
                state.copy_from_slice(entry_state);
            }
            if !entry.is_loop {
                self.free.push(entry.state);
                entry.state = NONE;
            }
        } else if !is_next {
            // The dataflow framework ignores the edges to the blocks that drop a coroutine during an
            // `async` drop.
            state.fill(Word { uninit: 0, ever_init: 0 });
        } else if entry.is_loop {
            // This state is compared with the one that comes back.
            self.store(state, block)?;
        }
        Some(())
    }

    /// Makes this the state at the entry of a block that has none yet.
    fn store(&mut self, state: &[Word], block: BasicBlock) -> NoError {
        let start = if let Some(start) = self.free.pop() {
            self.entry_states[start as usize..][..state.len()].copy_from_slice(state);
            start
        } else {
            let start = self.entry_states.len();
            check(start + state.len() <= MAX_WORDS)?;
            self.entry_states.extend_from_slice(state);
            start as u32
        };
        self.entries[block.index()].state = start;
        Some(())
    }

    fn flow_to(&mut self, state: &[Word], target: BasicBlock) -> NoError {
        let entry = &mut self.entries[target.index()];
        if entry.state == UNUSED {
            return Some(());
        }
        let is_visited = entry.round == self.round;
        entry.is_loop |= is_visited;
        if entry.state == NONE {
            self.again |= is_visited;
            return self.store(state, target);
        }
        let start = entry.state as usize;
        let entry_state = &mut self.entry_states[start..start + state.len()];
        for (i, (entry_state, state)) in zip(entry_state, state).enumerate() {
            let new_uninit = state.uninit & !entry_state.uninit;
            let mut new_ever_init = state.ever_init & !entry_state.ever_init;
            entry_state.uninit |= new_uninit;
            entry_state.ever_init |= new_ever_init;
            if is_visited && new_uninit | new_ever_init != 0 {
                // Nearly always these are temporaries that each iteration initializes. This is only
                // relevant for `used_mut`.
                let mut matters = new_uninit != 0 || self.all_temporaries_matter;
                while !matters && new_ever_init != 0 {
                    let local = 64 * i + new_ever_init.trailing_zeros() as usize;
                    let decl = &self.body.local_decls[Local::from_usize(local)];
                    matters = decl.mutability == Mutability::Not || decl.is_user_variable();
                    new_ever_init &= new_ever_init - 1;
                }
                self.again |= matters;
                self.lacks_temporaries |= !matters;
            }
        }
        Some(())
    }

    fn unwind_to(&mut self, state: &[Word], unwind: UnwindAction) -> NoError {
        match unwind {
            UnwindAction::Cleanup(target) => self.flow_to(state, target),
            _ => Some(()),
        }
    }

    fn visit_block(&mut self, state: &mut [Word], block: BasicBlock) -> NoError {
        let data = &self.body.basic_blocks[block];
        for statement in &data.statements {
            self.visit_statement(state, statement)?;
        }
        self.visit_terminator(state, data.terminator())
    }

    fn visit_statement(&mut self, state: &mut [Word], statement: &'a Statement<'tcx>) -> NoError {
        match &statement.kind {
            StatementKind::StorageLive(_)
            | StatementKind::AscribeUserType(..)
            | StatementKind::PlaceMention(..)
            | StatementKind::Coverage(..)
            | StatementKind::ConstEvalCounter => Some(()),
            // If somebody wants this lint, `check_backward_incompatible_drop` needs to know where loans are live.
            StatementKind::BackwardIncompatibleDropHint { .. } => {
                let tcx = self.mbcx.infcx.tcx;
                let level = || tcx.lint_level_spec_at_node(TAIL_EXPR_DROP_ORDER, CRATE_HIR_ID);
                check(!*self.has_drop_lint.get_or_insert_with(|| !level().is_allow()))
            }
            &StatementKind::StorageDead(local) => {
                self.uninit_local(state, local);
                let (word, mask) = bit(local.index());
                state[word].ever_init &= !mask;
                Some(())
            }
            StatementKind::Assign((place, rvalue)) => {
                self.visit_rvalue(state, rvalue)?;
                self.check_assigned(state, *place)?;
                self.init(state, *place);
                Some(())
            }
            StatementKind::FakeRead((_, place)) => self.check_use(state, *place),
            StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(operand)) => {
                self.check_operand(state, operand)
            }
            StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(..))
            | StatementKind::Nop
            | StatementKind::SetDiscriminant { .. } => None,
        }
    }

    fn visit_rvalue(&mut self, state: &mut [Word], rvalue: &'a Rvalue<'tcx>) -> NoError {
        match rvalue {
            &Rvalue::Ref(_, kind, place) => {
                if let BorrowKind::Mut { kind } = kind {
                    let is_local_mutation_allowed = match kind {
                        MutBorrowKind::ClosureCapture => LocalMutationIsAllowed::Yes,
                        MutBorrowKind::Default | MutBorrowKind::TwoPhaseBorrow => {
                            LocalMutationIsAllowed::No
                        }
                    };
                    self.check_mutation(state, place, is_local_mutation_allowed)?;
                }
                self.check_use(state, place)
            }
            &Rvalue::Reborrow(_, mutability, place) => {
                if mutability == Mutability::Mut {
                    self.check_mutation(state, place, LocalMutationIsAllowed::Yes)?;
                }
                self.check_use(state, place)
            }
            &Rvalue::RawPtr(kind, place) => {
                if let RawPtrKind::Mut = kind {
                    self.check_mutation(state, place, LocalMutationIsAllowed::No)?;
                }
                self.check_use(state, place)
            }
            Rvalue::ThreadLocalRef(_) => Some(()),
            Rvalue::Use(operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::UnaryOp(_, operand)
            | Rvalue::Cast(_, operand, _)
            | Rvalue::WrapUnsafeBinder(operand, _) => self.consume(state, operand),
            &Rvalue::Discriminant(place) => self.check_use(state, place),
            Rvalue::BinaryOp(_, (operand1, operand2)) => {
                self.consume(state, operand1)?;
                self.consume(state, operand2)
            }
            Rvalue::Aggregate(kind, operands) => {
                if let AggregateKind::Closure(def_id, _)
                | AggregateKind::CoroutineClosure(def_id, _)
                | AggregateKind::Coroutine(def_id, _) = **kind
                    && self.round == 1
                {
                    self.mbcx.propagate_closure_used_mut_upvars(def_id.expect_local(), operands);
                }
                for operand in operands {
                    self.consume(state, operand)?;
                }
                Some(())
            }
            Rvalue::CopyForDeref(_) => None,
        }
    }

    fn visit_terminator(
        &mut self,
        state: &mut [Word],
        terminator: &'a Terminator<'tcx>,
    ) -> NoError {
        match &terminator.kind {
            &TerminatorKind::Goto { target, .. } => self.next = Some(target),
            TerminatorKind::SwitchInt { discr, targets } => {
                self.consume(state, discr)?;
                for (_, target) in targets.iter() {
                    self.flow_to(state, target)?;
                }
                self.next = Some(targets.otherwise());
            }
            &TerminatorKind::Drop { place, target, unwind, .. } => {
                self.check_drop(place)?;
                self.uninit(state, place)?;
                self.unwind_to(state, unwind)?;
                self.next = Some(target);
            }
            TerminatorKind::Call { func, args, destination, target, unwind, .. } => {
                self.consume(state, func)?;
                for arg in args {
                    self.consume(state, &arg.node)?;
                }
                self.check_assigned(state, *destination)?;
                self.unwind_to(state, *unwind)?;
                if target.is_some() {
                    self.init(state, *destination);
                    self.next = *target;
                }
            }
            TerminatorKind::TailCall { func, args, .. } => {
                self.consume(state, func)?;
                for arg in args {
                    self.consume(state, &arg.node)?;
                }
            }
            TerminatorKind::Assert { cond, msg, target, unwind, .. } => {
                if let AssertKind::BoundsCheck { len, index } = &**msg {
                    self.check_operand(state, len)?;
                    self.check_operand(state, index)?;
                }
                self.consume(state, cond)?;
                self.unwind_to(state, *unwind)?;
                self.next = Some(*target);
            }
            TerminatorKind::Yield { value, resume, resume_arg, drop } => {
                self.consume(state, value)?;
                self.check_assigned(state, *resume_arg)?;
                self.init(state, *resume_arg);
                if let &Some(drop) = drop {
                    self.flow_to(state, drop)?;
                }
                self.next = Some(*resume);
            }
            TerminatorKind::InlineAsm { operands, targets, unwind, .. } => {
                for operand in operands {
                    if let InlineAsmOperand::In { value, .. }
                    | InlineAsmOperand::InOut { in_value: value, .. } = operand
                    {
                        self.consume(state, value)?;
                    }
                }
                let outputs = operands.iter().filter_map(|operand| match *operand {
                    InlineAsmOperand::Out { place, .. } => place,
                    InlineAsmOperand::InOut { out_place, .. } => out_place,
                    _ => None,
                });
                // All outputs are assigned at the same time.
                for place in outputs.clone() {
                    self.check_assigned(state, place)?;
                }
                for place in outputs {
                    self.init(state, place);
                }
                self.unwind_to(state, *unwind)?;
                for &target in targets {
                    self.flow_to(state, target)?;
                }
            }
            &TerminatorKind::FalseEdge { real_target, imaginary_target } => {
                self.flow_to(state, real_target)?;
                self.next = Some(imaginary_target);
            }
            &TerminatorKind::FalseUnwind { real_target, unwind } => {
                self.unwind_to(state, unwind)?;
                self.next = Some(real_target);
            }
            TerminatorKind::Return
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate(_)
            | TerminatorKind::CoroutineDrop
            | TerminatorKind::Unreachable => {}
        }
        Some(())
    }

    // The state.

    fn is_uninit(state: &[Word], index: usize) -> bool {
        let (word, mask) = bit(index);
        state[word].uninit & mask != 0
    }

    fn is_ever_init(state: &[Word], local: Local) -> bool {
        let (word, mask) = bit(local.index());
        state[word].ever_init & mask != 0
    }

    fn uninit_local(&self, state: &mut [Word], local: Local) {
        let (word, mask) = bit(local.index());
        state[word].uninit |= mask;
        for (index, _) in self.parts_of(local) {
            let (word, mask) = bit(index);
            state[word].uninit |= mask;
        }
    }

    fn init_local(&self, state: &mut [Word], local: Local) {
        let (word, mask) = bit(local.index());
        state[word].uninit &= !mask;
        state[word].ever_init |= mask;
        for (index, _) in self.parts_of(local) {
            let (word, mask) = bit(index);
            state[word].uninit &= !mask;
        }
    }

    /// The effect of moving or dropping a place
    fn uninit(&mut self, state: &mut [Word], place: Place<'tcx>) -> NoError {
        if let Some(local) = place.as_local() {
            self.uninit_local(state, local);
            return Some(());
        }
        // What is behind a reference can be dropped, but nothing knows that it is uninitialized then.
        if place.is_indirect_first_projection()
            && !self.body.local_decls[place.local].ty.is_box()
        {
            return Some(());
        }
        let projection = self.add_part(state, place)?;
        for (index, part) in self.parts_of(place.local) {
            let relation = relation(part.projection, projection);
            if matches!(relation, Relation::Inside | Relation::Unknown) {
                let (word, mask) = bit(index);
                state[word].uninit |= mask;
            }
        }
        Some(())
    }

    /// The effect of an assignment
    fn init(&mut self, state: &mut [Word], place: Place<'tcx>) {
        if let Some(local) = place.as_local() {
            self.init_local(state, local);
            return;
        }
        for (index, part) in self.parts_of(place.local) {
            if relation(part.projection, place.projection) == Relation::Inside {
                let (word, mask) = bit(index);
                state[word].uninit &= !mask;
            }
        }
    }

    /// All parts of a local, and their indices in the state
    fn parts_of(&self, local: Local) -> impl Iterator<Item = (usize, &Part<'tcx>)> {
        let mut next = self.last_parts.get(local).map_or(NONE, |&it| it) as usize;
        from_fn(move || {
            let part = self.parts.get(next)?;
            let index = self.body.local_decls.len() + next;
            next = part.previous as usize;
            Some((index, part))
        })
    }

    /// Makes sure that a place has a bit. Returns the projection of the part.
    fn add_part(
        &mut self,
        state: &mut [Word],
        place: Place<'tcx>,
    ) -> Option<&'tcx [PlaceElem<'tcx>]> {
        let mut number = 0;
        for (_, part) in self.parts_of(place.local) {
            if part.place == place {
                return Some(part.projection);
            }
            number += 1;
        }
        let index = self.body.local_decls.len() + self.parts.len();
        if index >= 64 * self.words || number >= MAX_PARTS_OF_LOCAL {
            self.has_too_many_parts = true;
            return None;
        }

        let tcx = self.mbcx.infcx.tcx;
        let projection = place
            .iter_projections()
            .find(|(base, _)| base.ty(self.body, tcx).ty.is_union())
            .map_or(&place.projection[..], |(base, _)| base.projection);
        let around = self
            .parts_of(place.local)
            .filter(|(_, part)| relation(part.projection, projection) == Relation::Around)
            .max_by_key(|(_, part)| part.projection.len())
            .map_or(place.local.index(), |(index, _)| index);
        let (word, mask) = bit(index);
        for state in self.entry_states.chunks_exact_mut(self.words).chain([state]) {
            if Self::is_uninit(state, around) {
                state[word].uninit |= mask;
            } else {
                state[word].uninit &= !mask;
            }
        }

        if self.parts.is_empty() {
            self.last_parts = IndexVec::from_elem(NONE, &self.body.local_decls);
        }
        let this = self.parts.len() as u32;
        let previous = std::mem::replace(&mut self.last_parts[place.local], this);
        self.parts.push(Part { place, projection, previous });
        Some(projection)
    }

    // The checks.

    /// `check_if_path_or_subpath_is_moved`
    fn check_use(&self, state: &[Word], place: Place<'tcx>) -> NoError {
        check(!Self::is_uninit(state, place.local.index()))?;
        for (index, part) in self.parts_of(place.local) {
            if Self::is_uninit(state, index) {
                check(relation(part.projection, place.projection) == Relation::Disjoint)?;
            }
        }
        Some(())
    }

    /// `consume_operand` without the effect of a move
    fn check_operand(&mut self, state: &[Word], operand: &Operand<'tcx>) -> NoError {
        match *operand {
            Operand::Copy(place) => self.check_use(state, place),
            Operand::Move(place) => {
                if !place.projection.is_empty() {
                    // The location only matters for errors.
                    self.mbcx.check_movable_place(Location::START, place);
                    check(self.mbcx.move_errors.is_empty())?;
                }
                self.check_use(state, place)
            }
            Operand::Constant(_) | Operand::RuntimeChecks(_) => Some(()),
        }
    }

    fn consume(&mut self, state: &mut [Word], operand: &Operand<'tcx>) -> NoError {
        self.check_operand(state, operand)?;
        if let Operand::Move(place) = *operand { self.uninit(state, place) } else { Some(()) }
    }

    /// `mutate_place`
    fn check_assigned(&mut self, state: &[Word], place: Place<'tcx>) -> NoError {
        if let Some(local) = place.as_local() {
            // An immutable local may be initialized once.
            if Self::is_ever_init(state, local) {
                check(self.body.local_decls[local].mutability == Mutability::Mut)?;
                self.mbcx.used_mut.insert(local);
            }
            return Some(());
        }
        // `check_if_assigned_path_is_moved` looks at some of the places that contain `place`. Usually
        // all of them are initialized.
        check(!Self::is_uninit(state, place.local.index()))?;
        for (index, part) in self.parts_of(place.local) {
            if Self::is_uninit(state, index) {
                let relation = relation(part.projection, place.projection);
                check(matches!(relation, Relation::Disjoint | Relation::Inside))?;
            }
        }
        self.check_mutation(state, place, LocalMutationIsAllowed::No)
    }

    /// `check_access_permissions` for a mutation of something that is initialized
    fn check_mutation(
        &mut self,
        state: &[Word],
        place: Place<'tcx>,
        is_local_mutation_allowed: LocalMutationIsAllowed,
    ) -> NoError {
        let root = self.mbcx.is_mutable(place.as_ref(), is_local_mutation_allowed).ok()?;
        if root.place_projection.is_empty() || self.round == 1 {
            let is_ever_init = Self::is_ever_init(state, root.place_local);
            self.mbcx.add_used_mut(root, is_ever_init);
        }
        Some(())
    }

    /// `check_access_permissions` for a drop
    fn check_drop(&self, place: Place<'tcx>) -> NoError {
        let is_mutable = || self.mbcx.is_mutable(place.as_ref(), LocalMutationIsAllowed::Yes);
        check(place.projection.is_empty() || is_mutable().is_ok())
    }
}
