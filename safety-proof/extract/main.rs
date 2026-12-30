//! Reads the functions of a crate as rustc's borrow checker sees them (MIR), and says for each of them which parts of it
//! `Safety/Lang.lean` does not have. Used by scripts/survey.sh. Same arguments as rustc; the file named by
//! `EXTRACT_OUT` gets one line of JSON for each function.
#![feature(rustc_private)]
extern crate polonius_engine;
extern crate rustc_abi;
extern crate rustc_borrowck;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod arrays;
mod translate;
mod types;

use rustc_borrowck::consumers::{get_bodies_with_borrowck_facts, BodyWithBorrowckFacts, ConsumerOptions};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Ty, TyCtxt, TypeVisitableExt};
use std::collections::BTreeSet;
use std::io::Write;
use std::sync::Mutex;

static OUT: Mutex<Vec<String>> = Mutex::new(Vec::new());

struct Look<'tcx> {
    tcx: TyCtxt<'tcx>,
    why: BTreeSet<String>,
}

impl<'tcx> Look<'tcx> {
    fn no(&mut self, why: impl Into<String>) { self.why.insert(why.into()); }

    /// Looks at a type. `above` are the structs and enums that it is a part of.
    fn ty(&mut self, t: Ty<'tcx>, above: &mut Vec<DefId>) {
        match *t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => {}
            ty::Tuple(ts) => ts.iter().for_each(|t| self.ty(t, above)),
            ty::Ref(_, t, _) => self.ty(t, above),
            ty::Adt(def, args) => {
                if t.is_box() {
                    if !t.is_box_global(self.tcx) { self.no("type: Box with another allocator") }
                    return self.ty(t.expect_boxed_ty(), above);
                }
                if def.is_phantom_data() {
                    if t.has_free_regions() { self.no("type: PhantomData with a lifetime") }
                    return;
                }
                let name = self.tcx.def_path_str(def.did());
                let foreign = !def.did().is_local();
                if above.contains(&def.did()) { return self.no("type: contains itself"); }
                if def.is_union() { return self.no("type: union"); }
                if self.tcx.adt_destructor(def.did()).is_some() {
                    return self.no(if foreign { format!("type of a library: {name}") } else { "type: own Drop".into() });
                }
                above.push(def.did());
                let before = self.why.clone();
                for field in def.all_fields() {
                    let t = field.ty(self.tcx, args).skip_norm_wip();
                    self.ty(t, above);
                }
                above.pop();
                // for a type of a library its name says more than what it has inside
                if foreign && self.why.difference(&before).any(|w| !w.starts_with("generic")) {
                    self.why = before;
                    self.no(format!("type of a library: {name}"));
                }
            }
            ty::Param(_) | ty::Alias(..) | ty::Placeholder(_) | ty::Bound(..) => self.no("generic type"),
            ty::Array(t, _) | ty::Slice(t) => { self.no("type: array or slice"); self.ty(t, above) }
            ty::RawPtr(..) => self.no("type: raw pointer"),
            ty::FnDef(..) => {}
            ty::FnPtr(..) => self.no("type: function pointer"),
            ty::Dynamic(..) => self.no("type: trait object"),
            ty::Closure(..) | ty::CoroutineClosure(..) => self.no("type: closure"),
            ty::Coroutine(..) | ty::CoroutineWitness(..) => self.no("type: coroutine"),
            _ => self.no("type: other"),
        }
    }

    fn operand(&mut self, o: &Operand<'tcx>) {
        match o {
            Operand::Copy(p) | Operand::Move(p) => self.place(p),
            Operand::Constant(c) => {
                let t = c.const_.ty();
                if t.is_ref() { self.no("constant with a reference") }
                else if !matches!(t.kind(), ty::FnDef(..)) { self.ty(t, &mut vec![]) }
            }
            Operand::RuntimeChecks(_) => {}
        }
    }

    fn place(&mut self, p: &Place<'tcx>) {
        for e in p.projection {
            match e {
                ProjectionElem::Deref | ProjectionElem::Field(..) | ProjectionElem::Downcast(..) => {}
                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. } | ProjectionElem::Subslice { .. } =>
                    self.no("type: array or slice"),
                _ => self.no("other place"),
            }
        }
    }

    fn rvalue(&mut self, body: &Body<'tcx>, e: &Rvalue<'tcx>) {
        match e {
            Rvalue::Use(o, ..) => self.operand(o),
            Rvalue::Ref(_, kind, p) => {
                self.place(p);
                match kind {
                    BorrowKind::Shared => {}
                    BorrowKind::Mut { kind: MutBorrowKind::Default } => {}
                    BorrowKind::Mut { kind: MutBorrowKind::TwoPhaseBorrow } => self.no("two-phase borrow"),
                    BorrowKind::Mut { .. } => self.no("borrow of a closure"),
                    BorrowKind::Fake(_) => self.no("small: borrow for a match"),
                }
            }
            Rvalue::Discriminant(p) => self.place(p),
            Rvalue::CopyForDeref(p) => self.place(p),
            Rvalue::BinaryOp(op, os) => {
                if os.0.ty(body, self.tcx).is_any_ptr() || os.1.ty(body, self.tcx).is_any_ptr() { self.no("type: raw pointer") }
                if !matches!(op, BinOp::Add) { self.no("small: arithmetic") }
                self.operand(&os.0); self.operand(&os.1);
            }
            Rvalue::UnaryOp(_, o) => { self.no("small: arithmetic"); self.operand(o) }
            Rvalue::Cast(kind, o, _) => {
                self.operand(o);
                match kind {
                    CastKind::IntToInt | CastKind::FloatToInt | CastKind::FloatToFloat | CastKind::IntToFloat => self.no("small: arithmetic"),
                    CastKind::Subtype => self.no("small: subtype cast"),
                    CastKind::PointerCoercion(..) => self.no("pointer cast"),
                    _ => self.no("type: raw pointer"),
                }
            }
            Rvalue::Aggregate(kind, os) => {
                os.iter().for_each(|o| self.operand(o));
                match **kind {
                    AggregateKind::Tuple | AggregateKind::Adt(..) => {}
                    AggregateKind::Array(_) => self.no("type: array or slice"),
                    AggregateKind::RawPtr(..) => self.no("type: raw pointer"),
                    _ => self.no("type: closure"),
                }
            }
            Rvalue::Repeat(o, _) => { self.operand(o); self.no("type: array or slice") }
            Rvalue::RawPtr(..) => self.no("type: raw pointer"),
            Rvalue::ThreadLocalRef(_) => self.no("static"),
            _ => self.no("other expression"),
        }
    }

    fn unwind(&mut self, u: &UnwindAction) {
        if let UnwindAction::Cleanup(_) = u { self.no("cleanup after a panic") }
    }

    fn call(&mut self, func: &Operand<'tcx>, body: &Body<'tcx>) {
        let t = func.ty(body, self.tcx);
        let ty::FnDef(callee, _) = *t.kind() else { return self.no("call of a function pointer") };
        let path = self.tcx.def_path_str(callee);
        if path == "std::boxed::Box::<T>::new" { return }
        let sig = t.fn_sig(self.tcx).skip_binder();
        let before = self.why.clone();
        sig.inputs_and_output.iter().for_each(|t| self.ty(t, &mut vec![]));
        let odd = self.why != before;
        if self.tcx.trait_of_assoc(callee).is_some() { self.no("call of a trait method") }
        else if !callee.is_local() { self.no("call of a library function") }
        else if self.tcx.generics_of(callee).requires_monomorphization(self.tcx) { self.no("call of a generic function") }
        if odd { self.no("call with a signature that is not covered") }
        if sig.safety().is_unsafe() { self.no("unsafe") }
    }

    fn body(&mut self, body: &Body<'tcx>) {
        for (l, d) in body.local_decls.iter_enumerated() {
            let _ = l;
            self.ty(d.ty, &mut vec![]);
        }
        for block in body.basic_blocks.iter() {
            for s in &block.statements {
                match &s.kind {
                    StatementKind::Assign(a) => { self.place(&a.0); self.rvalue(body, &a.1) }
                    StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {}
                    StatementKind::FakeRead(f) => { self.place(&f.1); self.no("small: mention") }
                    StatementKind::PlaceMention(p) => { self.place(p); self.no("small: mention") }
                    StatementKind::AscribeUserType(..) => self.no("small: type annotation"),
                    StatementKind::Coverage(_) | StatementKind::Nop | StatementKind::ConstEvalCounter => self.no("small: mention"),
                    _ => self.no("other statement"),
                }
            }
            match &block.terminator().kind {
                TerminatorKind::Goto { .. } | TerminatorKind::Return => {}
                TerminatorKind::SwitchInt { discr, targets } => {
                    self.operand(discr);
                    if targets.iter().count() != 1 || targets.iter().next().unwrap().0 != 0 { self.no("small: switch") }
                }
                TerminatorKind::UnwindResume | TerminatorKind::UnwindTerminate(_) => self.no("cleanup after a panic"),
                TerminatorKind::Unreachable => self.no("small: unreachable"),
                TerminatorKind::Drop { place, unwind, .. } => { self.place(place); self.unwind(unwind) }
                TerminatorKind::Call { func, args, destination, target, unwind, .. } => {
                    self.call(func, body);
                    args.iter().for_each(|a| self.operand(&a.node));
                    if !destination.projection.is_empty() { self.no("call into a part of a variable") }
                    if target.is_none() { self.no("small: call that does not return") }
                    self.unwind(unwind);
                }
                TerminatorKind::Assert { cond, unwind, .. } => { self.operand(cond); self.unwind(unwind); self.no("small: assert") }
                TerminatorKind::FalseEdge { .. } => self.no("small: false edge"),
                TerminatorKind::FalseUnwind { unwind, .. } => { self.no("small: false edge"); self.unwind(unwind) }
                _ => self.no("other jump"),
            }
        }
    }
}

fn quote(s: &str) -> String {
    let inside: String = s.chars().map(|c| match c {
        '\\' | '"' => format!("\\{c}"),
        c if (c as u32) < 32 || (c as u32) > 126 => " ".into(),
        c => c.into(),
    }).collect();
    format!("\"{inside}\"")
}

/// `hidden`: what is behind each `impl Trait`. Today's borrow checker does not say it if it rejects the function.
fn look<'tcx>(tcx: TyCtxt<'tcx>, id: LocalDefId, b: &BodyWithBorrowckFacts<'tcx>, hidden: Option<&'tcx types::Hidden<'tcx>>) {
    let kind = tcx.def_kind(id);
    if !matches!(kind, DefKind::Fn | DefKind::AssocFn | DefKind::Closure) { return }
    let mut l = Look { tcx, why: BTreeSet::new() };
    if kind == DefKind::Closure { l.no("closure") }
    else {
        if tcx.generics_of(id).requires_monomorphization(tcx) { l.no("generic function") }
        if tcx.fn_sig(id).skip_binder().safety().is_unsafe() { l.no("unsafe") }
    }
    if tcx.is_automatically_derived(tcx.local_parent(id).to_def_id()) { l.no("derived") }
    l.body(&b.body);
    let points = b.body.basic_blocks.iter().map(|b| b.statements.len() + 1).sum::<usize>();
    let loans = b.borrow_set.len();
    let why: Vec<_> = l.why.iter().map(|w| quote(w)).collect();
    let code = if kind != DefKind::Closure && tcx.fn_sig(id).skip_binder().safety().is_unsafe() { Err("unsafe".into()) }
        else if tcx.is_coroutine(id.to_def_id()) { Err("async or generator".into()) }
        else { translate::translate(tcx, id, b, hidden) };
    let (code, remark, link, outer, refused) = match code { Ok((s, r, l, o)) => (s, r, l, o, String::new()), Err(e) => (String::new(), String::new(), String::new(), 0, e) };
    let link = if std::env::var("EXTRACT_LINK").is_ok() { format!("\"link\":{},", quote(&link)) } else { String::new() };
    let line = format!("{{{link}\"name\":{},\"nodes\":{points},\"loans\":{loans},\"outer\":\"{outer}\",\"rejected\":{},\"why\":[{}],\"remark\":{},\"refused\":{},\"code\":{}}}",
        quote(&tcx.def_path_str(id)), hidden.is_none(), why.join(","), quote(&remark), quote(&refused), quote(&code));
    OUT.lock().unwrap().push(line);
}

struct Tool;
impl rustc_driver::Callbacks for Tool {
    fn config(&mut self, config: &mut rustc_interface::Config) {
        config.override_queries = Some(|_, providers| {
            providers.queries.mir_borrowck = |tcx, id| {
                let mut original = rustc_middle::util::Providers::default();
                rustc_borrowck::provide(&mut original.queries);
                let result = (original.queries.mir_borrowck)(tcx, id);
                let bodies = get_bodies_with_borrowck_facts(tcx, id, ConsumerOptions::PoloniusInputFacts);
                #[allow(rustc::potential_query_instability)]
                let mut ids: Vec<_> = bodies.keys().copied().collect();
                ids.sort_by_key(|i| i.local_def_index);
                for i in ids { look(tcx, i, &bodies[&i], result.ok()) }
                result
            };
        });
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let code = rustc_driver::catch_with_exit_code(|| rustc_driver::compiler_entrypoint(&args, &mut Tool));
    if let Ok(path) = std::env::var("EXTRACT_OUT") {
        let mut f = std::fs::File::create(path).unwrap();
        for line in OUT.lock().unwrap().iter() { writeln!(f, "{line}").unwrap() }
    }
    std::process::exit(if code == std::process::ExitCode::SUCCESS { 0 } else { 1 });
}
