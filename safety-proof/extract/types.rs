//! Types of rustc in the language of `Safety/Lang.lean`, and what rustc knows about their lifetimes.
use rustc_borrowck::consumers::BodyWithBorrowckFacts;
use rustc_data_structures::fx::FxIndexMap;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_infer::infer::outlives::env::OutlivesEnvironment;
use rustc_infer::infer::region_constraints::ConstraintKind;
use rustc_infer::infer::{InferCtxt, RegionVariableOrigin, TyCtxtInferExt};
use rustc_infer::traits::{Obligation, ObligationCause};
use rustc_middle::ty::outlives::{push_outlives_components, Component};
use rustc_middle::ty::relate::{self, Relate, RelateResult, TypeRelation};
use rustc_middle::ty::{self, GenericArgs, Ty, TyCtxt, TypeFoldable, TypeVisitableExt};
use rustc_span::DUMMY_SP;
use rustc_trait_selection::regions::OutlivesEnvironmentBuildExt;
use rustc_trait_selection::traits::query::dropck_outlives::compute_dropck_outlives_inner;
use rustc_trait_selection::traits::query::type_op::DropckOutlives;
use rustc_trait_selection::traits::ObligationCtxt;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use std::rc::Rc;

pub type No<T> = Result<T, String>;
pub fn no<T>(why: &str) -> No<T> { Err(why.into()) }

/// `Safety.Ty`
#[derive(Clone, PartialEq, Debug)]
pub enum T {
    Int, Box(Box<T>), Ref(usize, bool, Box<T>), Pair(Box<T>, Box<T>), Sum(Box<T>, Box<T>), Named(usize, Vec<usize>, Vec<usize>),
    /// A type that contains itself: all definitions of its group, and its number.
    Recur(Box<T>, usize), Var(usize),
}

impl T {
    pub fn write(&self, out: &mut String, num: &dyn Fn(usize) -> usize) {
        match self {
            T::Int => out.push_str("i "),
            T::Box(t) => { out.push_str("b "); t.write(out, num) }
            T::Ref(r, m, t) => { write!(out, "{} {} ", if *m { "m" } else { "r" }, num(*r)).unwrap(); t.write(out, num) }
            T::Pair(t, u) => { out.push_str("p "); t.write(out, num); u.write(out, num) }
            T::Sum(t, u) => { out.push_str("s "); t.write(out, num); u.write(out, num) }
            T::Named(n, co, inv) => {
                write!(out, "n {n} ").unwrap();
                for l in [co, inv] { write!(out, "{} ", l.len()).unwrap(); for r in l { write!(out, "{} ", num(*r)).unwrap() } }
            }
            T::Recur(defs, i) => { write!(out, "c {i} ").unwrap(); defs.write(out, num) }
            T::Var(i) => write!(out, "v {i} ").unwrap(),
        }
    }
    pub fn plain(&self) -> bool {
        match self { T::Int => true, T::Pair(t, u) | T::Sum(t, u) => t.plain() && u.plain(), _ => false }
    }
    /// Has a black box in it.
    pub fn has_box(&self) -> bool {
        match self {
            T::Int | T::Var(_) => false,
            T::Named(..) => true,
            T::Box(t) | T::Ref(_, _, t) | T::Recur(t, _) => t.has_box(),
            T::Pair(t, u) | T::Sum(t, u) => t.has_box() || u.has_box(),
        }
    }
    pub fn size(&self) -> usize {
        match self {
            T::Int | T::Named(..) | T::Var(_) => 1,
            T::Box(t) | T::Ref(_, _, t) | T::Recur(t, _) => 1 + t.size(),
            T::Pair(t, u) | T::Sum(t, u) => 1 + t.size() + u.size(),
        }
    }
    /// `Safety.Ty.varViaMut`
    fn via_mut(&self, m: bool) -> bool {
        match self {
            T::Var(_) => m,
            T::Box(t) => t.via_mut(m),
            T::Ref(_, w, t) => t.via_mut(m || *w),
            T::Pair(t, u) | T::Sum(t, u) => t.via_mut(m) || u.via_mut(m),
            _ => false,
        }
    }
    /// `Safety.Ty.close`
    fn close(&self, defs: &T) -> T {
        let c = |t: &T| Box::new(t.close(defs));
        match self {
            T::Var(i) => T::Recur(Box::new(defs.clone()), *i),
            T::Box(t) => T::Box(c(t)),
            T::Ref(r, m, t) => T::Ref(*r, *m, c(t)),
            T::Pair(t, u) => T::Pair(c(t), c(u)),
            T::Sum(t, u) => T::Sum(c(t), c(u)),
            _ => self.clone(),
        }
    }
    /// `Safety.Ty.unfold`
    pub fn unfold(&self) -> T {
        let T::Recur(defs, i) = self else { return self.clone() };
        let mut rest = &**defs;
        for _ in 0..*i { if let T::Pair(_, r) = rest { rest = r } }
        if let T::Pair(t, _) = rest { t.close(defs) } else { self.clone() }
    }
    /// The lifetimes. `true` for those behind a `&mut`, or that may be behind one.
    pub fn places(&self) -> Vec<(usize, bool)> {
        fn go(t: &T, inv: bool, out: &mut Vec<(usize, bool)>) {
            match t {
                T::Int | T::Var(_) => {}
                T::Box(t) => go(t, inv, out),
                T::Recur(t, _) => go(t, inv || t.via_mut(false), out),
                T::Ref(r, m, t) => { out.push((*r, inv)); go(t, inv || *m, out) }
                T::Pair(t, u) | T::Sum(t, u) => { go(t, inv, out); go(u, inv, out) }
                T::Named(_, co, both) => { out.extend(co.iter().map(|r| (*r, inv))); out.extend(both.iter().map(|r| (*r, true))) }
            }
        }
        let mut out = vec![];
        go(self, false, &mut out);
        out
    }
    /// The same type, up to lifetimes.
    pub fn same(&self, other: &T) -> bool {
        match (self, other) {
            (T::Int, T::Int) => true,
            (T::Box(t), T::Box(u)) => t.same(u),
            (T::Ref(_, m, t), T::Ref(_, n, u)) => m == n && t.same(u),
            (T::Pair(t, u), T::Pair(v, w)) | (T::Sum(t, u), T::Sum(v, w)) => t.same(v) && u.same(w),
            (T::Named(n, a, b), T::Named(m, c, d)) => n == m && a.len() == c.len() && b.len() == d.len(),
            (T::Recur(t, i), T::Recur(u, j)) => i == j && t.same(u),
            (T::Var(i), T::Var(j)) => i == j,
            _ => false,
        }
    }
    /// A value of a type without any bits.
    pub fn zero(&self) -> Option<String> {
        match self { T::Int => Some("o c 0 ".into()), T::Pair(t, u) => Some(format!("P {}{}", t.zero()?, u.zero()?)), _ => None }
    }
}

/// Numbers from here on stand for the lifetimes of type parameters.
pub const GHOST: usize = 1 << 40;
/// A type with more parts than this is a black box.
const LARGE: usize = 10000;

/// Collects the lifetimes of a type, with their variance, like `VarianceExtractor` in rustc_borrowck.
struct Lifetimes<'tcx> { tcx: TyCtxt<'tcx>, now: ty::Variance, out: Vec<(ty::Region<'tcx>, ty::Variance)> }

impl<'tcx> TypeRelation<TyCtxt<'tcx>> for Lifetimes<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> { self.tcx }
    fn relate_ty_args(&mut self, a_ty: Ty<'tcx>, _: Ty<'tcx>, id: DefId, a: GenericArgs<'tcx>, b: GenericArgs<'tcx>,
        _: impl FnOnce(GenericArgs<'tcx>) -> Ty<'tcx>) -> RelateResult<'tcx, Ty<'tcx>> {
        relate::relate_args_with_variances(self, self.tcx.variances_of(id), a, b)?;
        Ok(a_ty)
    }
    fn relate_with_variance<V: Relate<TyCtxt<'tcx>>>(&mut self, v: ty::Variance, _: ty::VarianceDiagInfo<TyCtxt<'tcx>>, a: V, b: V) -> RelateResult<'tcx, V> {
        let before = self.now;
        self.now = before.xform(v);
        let r = self.relate(a, b);
        self.now = before;
        r
    }
    fn tys(&mut self, a: Ty<'tcx>, b: Ty<'tcx>) -> RelateResult<'tcx, Ty<'tcx>> { relate::structurally_relate_tys(self, a, b) }
    fn regions(&mut self, a: ty::Region<'tcx>, _: ty::Region<'tcx>) -> RelateResult<'tcx, ty::Region<'tcx>> {
        if !a.is_bound() { self.out.push((a, self.now)) }
        Ok(a)
    }
    fn consts(&mut self, a: ty::Const<'tcx>, b: ty::Const<'tcx>) -> RelateResult<'tcx, ty::Const<'tcx>> { relate::structurally_relate_consts(self, a, b) }
    fn binders<V: Relate<TyCtxt<'tcx>>>(&mut self, a: ty::Binder<'tcx, V>, _: ty::Binder<'tcx, V>) -> RelateResult<'tcx, ty::Binder<'tcx, V>> {
        self.relate(a.skip_binder(), a.skip_binder())?;
        Ok(a)
    }
}

/// What is found out on the way, and changes the translation of the whole function.
#[derive(Default, Clone, PartialEq)]
pub struct Found<'tcx> {
    /// Large types, and those that contain themselves with other lifetimes or types, without their lifetimes.
    black: Vec<Ty<'tcx>>,
    /// Associated types that have a lifetime of their own in the signature, like the type parameters.
    more: Vec<Ty<'tcx>>,
}

enum Stop<'tcx> { Black(Ty<'tcx>), No(String) }

/// Structs and enums that contain each other, as far as they are definitions. They are always in the same order, whichever of
/// them one looks at. The other ones in the circle are written out: `Option<Box<Node>>`, if `Node` is a definition.
struct Group<'tcx> { members: Vec<Ty<'tcx>>, defs: OnceCell<T> }

/// What `impl Trait` stands for in the result of this function.
pub type Hidden<'tcx> = FxIndexMap<LocalDefId, ty::DefinitionSiteHiddenType<'tcx>>;

pub struct Types<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// Arrays that are tuples here (`arrays::apart`).
    apart: HashSet<Ty<'tcx>>,
    hidden: Option<&'tcx Hidden<'tcx>>,
    infcx: InferCtxt<'tcx>,
    env: ty::ParamEnv<'tcx>,
    /// The number of lifetimes in the signature, without that for the body of the function.
    pub ordinary: usize,
    /// For a closure: the lifetimes below this one are those of the function around it. Otherwise 0.
    pub outer: usize,
    /// rustc uses the numbers below this one.
    pub old: usize,
    early: HashMap<u32, usize>,
    late: Vec<(ty::LateParamRegionKind, usize)>,
    params: Vec<Ty<'tcx>>,
    /// `T: 'a` for a type parameter or an associated type, without the lifetimes in it.
    outlives: Vec<(Ty<'tcx>, usize)>,
    known: BTreeSet<(usize, usize)>,
    pub found: RefCell<Found<'tcx>>,
    names: RefCell<HashMap<Ty<'tcx>, usize>>,
    seen: RefCell<HashMap<Ty<'tcx>, T>>,
    /// For each struct and enum its group, if it contains itself.
    groups: RefCell<HashMap<Ty<'tcx>, Option<Rc<Group<'tcx>>>>>,
    made: RefCell<Vec<usize>>,
}

impl<'tcx> Types<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, id: LocalDefId, facts: &BodyWithBorrowckFacts<'tcx>, hidden: Option<&'tcx Hidden<'tcx>>, found: Found<'tcx>) -> Self {
        let input = facts.input_facts.as_ref().unwrap();
        let mut old = 1 + input.subset_base.iter().flat_map(|r| [r.0, r.1]).chain(input.loan_issued_at.iter().map(|r| r.0))
            .chain(input.use_of_var_derefs_origin.iter().map(|r| r.1)).chain(input.drop_of_var_derefs_origin.iter().map(|r| r.1))
            .chain(input.universal_region.iter().copied()).map(|r| usize::from(r)).max().unwrap_or(0);
        tcx.for_each_free_region(&facts.body, |r| if let ty::ReVar(v) = r.kind() { old = old.max(v.as_usize() + 1) });
        let infcx = tcx.infer_ctxt().build(ty::TypingMode::borrowck(tcx, id));
        for _ in 0..old { infcx.next_region_var(RegionVariableOrigin::Misc(DUMMY_SP)); }
        let root = tcx.typeck_root_def_id(id.to_def_id());
        let args = ty::GenericArgs::identity_for_item(tcx, root);
        let early: HashMap<u32, usize> = args.regions().enumerate().filter_map(|(k, r)| match r.kind() { ty::ReEarlyParam(p) => Some((p.index, 1 + k)), _ => None }).collect();
        let is_fn = matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn);
        let mut late = vec![];
        if is_fn {
            for (i, b) in tcx.fn_sig(id).instantiate_identity().skip_norm_wip().bound_vars().iter().enumerate() {
                if let ty::BoundVariableKind::Region(k) = b { late.push((ty::LateParamRegionKind::from_bound(ty::BoundVar::from_usize(i), k), 1 + early.len() + late.len())) }
            }
        }
        let ordinary = input.universal_region.len() - 1;
        // `UniversalRegionsBuilder::build`: the last ones are those of the closure's own signature, and that of `self`
        let outer = match tcx.type_of(id).instantiate_identity().skip_norm_wip().kind() {
            ty::Closure(_, args) if tcx.is_closure_like(id.to_def_id()) =>
                ordinary - 1 - args.as_closure().sig().bound_vars().iter().filter(|b| matches!(b, ty::BoundVariableKind::Region(_))).count(),
            _ => 0,
        };
        let known = known(input.known_placeholder_subset.iter().map(|r| (usize::from(r.0), usize::from(r.1))).collect());
        let mut me = Types { tcx, apart: crate::arrays::apart(tcx, &facts.body), hidden, infcx, env: tcx.param_env(id), ordinary, outer, old, early, late, params: args.types().collect(),
            outlives: vec![], known, found: RefCell::new(found), names: Default::default(), seen: Default::default(), groups: Default::default(),
            made: Default::default() };
        let wf: Vec<Ty<'tcx>> = if is_fn {
            let ocx = ObligationCtxt::new(&me.infcx);
            ocx.assumed_wf_types(me.env, id).map(|s| s.into_iter().collect()).unwrap_or_default()
        } else {
            let mut all: Vec<_> = facts.body.local_decls.iter().take(1 + facts.body.arg_count).map(|d| d.ty).collect();
            // what a closure has captured is well-formed, too
            if let Some(ty::Closure(_, args)) = all.get(1).map(|t| *t.peel_refs().kind()) { all.extend(args.as_closure().upvar_tys()) }
            all
        };
        let env = OutlivesEnvironment::new(&me.infcx, id, me.env, wf);
        let mut pairs: Vec<(Ty<'tcx>, ty::Region<'tcx>)> = env.region_bound_pairs().iter().map(|ty::OutlivesClause(k, r)| (k.to_ty(tcx), *r)).collect();
        for b in env.known_type_outlives() {
            match b.no_bound_vars() {
                Some(ty::OutlivesClause(t, r)) => pairs.push((t, r)),
                None => pairs.push((b.skip_binder().0, tcx.lifetimes.re_static)),
            }
        }
        // the answers can have new names for the lifetimes of a closure
        let pairs = me.settle(pairs);
        me.outlives = pairs.into_iter().filter_map(|(t, r)| Some((me.erase(t), me.region(r).ok()?))).collect();
        me
    }

    fn erase(&self, t: Ty<'tcx>) -> Ty<'tcx> { self.tcx.erase_and_anonymize_regions(t) }
    pub fn is_apart(&self, t: Ty<'tcx>) -> bool { self.apart.contains(&self.erase(t)) }
    /// The number of elements.
    pub fn length(&self, t: Ty<'tcx>) -> Option<u64> { let ty::Array(_, n) = t.kind() else { return None }; n.try_to_target_usize(self.tcx) }

    /// `impl Trait` in the result of this function is the type that the function gives it. For its callers it is a black box.
    pub fn reveal<V: TypeFoldable<TyCtxt<'tcx>>>(&self, value: V) -> V {
        if !value.has_opaque_types() { return value }
        value.fold_with(&mut ty::BottomUpFolder { tcx: self.tcx, lt_op: |r| r, ct_op: |c| c, ty_op: |t| {
            let ty::Alias(_, a) = t.kind() else { return t };
            let ty::Opaque { def_id } = a.kind else { return t };
            let Some(inside) = def_id.as_local().and_then(|d| self.hidden?.get(&d)) else { return t };
            let inside = inside.ty.instantiate(self.tcx, a.args).skip_norm_wip();
            self.reveal(self.normalize(inside).unwrap_or(inside))
        } })
    }

    pub fn region(&self, r: ty::Region<'tcx>) -> No<usize> {
        match r.kind() {
            ty::ReVar(v) => Ok(v.as_usize()),
            ty::ReStatic => Ok(0),
            ty::ReEarlyParam(p) => self.early.get(&p.index).copied().ok_or("lifetime of another kind".into()),
            ty::ReLateParam(p) => self.late.iter().find(|l| l.0 == p.kind).map(|l| l.1).ok_or("lifetime of another kind".into()),
            _ => no("lifetime of another kind"),
        }
    }
    /// Not a lifetime of rustc: one that a call chooses.
    pub fn is_new(&self, r: usize) -> bool { self.old <= r && r < GHOST }
    /// A new lifetime for code that rustc does not have.
    pub fn fresh(&self) -> ty::Region<'tcx> { self.infcx.next_region_var(RegionVariableOrigin::Misc(DUMMY_SP)) }

    /* Numbers: first the ordinary lifetimes of the signature, then those for type parameters, then the others of rustc, and at
    last the new ones that are used. */
    fn ghosts(&self) -> usize { self.params.len() + self.found.borrow().more.len() }
    pub fn lifetimes(&self) -> usize { self.ordinary + self.ghosts() }
    pub fn num(&self, r: usize) -> usize {
        if r < self.ordinary { return r }
        if r >= GHOST { return self.ordinary + r - GHOST }
        if !self.is_new(r) { return r + self.ghosts() }
        let mut made = self.made.borrow_mut();
        let i = made.iter().position(|m| *m == r).unwrap_or_else(|| { made.push(r); made.len() - 1 });
        self.old + i + self.ghosts()
    }

    /// How many numbers have been used.
    pub fn total(&self) -> usize { self.old + self.ghosts() + self.made.borrow().len() }

    /// Takes the relations between lifetimes that rustc found since the last time, and gives equal ones the same number.
    fn settle<V: TypeFoldable<TyCtxt<'tcx>>>(&self, value: V) -> V {
        let _ = self.infcx.take_registered_region_obligations();
        let _ = self.infcx.take_registered_region_assumptions();
        let data = self.infcx.take_and_reset_region_constraints();
        let mut up: BTreeMap<usize, usize> = BTreeMap::new();
        fn top(up: &BTreeMap<usize, usize>, mut x: usize) -> usize { while let Some(y) = up.get(&x) { x = *y } x }
        let mut less = BTreeSet::new();
        for (c, _) in &data.constraints {
            let (Ok(a), Ok(b)) = (self.region(c.sub), self.region(c.sup)) else { continue };
            let equal = matches!(c.kind, ConstraintKind::VarEqVar | ConstraintKind::VarEqReg | ConstraintKind::RegEqReg);
            if equal || less.contains(&(b, a)) {
                let (a, b) = (top(&up, a), top(&up, b));
                if a != b { up.insert(a.max(b), a.min(b)); }
            }
            less.insert((a, b));
        }
        ty::fold_regions(self.tcx, value, |r, _| match self.region(r) {
            Ok(n) => ty::Region::new_var(self.tcx, ty::RegionVid::from_usize(top(&up, n))),
            Err(_) => r,
        })
    }

    /// Replaces associated types by the types that they stand for, if this is known.
    fn normalize<V: TypeFoldable<TyCtxt<'tcx>>>(&self, value: V) -> No<V> {
        if !value.has_aliases() { return Ok(value) }
        let ocx = ObligationCtxt::new(&self.infcx);
        let value = ocx.deeply_normalize(&ObligationCause::dummy(), self.env, ty::Unnormalized::new_wip(value)).map_err(|_| "type that cannot be normalized".to_string());
        let value = value.map(|v| self.infcx.deeply_resolve_ignoring_regions(v));
        match value { Ok(v) => Ok(self.settle(v)), Err(e) => { self.settle(()); Err(e) } }
    }

    /// The lifetimes that the drop of such a value uses, by the rules of rustc. Types of a library can promise that it does not
    /// use some of them (`may_dangle`).
    pub fn dropped(&self, t: Ty<'tcx>) -> No<BTreeSet<usize>> {
        let ocx = ObligationCtxt::new(&self.infcx);
        let found = compute_dropck_outlives_inner(&ocx, self.env.and(DropckOutlives { dropped_ty: t }), DUMMY_SP);
        let kinds = found.map(|r| self.infcx.deeply_resolve_ignoring_regions(r.kinds));
        let kinds = self.settle(kinds.unwrap_or_default());
        let mut out = BTreeSet::new();
        for k in &kinds { self.tcx.for_each_free_region(k, |r| if let Ok(r) = self.region(r) { out.insert(r); }) }
        Ok(out)
    }

    /// The types of the parameters, and last the type of the result.
    pub fn signature(&self, sig: ty::PolyFnSig<'tcx>) -> No<Vec<Ty<'tcx>>> {
        let (sig, _) = self.tcx.instantiate_bound_regions(sig, |_| self.infcx.next_region_var(RegionVariableOrigin::Misc(DUMMY_SP)));
        self.normalize(sig.inputs_and_output.iter().collect())
    }

    /// Everything of the form `T: 'a` that has to hold so that these types make sense, and that the function asks for.
    pub fn required(&self, types: &[Ty<'tcx>], callee: Option<(DefId, GenericArgs<'tcx>)>) -> Vec<(Ty<'tcx>, ty::Region<'tcx>)> {
        let ocx = ObligationCtxt::new(&self.infcx);
        let cause = ObligationCause::dummy();
        let mut clauses: Vec<ty::Clause<'tcx>> = vec![];
        if let Some((f, args)) = callee {
            for c in self.tcx.clauses_of(f).instantiate(self.tcx, args).clauses {
                let c = c.skip_norm_wip();
                if c.as_type_outlives_clause().is_some() { if let Ok(c) = self.normalize(c) { clauses.push(c) } }
            }
        }
        for c in clauses { ocx.register_obligation(Obligation::new(self.tcx, cause.clone(), self.env, c)) }
        for t in types {
            let wf = ty::ClauseKind::WellFormed((*t).into());
            ocx.register_obligation(Obligation::new(self.tcx, cause.clone(), self.env, ty::Binder::dummy(ty::PredicateKind::Clause(wf))))
        }
        let _ = ocx.try_evaluate_obligations();
        let found: Vec<_> = self.infcx.take_registered_region_obligations().into_iter().map(|c| (self.infcx.deeply_resolve_ignoring_regions(c.sup_type), c.sub_region)).collect();
        self.settle(found)
    }

    /// The lifetimes for the type parameters and associated types in a type.
    pub fn ghosts_in(&self, t: Ty<'tcx>) -> No<Vec<usize>> {
        let mut parts = Default::default();
        push_outlives_components(self.tcx, t, &mut parts);
        let mut out = vec![];
        self.ghosts_of(&parts, &mut out);
        Ok(out)
    }
    fn ghosts_of(&self, parts: &[Component<TyCtxt<'tcx>>], out: &mut Vec<usize>) {
        for c in parts {
            match c {
                Component::Param(p) => if let Some(i) = self.params.iter().position(|t| *t == p.to_ty(self.tcx)) { out.push(GHOST + i) },
                Component::Alias(_, a) => {
                    let t = self.erase(a.to_ty(self.tcx, ty::IsRigid::No));
                    let mut found = self.found.borrow_mut();
                    let i = found.more.iter().position(|u| *u == t).unwrap_or_else(|| { found.more.push(t); found.more.len() - 1 });
                    out.push(GHOST + self.params.len() + i)
                }
                Component::EscapingAlias(l) => self.ghosts_of(l, out),
                _ => {}
            }
        }
    }

    /// All relations `T: 'a` with lifetimes of the signature that the function may use.
    pub fn declared(&self) -> Vec<(usize, usize)> {
        let more = self.found.borrow().more.clone();
        let all = self.params.iter().chain(&more).enumerate();
        all.flat_map(|(i, t)| (0..self.ordinary).filter(|r| self.lives(*t, *r)).map(move |r| (GHOST + i, r))).collect()
    }
    fn longer(&self, a: usize, b: usize) -> bool { a == b || a == 0 || self.known.contains(&(a, b)) }
    /// `T: 'r`, by the rules of rustc (`VerifyBoundCx`): it is declared, or it holds for all parts of an associated type.
    fn lives(&self, t: Ty<'tcx>, r: usize) -> bool {
        if self.outlives.iter().any(|(u, s)| *u == t && self.longer(*s, r)) { return true }
        let ty::Alias(_, a) = t.kind() else { return false };
        let (ty::Projection { def_id: id } | ty::Inherent { def_id: id } | ty::Opaque { def_id: id } | ty::Free { def_id: id }) = a.kind;
        for c in self.tcx.item_self_bounds(id).instantiate(self.tcx, a.args).skip_norm_wip().iter() {
            if let Some(c) = c.as_type_outlives_clause().and_then(|c| c.no_bound_vars()) { if c.1.is_static() { return true } }
        }
        // the lifetimes in it are not known any more
        if a.args.regions().next().is_some() { return false }
        a.args.types().all(|u| {
            let mut parts = Default::default();
            push_outlives_components(self.tcx, u, &mut parts);
            parts.iter().all(|c| match c {
                Component::Param(p) => self.lives(p.to_ty(self.tcx), r),
                Component::Alias(_, a) => self.lives(self.erase(a.to_ty(self.tcx, ty::IsRigid::No)), r),
                _ => false,
            })
        })
    }

    pub fn free(&self, t: Ty<'tcx>) -> Vec<ty::Region<'tcx>> {
        let mut out = vec![];
        self.tcx.for_each_free_region(&t, |r| out.push(r));
        out
    }

    pub fn variances(&self, t: Ty<'tcx>) -> Vec<(usize, ty::Variance)> {
        let t = self.reveal(t);
        let mut l = Lifetimes { tcx: self.tcx, now: ty::Covariant, out: vec![] };
        let _ = l.relate(t, t);
        l.out.into_iter().filter_map(|(r, v)| Some((self.region(r).ok()?, v))).collect()
    }

    /// Only the name of the type and its lifetimes. Contravariant ones belong to parameters of function pointers, which
    /// hold no data.
    fn black_box(&self, t: Ty<'tcx>) -> T {
        let mut names = self.names.borrow_mut();
        let new = names.len();
        let name = *names.entry(self.erase(t)).or_insert(new);
        let (mut co, mut inv) = (vec![], vec![]);
        for (r, v) in self.variances(t) { match v { ty::Covariant => co.push(r), ty::Invariant => inv.push(r), _ => {} } }
        T::Named(name, co, inv)
    }

    fn fields(&self, ts: Vec<Ty<'tcx>>, within: Option<&Group<'tcx>>) -> Result<T, Stop<'tcx>> {
        let mut all = T::Int;
        for t in ts.into_iter().rev() { all = T::Pair(Box::new(self.ty(t, within)?), Box::new(all)) }
        Ok(all)
    }

    pub fn variant(&self, v: &ty::VariantDef, args: GenericArgs<'tcx>) -> No<Vec<Ty<'tcx>>> {
        v.fields.iter().map(|f| self.normalize(f.ty(self.tcx, args).skip_norm_wip())).collect()
    }

    /// Whether the inside of a struct or enum counts: that of a library only if all of it is public.
    fn open(&self, def: ty::AdtDef<'tcx>) -> bool {
        !def.is_phantom_data() && !def.is_union() && !def.is_unsafe_cell() && !def.is_manually_drop() &&
            (def.did().is_local() || def.is_enum() || def.all_fields().all(|f| f.vis.is_public()) || self.revealed(def))
    }
    /// The libraries named in `EXTRACT_OPEN` are no black boxes: for the test in Testing/Link.lean, and for the crates of one project
    /// in scripts/check-project.sh.
    fn revealed(&self, def: ty::AdtDef<'tcx>) -> bool {
        std::env::var("EXTRACT_OPEN").is_ok_and(|l| l.split(',').any(|n| self.tcx.crate_name(def.did().krate).as_str() == n))
    }
    /// For each type parameter and associated type with a lifetime of its own its number as a black box, if it has one.
    pub fn parameters(&self) -> Vec<String> {
        let more = self.found.borrow().more.clone();
        self.params.iter().chain(&more).map(|t| self.names.borrow().get(t).map_or("-".into(), |n| n.to_string())).collect()
    }

    /// Not a black box from the start.
    fn entered(&self, t: Ty<'tcx>, def: ty::AdtDef<'tcx>) -> bool {
        !def.is_phantom_data() && !self.found.borrow().black.contains(&self.erase(t)) &&
            (self.open(def) || def.is_union() || def.is_unsafe_cell() || def.is_manually_drop())
    }

    /// The structs and enums in the fields of this one, also behind pointers.
    fn inside(&self, t: Ty<'tcx>) -> Result<Vec<Ty<'tcx>>, Stop<'tcx>> {
        let ty::Adt(def, args) = *t.kind() else { return Ok(vec![]) };
        let (mut todo, mut out) = (vec![], vec![]);
        for v in def.variants() { todo.extend(self.variant(v, args).map_err(Stop::No)?) }
        while let Some(t) = todo.pop() {
            match *t.kind() {
                ty::Pat(t, _) | ty::Ref(_, t, _) | ty::Array(t, _) | ty::Slice(t) => todo.push(t),
                ty::Tuple(ts) => todo.extend(ts.iter()),
                ty::Closure(_, args) => todo.extend(args.as_closure().upvar_tys()),
                ty::Adt(..) if t.is_box_global(self.tcx) => todo.push(t.expect_boxed_ty()),
                ty::Adt(def, _) if self.entered(t, def) => out.push(t),
                _ => {}
            }
        }
        Ok(out)
    }

    /// Of the types in a group always the same one becomes a black box, if there has to be one.
    fn chosen(&self, all: &[Ty<'tcx>]) -> Stop<'tcx> {
        let rank = |t: &Ty<'tcx>| match t.kind() { ty::Adt(d, _) => (!d.did().is_local(), format!("{t:?}")), _ => (true, String::new()) };
        Stop::Black(all.iter().map(|t| self.erase(*t)).min_by_key(rank).unwrap())
    }

    fn group(&self, t: Ty<'tcx>) -> Result<Option<Rc<Group<'tcx>>>, Stop<'tcx>> {
        if !self.groups.borrow().contains_key(&t) { self.visit(t, &mut HashMap::new(), &mut vec![])?; }
        Ok(self.groups.borrow()[&t].clone())
    }
    /// Finds the groups of this type and of all that it contains (Tarjan's algorithm). The result is the lowest number in
    /// `stack` of a type that this one leads to.
    fn visit(&self, t: Ty<'tcx>, number: &mut HashMap<Ty<'tcx>, usize>, stack: &mut Vec<Ty<'tcx>>) -> Result<usize, Stop<'tcx>> {
        // `struct S<T>(Option<Box<S<(T, T)>>>)` contains a larger type each time
        if t.walk().take(200).count() == 200 {
            let same = |u: &&Ty<'tcx>| u.ty_adt_def() == t.ty_adt_def();
            return Err(Stop::Black(self.erase(*stack.iter().find(same).unwrap_or(&t))))
        }
        if number.len() > 3000 { return Err(Stop::No("type: too many parts".into())) }
        let first = number.len();
        number.insert(t, first);
        stack.push(t);
        let (mut low, mut circle) = (first, false);
        for u in self.inside(t)? {
            circle |= u == t;
            if self.groups.borrow().contains_key(&u) { continue }
            low = low.min(match number.get(&u) { Some(n) => *n, None => self.visit(u, number, stack)? })
        }
        if low == first {
            let all = stack.split_off(stack.iter().position(|u| *u == t).unwrap());
            let group = if !circle && all.len() == 1 { None } else {
                let mut members = self.definitions(&all)?;
                members.sort_by_cached_key(|t| format!("{:?}", self.erase(*t)));
                // the same type with other lifetimes
                if members.windows(2).any(|w| format!("{:?}", self.erase(w[0])) == format!("{:?}", self.erase(w[1]))) { return Err(self.chosen(&members)) }
                Some(Rc::new(Group { members, defs: OnceCell::new() }))
            };
            for u in all { self.groups.borrow_mut().insert(u, group.clone()); }
        }
        Ok(low)
    }

    /// The types of a circle that become definitions.
    fn definitions(&self, all: &[Ty<'tcx>]) -> Result<Vec<Ty<'tcx>>, Stop<'tcx>> {
        // unions and cells become black boxes
        let open = all.iter().copied().filter(|t| t.ty_adt_def().is_some_and(|d| self.open(d)));
        let outer = |t: &Ty<'tcx>| t.walk().skip(1).any(|a| a.as_type().is_some_and(|u| all.contains(&u)));
        let (rest, mut members): (Vec<_>, Vec<_>) = open.partition(outer);
        // unless these are a circle without the others
        let inside: HashMap<Ty<'tcx>, Vec<Ty<'tcx>>> = rest.iter().map(|t| Ok((*t, self.inside(*t)?))).collect::<Result<_, _>>()?;
        for t in &rest {
            let (mut seen, mut todo) = (HashSet::new(), vec![*t]);
            while let Some(u) = todo.pop() { for v in inside.get(&u).into_iter().flatten() { if seen.insert(*v) { todo.push(*v) } } }
            if seen.contains(t) { members.push(*t) }
        }
        Ok(members)
    }

    fn defs(&self, g: &Group<'tcx>) -> Result<T, Stop<'tcx>> {
        if let Some(d) = g.defs.get() { return Ok(d.clone()) }
        let mut all = T::Int;
        for t in g.members.iter().rev() {
            let ty::Adt(def, args) = *t.kind() else { unreachable!() };
            all = T::Pair(Box::new(self.adt(*t, def, args, Some(g))?), Box::new(all));
            if all.size() > LARGE { return Err(self.chosen(&g.members)) }
        }
        let _ = g.defs.set(all.clone());
        Ok(all)
    }

    /// A struct with fields `A`, `B` is `(A, (B, i32))`, an enum with variants `A`, `B`, `C` is `A + (B + C)`. So an enum with
    /// only one variant is the same as a struct.
    fn adt(&self, t: Ty<'tcx>, def: ty::AdtDef<'tcx>, args: GenericArgs<'tcx>, within: Option<&Group<'tcx>>) -> Result<T, Stop<'tcx>> {
        let all: Vec<T> = def.variants().iter().map(|v| self.fields(self.variant(v, args).map_err(Stop::No)?, within)).collect::<Result<_, _>>()?;
        if !self.open(def) { return Ok(if all.iter().all(T::plain) { T::Int } else { self.black_box(t) }) }
        Ok(if def.is_struct() { all.into_iter().next().unwrap() }
            else { all.into_iter().rev().reduce(|rest, v| T::Sum(Box::new(v), Box::new(rest))).unwrap_or(T::Int) })
    }

    /// All data without pointers and without structure is `i32`: numbers, `str`, arrays of numbers, raw pointers, …
    /// `within` are the types whose definitions this one is a part of.
    fn ty(&self, t: Ty<'tcx>, within: Option<&Group<'tcx>>) -> Result<T, Stop<'tcx>> {
        Ok(match *t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never | ty::FnDef(..) | ty::FnPtr(..) | ty::RawPtr(..) => T::Int,
            ty::Pat(t, _) => self.ty(t, within)?,
            ty::Tuple(ts) => self.fields(ts.iter().collect(), within)?,
            ty::Ref(r, t, m) => T::Ref(self.region(r).map_err(Stop::No)?, m.is_mut(), Box::new(self.ty(t, within)?)),
            ty::Array(e, _) if self.is_apart(t) && self.length(t).is_some_and(|n| n <= 64) => self.fields(vec![e; self.length(t).unwrap() as usize], within)?,
            ty::Array(e, _) | ty::Slice(e) => if self.ty(e, within)?.plain() { T::Int } else { self.black_box(t) },
            ty::Adt(..) if t.is_box_global(self.tcx) => T::Box(Box::new(self.ty(t.expect_boxed_ty(), within)?)),
            ty::Closure(_, args) => self.fields(args.as_closure().upvar_tys().iter().collect(), within)?,
            ty::Adt(def, _) if def.is_phantom_data() =>
                if t.has_param() || t.has_aliases() || !self.free(t).is_empty() { self.black_box(t) } else { T::Int },
            ty::Adt(def, _) if !self.entered(t, def) => self.black_box(t),
            ty::Adt(def, args) => {
                let number = |g: &Group<'tcx>| g.members.iter().position(|u| *u == t);
                if let Some(i) = within.and_then(number) { return Ok(T::Var(i)) }
                if let Some(g) = self.group(t)? {
                    if let Some(i) = number(&g) { return Ok(T::Recur(Box::new(self.defs(&g)?), i)) }
                    if !self.open(def) { return Ok(self.black_box(t)) }
                }
                let all = self.adt(t, def, args, within)?;
                if all.size() > LARGE { return Err(Stop::Black(self.erase(t))) }
                all
            }
            ty::Param(_) | ty::Alias(..) | ty::Dynamic(..) | ty::Coroutine(..) | ty::CoroutineClosure(..) | ty::CoroutineWitness(..) | ty::Foreign(_) => self.black_box(t),
            _ => return Err(Stop::No(format!("type: other ({})", format!("{t:?}").chars().take(40).collect::<String>()))),
        })
    }

    pub fn whole(&self, t: Ty<'tcx>) -> No<T> {
        if let Some(t) = self.seen.borrow().get(&t) { return Ok(t.clone()) }
        let t = self.reveal(t);
        loop {
            match self.ty(t, None) {
                Ok(r) => { self.seen.borrow_mut().insert(t, r.clone()); return Ok(r) }
                Err(Stop::Black(b)) => { self.found.borrow_mut().black.push(b); self.seen.borrow_mut().clear(); self.groups.borrow_mut().clear() }
                Err(Stop::No(why)) => return Err(why),
            }
        }
    }
}

/// The transitive closure.
fn known(mut rows: BTreeSet<(usize, usize)>) -> BTreeSet<(usize, usize)> {
    loop {
        let more: Vec<_> = rows.iter().flat_map(|&(a, b)| rows.range((b, 0)..(b + 1, 0)).map(move |&(_, c)| (a, c))).filter(|r| !rows.contains(r)).collect();
        if more.is_empty() { return rows }
        rows.extend(more)
    }
}
