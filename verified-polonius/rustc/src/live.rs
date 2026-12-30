//! Which lifetimes in the type of a variable matter as long as the variable may be used or dropped.
//!
//! All of them, the official facts for Polonius say. That is safe, but too strict for a function that
//! returns `impl Trait + 'a` and also takes `&self`, like `prepare_resize` in the crate `hashbrown`. The
//! type that it returns has the lifetime of `&self` as a parameter, although the value cannot borrow from
//! `self`. `ignored` finds the parameters that do not matter. Only `impl Trait` has some: nothing but the
//! bounds says what can be done with such a value. An associated type may appear in other functions of its
//! trait too.
//!
//! The default borrow checker leaves out more. It can afford to, because for it a lifetime is the same
//! everywhere in a function. The rules of Polonius forget which borrows belong to a lifetime while no
//! variable needs it, and would miss errors: rust-lang/rust#161038, #164337.

use rustc_data_structures::fx::{FxHashMap, FxIndexSet};
use rustc_hir::OpaqueTyOrigin;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::GenericArgs as Args;
use rustc_middle::ty::{
    self, AliasTyKind, ClauseKind, GenericArg, ImplTraitInTraitData, Region, Ty, TyCtxt,
    TypeSuperVisitable, TypeVisitable, TypeVisitableExt, TypeVisitor,
};

pub(crate) struct LiveRegions<'tcx> {
    tcx: TyCtxt<'tcx>,
    answers: Answers,
}

impl<'tcx> LiveRegions<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        LiveRegions { tcx, answers: Answers::default() }
    }

    /// Calls `op` for each lifetime in `value` that matters.
    pub(crate) fn for_each(
        &mut self,
        value: impl TypeVisitable<TyCtxt<'tcx>>,
        op: impl FnMut(Region<'tcx>),
    ) {
        let mut params = Params::new(self.tcx);
        params.answers = Some(&mut self.answers);
        value.visit_with(&mut params);
        params.found.iter().filter_map(|param| param.as_region()).for_each(op);
    }
}

/// `impl Trait` or an associated type like `T::Item`, of which only the bounds are known.
type Hidden<'tcx> = (DefId, Args<'tcx>);

fn hidden_type<'tcx>(ty: Ty<'tcx>) -> Option<Hidden<'tcx>> {
    let ty::Alias(_, ty::AliasTy { kind, args, .. }) = *ty.kind() else { return None };
    match kind {
        AliasTyKind::Projection { def_id } | AliasTyKind::Opaque { def_id } => Some((def_id, args)),
        AliasTyKind::Inherent { .. } | AliasTyKind::Free { .. } => None,
    }
}

/// The outermost `impl Trait` in `ty`.
pub(crate) fn impl_traits<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
    let mut found = Vec::new();
    let mut parts = ty.walk();
    while ty.has_aliases()
        && let Some(part) = parts.next()
    {
        if let Some(ty) = part.as_type()
            && hidden_type(ty).is_some_and(|(hidden, _)| parent_of(tcx, hidden).is_some())
        {
            found.push(ty);
            parts.skip_current_subtree();
        }
    }
    found
}

/// The `where` clauses of a definition.
fn clauses_of<'tcx>(tcx: TyCtxt<'tcx>, definition: DefId) -> Vec<ty::Clause<'tcx>> {
    let clauses = tcx.clauses_of(definition).instantiate_identity(tcx).clauses;
    clauses.into_iter().map(|it| it.skip_norm_wip()).collect()
}

/// The function that returns this `impl Trait`, or the type alias that it is a part of.
fn parent_of(tcx: TyCtxt<'_>, hidden: DefId) -> Option<DefId> {
    match tcx.opt_rpitit_info(hidden) {
        Some(ImplTraitInTraitData::Trait { fn_def_id, .. }) => Some(fn_def_id),
        Some(ImplTraitInTraitData::Impl { .. }) => None,
        None if tcx.def_kind(hidden) != DefKind::OpaqueTy => None,
        None => match tcx.opaque_ty_origin(hidden) {
            OpaqueTyOrigin::FnReturn { parent, .. }
            | OpaqueTyOrigin::AsyncFn { parent, .. }
            | OpaqueTyOrigin::TyAlias { parent, .. } => Some(parent),
        },
    }
}

/// The answers of `ignored` so far.
type Answers = FxHashMap<DefId, Vec<usize>>;

/// Collects the lifetimes and type parameters in a type or bound.
struct Params<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    /// Without this, nothing is ignored.
    answers: Option<&'a mut Answers>,
    /// A hidden type to leave out.
    except: Option<Hidden<'tcx>>,
    found: FxIndexSet<GenericArg<'tcx>>,
}

impl<'tcx> Params<'_, 'tcx> {
    fn new(tcx: TyCtxt<'tcx>) -> Self {
        Params { tcx, answers: None, except: None, found: FxIndexSet::default() }
    }
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Params<'_, 'tcx> {
    fn visit_region(&mut self, region: Region<'tcx>) {
        if !region.is_bound() && !region.is_static() {
            self.found.insert(region.into());
        }
    }

    fn visit_ty(&mut self, ty: Ty<'tcx>) {
        if !ty.has_free_regions() && !ty.has_param() {
            return;
        }
        if let ty::Param(_) = ty.kind() {
            self.found.insert(ty.into());
        }
        let Some(hidden) = hidden_type(ty) else { return ty.super_visit_with(self) };
        if self.except == Some(hidden) {
            return;
        }
        let ignored = match &mut self.answers {
            Some(answers) => ignored(self.tcx, hidden.0, answers),
            None => Vec::new(),
        };
        for (i, arg) in hidden.1.iter().enumerate() {
            if !ignored.contains(&i) {
                arg.visit_with(self);
            }
        }
    }
}

/// All lifetimes and type parameters in `value`.
fn params<'tcx>(
    tcx: TyCtxt<'tcx>,
    value: impl TypeVisitable<TyCtxt<'tcx>>,
) -> FxIndexSet<GenericArg<'tcx>> {
    let mut params = Params::new(tcx);
    value.visit_with(&mut params);
    params.found
}

/// The parameters of a hidden type that do not matter, by position.
fn ignored(tcx: TyCtxt<'_>, hidden: DefId, answers: &mut Answers) -> Vec<usize> {
    if let Some(answer) = answers.get(&hidden) {
        return answer.clone();
    }
    // If the bounds of a type lead back to it, nothing is ignored there.
    answers.insert(hidden, Vec::new());
    let mut answer = outside_of_bounds(tcx, hidden, answers).unwrap_or_default();
    // rustc does not let the value use a lifetime that `impl Trait` does not capture.
    if tcx.def_kind(hidden) == DefKind::OpaqueTy {
        let variances = tcx.variances_of(hidden);
        answer.extend((0..variances.len()).filter(|&i| variances[i] == ty::Bivariant));
    }
    // Lifetimes that are equal according to the `where` clauses matter together. What a closure requires of
    // its caller, rustc says with only one of them.
    if !answer.is_empty() {
        let params = ty::GenericArgs::identity_for_item(tcx, hidden);
        let mut known = Known { tcx, parent: hidden, outlives: Vec::new() };
        for clause in clauses_of(tcx, hidden) {
            if let ClauseKind::RegionOutlives(_) = clause.kind().skip_binder() {
                known.add_clause(clause);
            }
        }
        let longer: Vec<_> = params.iter().map(|it| known.may_outlive(it)).collect();
        let equal = |i: usize, j: usize| longer[i].contains(&params[j]) && longer[j].contains(&params[i]);
        let others: Vec<_> = (0..params.len()).filter(|i| !answer.contains(i)).collect();
        answer.retain(|&i| !others.iter().any(|&j| equal(i, j)));
    }
    answers.insert(hidden, answer.clone());
    answer
}

/// The parameters that do not matter because the type has to outlive a lifetime, as in `impl Trait + 'a`. One
/// that another bound mentions still matters: a method of `Trait<'b>` may return something with `'b`. Any
/// other one does not
///
/// * with `+ 'static`, because the value contains only borrows that never end;
/// * with `+ 'a`, if the function that returns the value has no reason to believe that the parameter
///   outlives `'a`. Then rustc did not let the function put it into the value.
fn outside_of_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    hidden: DefId,
    answers: &mut Answers,
) -> Option<Vec<usize>> {
    let parent = parent_of(tcx, hidden)?;
    let identity = ty::GenericArgs::identity_for_item(tcx, hidden);
    let bounds = tcx.item_bounds(hidden).skip_binder();
    let outlived = |bound: ty::Clause<'tcx>| match bound.kind().skip_binder() {
        ClauseKind::TypeOutlives(it) if hidden_type(it.0) == Some((hidden, identity)) => Some(it.1),
        _ => None,
    };
    let outlives: Vec<_> = bounds.iter().filter_map(outlived).collect();
    if outlives.is_empty() {
        return None;
    }
    // The `'x` of a `for<'x>` can be `'static`.
    let outlives_static = outlives.iter().any(|it| it.is_static() || it.is_bound());

    let mut known = Known { tcx, parent, outlives: Vec::new() };
    let declared = if let DefKind::Fn | DefKind::AssocFn = tcx.def_kind(parent) {
        known.add_function()
    } else if outlives_static {
        tcx.type_of(parent).instantiate_identity().skip_norm_wip()
    } else {
        // Any function may make a value for a type alias.
        return None;
    };
    // `impl Trait` has a parameter of its own for a lifetime, besides the one of its parent. Both are the
    // same here.
    let mut find = Find { tcx, parent, hidden, seen: FxIndexSet::default(), found: None };
    declared.visit_with(&mut find);
    let args = find.found?;

    let mut mentioned = Params::new(tcx);
    mentioned.answers = Some(answers);
    mentioned.except = Some((hidden, identity));
    for bound in bounds.iter().filter(|&it| outlived(it).is_none()) {
        bound.visit_with(&mut mentioned);
    }
    let mut mentioned = mentioned.found;
    if !outlives_static {
        mentioned.extend(outlives.iter().map(|&it| GenericArg::from(it)));
    }
    let mut may_outlive = Vec::new();
    for (param, arg) in identity.iter().zip(args) {
        if outlives.iter().any(|&it| param == it.into()) {
            may_outlive.push(known.may_outlive(arg));
        }
    }
    let matters = |arg: GenericArg<'tcx>| {
        !params(tcx, arg).contains(&arg)
            || identity.iter().zip(args).any(|it| it.1 == arg && mentioned.contains(&it.0))
            || (!outlives_static && may_outlive.iter().all(|it| it.contains(&arg)))
    };
    Some((0..args.len()).filter(|&i| !matters(args[i])).collect())
}

/// `(a, b)` if `parent` may know that its parameter `a` outlives its parameter `b`. More pairs than necessary
/// are safe.
struct Known<'tcx> {
    tcx: TyCtxt<'tcx>,
    parent: DefId,
    outlives: Vec<(GenericArg<'tcx>, GenericArg<'tcx>)>,
}

impl<'tcx> Known<'tcx> {
    fn add(&mut self, value: impl TypeVisitable<TyCtxt<'tcx>>, region: Region<'tcx>) {
        self.outlives.extend(params(self.tcx, value).into_iter().map(|it| (it, region.into())));
    }

    /// What does a function know? Its `where` clauses, and that its signature makes sense. Returns the type of
    /// its result.
    fn add_function(&mut self) -> Ty<'tcx> {
        let Known { tcx, parent: function, .. } = *self;
        for clause in clauses_of(tcx, function) {
            self.add_clause(clause);
        }
        let signature = tcx.fn_sig(function).instantiate_identity().skip_norm_wip();
        let signature = tcx.liberate_late_bound_regions(function, signature);
        signature.inputs_and_output.iter().for_each(|ty| self.add_type(ty));
        if let Some(outer) = tcx.opt_parent(function)
            && let DefKind::Impl { of_trait } = tcx.def_kind(outer)
        {
            self.add_type(tcx.type_of(outer).instantiate_identity().skip_norm_wip());
            if of_trait {
                let of = tcx.impl_trait_ref(outer).instantiate_identity().skip_norm_wip();
                of.args.types().for_each(|ty| self.add_type(ty));
            }
        }
        signature.output()
    }

    /// Anything in `value` may outlive anything else in it.
    fn add_all(&mut self, value: impl TypeVisitable<TyCtxt<'tcx>>) {
        let params = params(self.tcx, value);
        self.outlives.extend(params.iter().flat_map(|&a| params.iter().map(move |&b| (a, b))));
    }

    fn add_clause(&mut self, clause: ty::Clause<'tcx>) {
        match clause.kind().skip_binder() {
            ClauseKind::RegionOutlives(it) => self.add(it.0, it.1),
            ClauseKind::TypeOutlives(it) => self.add(it.0, it.1),
            _ => self.add_all(clause),
        }
    }

    /// What is known because `ty` appears in a signature: in `&'a T`, `T` outlives `'a`.
    fn add_type(&mut self, ty: Ty<'tcx>) {
        match *ty.kind() {
            ty::Ref(region, inner, _) => {
                self.add(inner, region);
                self.add_type(inner);
            }
            ty::Adt(adt, args) if !self.needs_outlives(adt.did()) => {
                args.types().for_each(|ty| self.add_type(ty))
            }
            ty::Tuple(types) => types.iter().for_each(|ty| self.add_type(ty)),
            ty::Slice(inner) | ty::Array(inner, _) | ty::RawPtr(inner, _) => self.add_type(inner),
            _ => match hidden_type(ty) {
                // Another `impl Trait` of the same function says nothing new.
                Some((hidden, _)) if parent_of(self.tcx, hidden) == Some(self.parent) => {}
                _ => self.add_all(ty),
            },
        }
    }

    fn needs_outlives(&self, adt: DefId) -> bool {
        clauses_of(self.tcx, adt).iter().any(|clause| {
            let kind = clause.kind().skip_binder();
            matches!(kind, ClauseKind::RegionOutlives(_) | ClauseKind::TypeOutlives(_))
        })
    }

    /// All that may outlive `region`, itself included.
    fn may_outlive(&self, region: GenericArg<'tcx>) -> FxIndexSet<GenericArg<'tcx>> {
        let mut found = FxIndexSet::from_iter([region]);
        let mut next = 0;
        while let Some(&b) = found.get_index(next) {
            found.extend(self.outlives.iter().filter(|it| it.1 == b).map(|it| it.0));
            next += 1;
        }
        found
    }
}

/// Finds what `parent` gives to a hidden type for its parameters. The type is in its declaration, or in the
/// bounds of another one there, as in `impl Iterator<Item = impl Copy>`.
struct Find<'tcx> {
    tcx: TyCtxt<'tcx>,
    parent: DefId,
    hidden: DefId,
    seen: FxIndexSet<DefId>,
    found: Option<Args<'tcx>>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Find<'tcx> {
    fn visit_ty(&mut self, ty: Ty<'tcx>) {
        if let Some((hidden, args)) = hidden_type(ty) {
            if hidden == self.hidden {
                self.found = Some(args);
                return;
            }
            if parent_of(self.tcx, hidden) == Some(self.parent) && self.seen.insert(hidden) {
                for bound in self.tcx.item_bounds(hidden).iter_instantiated(self.tcx, args) {
                    bound.skip_norm_wip().visit_with(self);
                }
            }
        }
        ty.super_visit_with(self);
    }
}
