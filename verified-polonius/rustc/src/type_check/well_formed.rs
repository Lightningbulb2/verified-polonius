//! Proves that types are well-formed, without the trait system where this is possible.
//!
//! All types in the signatures of all called functions have to be well-formed, which makes this
//! the most common predicate by far. The obligations of almost all types are simple: `Sized`
//! bounds, outlives bounds, and a few trait bounds that occur again and again.

use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::sso::SsoHashSet;
use rustc_middle::mir::ConstraintCategory;
use rustc_middle::ty::{
    self, EarlyBinder, GenericArgKind, GenericArgs, Region, SizedTraitKind, Ty, TypeFlags,
    TypeVisitableExt, Upcast,
};
use rustc_span::def_id::DefId;
use smallvec::SmallVec;
use tracing::instrument;

use super::constraint_conversion::ConstraintConversion;
use super::{Locations, TypeChecker};

impl<'a, 'tcx> TypeChecker<'a, 'tcx> {
    #[instrument(skip(self), level = "debug")]
    pub(super) fn prove_well_formed(
        &mut self,
        term: ty::Term<'tcx>,
        locations: Locations,
        category: ConstraintCategory<'tcx>,
    ) {
        // The next solver does not normalize the obligations, and has its own fast paths.
        if let Some(ty) = term.as_type()
            && !self.infcx.disable_trait_solver_fast_paths()
            && !self.infcx.next_trait_solver()
        {
            let mut obligations = WfObligations {
                typeck: self,
                visited_tys: SsoHashSet::new(),
                region_outlives: SmallVec::new(),
                type_outlives: SmallVec::new(),
                num_outlives: 0,
            };
            if !ty.has_type_flags(WfObligations::UNSUPPORTED_FLAGS) && obligations.visit_ty(ty) {
                let WfObligations { region_outlives, type_outlives, .. } = obligations;
                if !region_outlives.is_empty() || !type_outlives.is_empty() {
                    ConstraintConversion::new(
                        self.infcx,
                        self.universal_regions,
                        self.region_bound_pairs,
                        self.known_type_outlives_obligations,
                        locations,
                        locations.span(self.body),
                        category,
                        self.constraints,
                    )
                    .convert_outlives(
                        // A query returns the constraints between regions first.
                        region_outlives
                            .iter()
                            .map(|outlives| (outlives.sup.into(), outlives.sub))
                            .chain(
                                type_outlives
                                    .iter()
                                    .map(|outlives| (outlives.sup.into(), outlives.sub)),
                            ),
                    );
                }
                return;
            }
        }

        self.prove_clause(ty::ClauseKind::WellFormed(term), locations, category);
    }
}

#[derive(PartialEq)]
struct Outlives<'tcx, T> {
    sup: T,
    sub: Region<'tcx>,
    /// Whether `sub` is a `'static` in the definition of a type. For the trait system this differs
    /// from a `'static` in the arguments of the type, as queries replace the latter by a variable.
    is_literal_static: bool,
}

/// Computes the obligations of a type to be well-formed, as `WfPredicates` in
/// `rustc_trait_selection::traits::wf` does, and proves them, except for outlives obligations.
///
/// The methods return `false` if they found anything that has to be left to the trait system.
struct WfObligations<'a, 'b, 'tcx> {
    typeck: &'a mut TypeChecker<'b, 'tcx>,
    visited_tys: SsoHashSet<Ty<'tcx>>,
    // Like the trait system, these two have every obligation only once, in the order in which
    // `WfPredicates` finds them.
    region_outlives: SmallVec<[Outlives<'tcx, Region<'tcx>>; 2]>,
    type_outlives: SmallVec<[Outlives<'tcx, Ty<'tcx>>; 4]>,
    /// The number of outlives obligations including duplicates.
    num_outlives: usize,
}

impl<'a, 'b, 'tcx> WfObligations<'a, 'b, 'tcx> {
    // Of all aliases, only projections are supported.
    const UNSUPPORTED_ALIASES: TypeFlags = TypeFlags::HAS_TY_FREE_ALIAS
        .union(TypeFlags::HAS_TY_OPAQUE)
        .union(TypeFlags::HAS_TY_INHERENT)
        .union(TypeFlags::HAS_CONST_ALIAS);

    const UNSUPPORTED_FLAGS: TypeFlags = Self::UNSUPPORTED_ALIASES
        .union(TypeFlags::HAS_TY_INFER)
        .union(TypeFlags::HAS_CT_INFER)
        .union(TypeFlags::HAS_PLACEHOLDER)
        .union(TypeFlags::HAS_RE_ERASED)
        .union(TypeFlags::HAS_ERROR);

    fn visit_ty(&mut self, ty: Ty<'tcx>) -> bool {
        if let ty::Bool
        | ty::Char
        | ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::Str
        | ty::Never
        | ty::Param(_)
        | ty::Foreign(_) = ty.kind()
        {
            return true;
        }

        let has_regions = ty.has_free_regions();
        if !has_regions && self.typeck.well_formed_tys.contains(&ty) {
            return true;
        }
        if !self.visited_tys.insert(ty) {
            // Either `ty` has regions, or it has outlives obligations.
            self.num_outlives += 1;
            return true;
        }

        let old_num_outlives = self.num_outlives;
        let is_well_formed = match *ty.kind() {
            ty::RawPtr(ty, _) => self.visit_ty(ty),
            ty::Ref(region, ty, _) => {
                self.add_type_outlives(ty, region, false) && self.visit_ty(ty)
            }
            ty::Slice(ty) => self.is_sized(ty) && self.visit_ty(ty),
            ty::Array(ty, len) => {
                self.is_sized(ty) && self.is_usize(len) && self.visit_ty(ty) && self.visit_const(len)
            }
            ty::Tuple(tys) => {
                tys.split_last().is_none_or(|(_, init)| init.iter().all(|&ty| self.is_sized(ty)))
                    && tys.iter().all(|ty| self.visit_ty(ty))
            }
            ty::Adt(def, args) => self.visit_clauses(def.did(), args) && self.visit_args(args),
            ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) => {
                self.visit_clauses(def_id, args) && self.visit_args(args)
            }
            // Only the clauses and the types of the upvars have to hold.
            ty::Closure(def_id, args) => {
                self.visit_clauses(def_id, args)
                    && self.visit_ty(args.as_closure().tupled_upvars_ty())
            }
            _ => false,
        };

        if is_well_formed && !has_regions && self.num_outlives == old_num_outlives {
            self.typeck.well_formed_tys.insert(ty);
        }
        is_well_formed
    }

    fn visit_args(&mut self, args: GenericArgs<'tcx>) -> bool {
        args.iter().all(|arg| match arg.kind() {
            GenericArgKind::Lifetime(_) => true,
            GenericArgKind::Type(ty) => self.visit_ty(ty),
            GenericArgKind::Const(ct) => self.visit_const(ct),
        })
    }

    fn visit_const(&mut self, ct: ty::Const<'tcx>) -> bool {
        match ct.kind() {
            ty::ConstKind::Param(_) => true,
            ty::ConstKind::Value(value) => {
                !self.typeck.tcx().features().gca() && self.visit_ty(value.ty)
            }
            _ => false,
        }
    }

    /// Visits the where-clauses of the definition of a type.
    fn visit_clauses(&mut self, def_id: DefId, args: GenericArgs<'tcx>) -> bool {
        let clauses = self.typeck.tcx().clauses_of(def_id);
        clauses.parent.is_none_or(|parent| self.visit_clauses(parent, args))
            && clauses.clauses.iter().all(|&(clause, _)| self.visit_clause(clause, args))
    }

    fn visit_clause(&mut self, clause: ty::Clause<'tcx>, args: GenericArgs<'tcx>) -> bool {
        let tcx = self.typeck.tcx();

        // The most common kinds do not need an instantiated clause.
        let kind = clause.kind();
        if kind.bound_vars().is_empty() {
            match kind.skip_binder() {
                ty::ClauseKind::Trait(clause)
                    if let ty::Param(param) = clause.self_ty().kind()
                        && clause.polarity == ty::ClausePolarity::Positive
                        && tcx.is_lang_item(clause.def_id(), LangItem::Sized) =>
                {
                    return self.is_sized(args.type_at(param.index as usize));
                }
                ty::ClauseKind::TypeOutlives(ty::OutlivesClause(ty, region)) => {
                    let ty::Param(param) = ty.kind() else { return false };
                    let ty = args.type_at(param.index as usize);
                    return match region.kind() {
                        ty::ReEarlyParam(param) => {
                            self.add_type_outlives(ty, args.region_at(param.index as usize), false)
                        }
                        ty::ReStatic => self.add_type_outlives(ty, region, true),
                        _ => false,
                    };
                }
                ty::ClauseKind::RegionOutlives(ty::OutlivesClause(sup, sub)) => {
                    let ty::ReEarlyParam(param) = sup.kind() else { return false };
                    let sup = args.region_at(param.index as usize);
                    match sub.kind() {
                        ty::ReEarlyParam(param) => {
                            self.add_region_outlives(sup, args.region_at(param.index as usize), false)
                        }
                        ty::ReStatic => self.add_region_outlives(sup, sub, true),
                        _ => return false,
                    }
                    return true;
                }
                _ => {}
            }
        }

        let clause = EarlyBinder::bind(tcx, clause).instantiate(tcx, args).skip_norm_wip();
        // `WfPredicates` normalizes all clauses. Proving a clause does the same, unless it takes
        // the fast path for `Sized` and `MetaSized`.
        if clause.has_aliases()
            && clause.as_trait_clause().is_some_and(|clause| {
                matches!(
                    tcx.as_lang_item(clause.def_id()),
                    Some(LangItem::Sized | LangItem::MetaSized)
                )
            })
        {
            return false;
        }
        self.typeck.holds_without_constraints(clause.upcast(tcx))
    }

    fn is_sized(&mut self, ty: Ty<'tcx>) -> bool {
        let tcx = self.typeck.tcx();
        let Some(ty) = self.normalize(ty) else { return false };
        ty.has_trivial_sizedness(tcx, SizedTraitKind::Sized) || {
            let sized_def_id = tcx.require_lang_item(LangItem::Sized, self.typeck.last_span);
            let trait_ref = ty::TraitRef::new(tcx, sized_def_id, [ty]);
            self.typeck.holds_without_constraints(trait_ref.upcast(tcx))
        }
    }

    fn normalize(&mut self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        if !ty.has_aliases() {
            return Some(ty);
        }
        if ty.has_type_flags(TypeFlags::HAS_BOUND_VARS) {
            return None;
        }
        self.typeck
            .normalize_without_constraints(ty)
            .filter(|ty| !ty.has_type_flags(Self::UNSUPPORTED_FLAGS))
    }

    fn is_usize(&mut self, len: ty::Const<'tcx>) -> bool {
        let tcx = self.typeck.tcx();
        let usize = tcx.types.usize;
        matches!(len.kind(), ty::ConstKind::Value(value) if value.ty == usize)
            || self
                .typeck
                .holds_without_constraints(ty::ClauseKind::ConstArgHasType(len, usize).upcast(tcx))
    }

    fn add_region_outlives(
        &mut self,
        sup: Region<'tcx>,
        sub: Region<'tcx>,
        is_literal_static: bool,
    ) {
        self.num_outlives += 1;
        let outlives = Outlives { sup, sub, is_literal_static };
        if sup != sub && !self.region_outlives.contains(&outlives) {
            self.region_outlives.push(outlives);
        }
    }

    fn add_type_outlives(
        &mut self,
        unnormalized_ty: Ty<'tcx>,
        region: Region<'tcx>,
        is_literal_static: bool,
    ) -> bool {
        let tcx = self.typeck.tcx();
        let Some(ty) = self.normalize(unnormalized_ty) else { return false };
        // Like `InferCtxt::register_type_outlives_constraint`, which sees all regions of the
        // arguments as variables, even `'static`.
        if !ty.has_type_flags(TypeFlags::HAS_FREE_LOCAL_NAMES | TypeFlags::HAS_FREE_REGIONS) {
            return true;
        }
        // A `'static` could also come from the definition of an associated type.
        if ty != unnormalized_ty && tcx.any_free_region_meets(&ty, |region| region.is_static()) {
            return false;
        }

        self.num_outlives += 1;
        let outlives = Outlives { sup: ty, sub: region, is_literal_static };
        if !self.type_outlives.contains(&outlives) {
            self.type_outlives.push(outlives);
        }
        true
    }
}
