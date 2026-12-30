/-
# Own lifetimes for parameters

If a function has no error with the facts as rustc makes them (`Fn.splitFacts`), then it has none with the simpler ones
(`Fn.facts`). This holds for both rule sets, and for relations between lifetimes that are not declared.
-/
import Safety.Rules
import Safety.Names

namespace Safety
open VP VP.Spec

/-! ## One lifetime for several -/

/-- At point `p`, everything in lifetime `a` also gets to `b`. -/
inductive Link (R : VP.Facts) (p : Nat) : Region → Region → Prop
  | refl (a : Region) : Link R p a a
  | step {a b c : Region} : SubsetBase R a b p → Link R p b c → Link R p a c

/-- The facts `R` say the same as `M`, but for a lifetime of the signature they can have several, which are equal at all
points where something happens. `σ` gives for each lifetime of `R` the one of `M`. -/
structure Splits (R M : VP.Facts) (dR dM : VP.Directions) (σ : Region → Region) : Prop where
  edge : ∀ {p q}, M.cfg_edge.Has p q ↔ R.cfg_edge.Has p q
  killed : ∀ {l p}, M.loan_killed_at.Has l p ↔ R.loan_killed_at.Has l p
  invalidated : ∀ {p l}, M.loan_invalidated_at.Has p l ↔ R.loan_invalidated_at.Has p l
  used : ∀ {x p}, M.var_used_at.Has x p → R.var_used_at.Has x p
  defined : ∀ {x p}, M.var_defined_at.Has x p ↔ R.var_defined_at.Has x p
  type : ∀ {x a}, M.use_of_var_derefs_origin.Has x a → ∃ a', σ a' = a ∧ R.use_of_var_derefs_origin.Has x a'
  issued : ∀ {a l p}, M.loan_issued_at.Has a l p → ∃ a', σ a' = a ∧ R.loan_issued_at.Has a' l p
  subset : ∀ {a b p}, SubsetBase M a b p → ∃ a' b', σ a' = a ∧ σ b' = b ∧ SubsetBase R a' b' p
  declared : ∀ {a b}, R.known_placeholder_subset.Has a b → M.known_placeholder_subset.Has (σ a) (σ b)
  signature : ∀ {a}, M.universal_region.Has a → ∃ a', σ a' = a ∧ R.universal_region.Has a'
  signature' : ∀ {a}, R.universal_region.Has a → M.universal_region.Has (σ a)
  equal : ∀ {a b}, σ a = σ b → a = b ∨ M.universal_region.Has (σ a) ∧
    ∀ p, (∃ c l, M.loan_issued_at.Has c l p) ∨ (∃ c d, SubsetBase M c d p) → Link R p a b
  forward : ∀ {a}, dR.forward_only.Has a → M.universal_region.Has (σ a) ∨ dM.forward_only.Has (σ a)
  backward : ∀ {a}, dR.backward_only.Has a → M.universal_region.Has (σ a) ∨ dM.backward_only.Has (σ a)

theorem Link.subset {R : VP.Facts} {p : Nat} {a b : Region} (h : Link R p a b) : a = b ∨ Subset R a b p := by
  induction h with
  | refl => exact .inl rfl
  | step h _ ih => exact ih.elim (fun e => e ▸ .inr (.base h)) fun ih => .inr (.trans (.base h) ih)

theorem Link.reaches {R : VP.Facts} {d : VP.Directions} {l p : Nat} {a b : Region} (h : Link R p a b)
    (ha : Alpha.Reaches R d l a p) : Alpha.Reaches R d l b p := by
  induction h with
  | refl => exact ha
  | step h _ ih => exact ih (.subset ha h)

namespace Splits
variable {R M : VP.Facts} {dR dM : VP.Directions} {σ : Region → Region} (S : Splits R M dR dM σ)
include S

/-- `a'` stands for `a`: if `a` is in the signature, `a'` is, too. -/
def _root_.Safety.Stands (R M : VP.Facts) (σ : Region → Region) (a' a : Region) : Prop :=
  σ a' = a ∧ (M.universal_region.Has a → R.universal_region.Has a')

theorem link {p : Nat} (hp : (∃ c l, M.loan_issued_at.Has c l p) ∨ (∃ c d, SubsetBase M c d p)) {a b : Region}
    (h : σ a = σ b) : Link R p a b :=
  (S.equal h).elim (fun e => e ▸ .refl a) fun h => h.2 p hp

/-- From any lifetime for `a` to one that stands for it. -/
theorem stands {p : Nat} (hp : (∃ c l, M.loan_issued_at.Has c l p) ∨ (∃ c d, SubsetBase M c d p)) (b : Region) :
    ∃ b', Stands R M σ b' (σ b) ∧ Link R p b b' := by
  by_cases h : M.universal_region.Has (σ b)
  · obtain ⟨b', hb, hu⟩ := S.signature h
    exact ⟨b', ⟨hb, fun _ => hu⟩, S.link hp hb.symm⟩
  · exact ⟨b, ⟨rfl, fun h' => (h h').elim⟩, .refl b⟩

theorem var_live {x p : Nat} (h : VarLiveOnEntry M x p) : VarLiveOnEntry R x p := by
  induction h with
  | base h => exact .base (S.used h)
  | step _ h hd ih => exact .step ih (S.edge.1 h) fun h => hd (S.defined.2 h)

theorem node {p : Nat} (h : CfgNode M p) : CfgNode R p := h.imp fun _ => Or.imp S.edge.1 S.edge.1

variable (noDrops : ∀ x a, ¬ M.drop_of_var_derefs_origin.Has x a)
include noDrops

theorem live {a a' : Region} {p : Nat} (hp : CfgNode M p) (ha : Stands R M σ a' a) (h : OriginLiveOnEntry M a p) :
    OriginLiveOnEntry R a' p := by
  by_cases hu : M.universal_region.Has a
  · exact .inr (.inr ⟨ha.2 hu, S.node hp⟩)
  rcases h with ⟨x, _, h⟩ | ⟨x, hx, h⟩ | ⟨h, _⟩
  · exact (noDrops _ _ h).elim
  · obtain ⟨b, hb, h⟩ := S.type h
    rcases S.equal (ha.1.trans hb.symm) with rfl | ⟨h', _⟩
    · exact .inr (.inl ⟨x, S.var_live hx, h⟩)
    · exact (hu (ha.1 ▸ h')).elim
  · exact (hu h).elim

theorem subset_step {a b a' : Region} {p : Nat} (h : Subset M a b p) (ha : Stands R M σ a' a) :
    ∃ b', Stands R M σ b' b ∧ (a' = b' ∨ Subset R a' b' p) := by
  induction h generalizing a' with
  | @base a b p h =>
    obtain ⟨c, d, hc, rfl, h'⟩ := S.subset h
    have hp : (∃ c l, M.loan_issued_at.Has c l p) ∨ (∃ c d, SubsetBase M c d p) := .inr ⟨_, _, h⟩
    obtain ⟨b', hb, h₂⟩ := S.stands hp d
    refine ⟨b', hb, .inr ?_⟩
    have h₂ : Subset R c b' p := h₂.subset.elim (fun e => e ▸ .base h') (.trans (.base h'))
    exact (S.link hp (ha.1.trans hc.symm)).subset.elim (fun e => e ▸ h₂) (.trans · h₂)
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨b', hb, h₁⟩ := ih₁ ha
    obtain ⟨c', hc, h₂⟩ := ih₂ hb
    refine ⟨c', hc, ?_⟩
    rcases h₁ with rfl | h₁
    · exact h₂
    · exact .inr (h₂.elim (fun e => e ▸ h₁) (.trans h₁))
  | step _ he la lb ih =>
    obtain ⟨b', hb, h⟩ := ih ha
    have hp : CfgNode M _ := ⟨_, .inr he⟩
    exact ⟨b', hb, h.imp_right fun h => .step h (S.edge.1 he) (S.live noDrops hp ha la) (S.live noDrops hp hb lb)⟩

theorem contains {a : Region} {l p : Nat} (h : OriginContainsLoanOnEntry M a l p) :
    ∃ a', Stands R M σ a' a ∧ OriginContainsLoanOnEntry R a' l p := by
  induction h with
  | base h =>
    obtain ⟨b, rfl, h'⟩ := S.issued h
    obtain ⟨a', ha, h₂⟩ := S.stands (.inl ⟨_, _, h⟩) b
    exact ⟨a', ha, h₂.subset.elim (fun e => e ▸ .base h') (.subset (.base h'))⟩
  | subset _ hs ih =>
    obtain ⟨a', ha, h⟩ := ih
    obtain ⟨b', hb, hs⟩ := S.subset_step noDrops hs ha
    exact ⟨b', hb, hs.elim (fun e => e ▸ h) (.subset h)⟩
  | step _ hk he hl ih =>
    obtain ⟨a', ha, h⟩ := ih
    exact ⟨a', ha, .step h (fun h => hk (S.killed.2 h)) (S.edge.1 he) (S.live noDrops ⟨_, .inr he⟩ ha hl)⟩

theorem reaches {a : Region} {l p : Nat} (h : Alpha.Reaches M dM l a p) :
    ∃ a', Stands R M σ a' a ∧ Alpha.Reaches R dR l a' p := by
  induction h with
  | issue h =>
    obtain ⟨b, rfl, h'⟩ := S.issued h
    obtain ⟨a', ha, h₂⟩ := S.stands (.inl ⟨_, _, h⟩) b
    exact ⟨a', ha, h₂.reaches (.issue h')⟩
  | subset _ hs ih =>
    obtain ⟨a', ha, h⟩ := ih
    obtain ⟨c, d, hc, rfl, h'⟩ := S.subset hs
    obtain ⟨b', hb, h₂⟩ := S.stands (.inr ⟨_, _, hs⟩) d
    exact ⟨b', hb, h₂.reaches (.subset ((S.link (.inr ⟨_, _, hs⟩) (ha.1.trans hc.symm)).reaches h) h')⟩
  | forward _ he hl hd ih =>
    obtain ⟨a', ha, h⟩ := ih
    refine ⟨a', ha, .forward h (S.edge.1 he) (S.live noDrops ⟨_, .inr he⟩ ha hl) fun h => ha.2 ?_⟩
    have := S.backward h
    rw [ha.1] at this
    exact this.elim id hd
  | backward _ he hl hd hu ih =>
    obtain ⟨a', ha, h⟩ := ih
    refine ⟨a', ha, .backward h (S.edge.1 he) (S.live noDrops ⟨_, .inr he⟩ ha hl) (fun h => ?_) fun h => ?_⟩
    · have := S.forward h
      rw [ha.1] at this
      exact this.elim hu hd
    · exact hu (ha.1 ▸ S.signature' h)

theorem alpha_live {l p : Nat} (hp : CfgNode M p) (h : Alpha.Live M dM l p) : Alpha.Live R dR l p := by
  obtain ⟨a, h, hl⟩ := h
  obtain ⟨a', ha, h⟩ := S.reaches noDrops h
  exact ⟨a', h, S.live noDrops hp ha hl⟩

theorem in_scope {l p : Nat} (h : Alpha.InScope M dM l p) : Alpha.InScope R dR l p := by
  induction h with
  | issue h hk he hl =>
    obtain ⟨a', _, h⟩ := S.issued h
    exact .issue h (fun h => hk (S.killed.2 h)) (S.edge.1 he) (S.alpha_live noDrops ⟨_, .inr he⟩ hl)
  | step _ hk he hl ih =>
    exact .step ih (fun h => hk (S.killed.2 h)) (S.edge.1 he) (S.alpha_live noDrops ⟨_, .inr he⟩ hl)

/-- An error that both rule sets have in common stays one. -/
theorem error (nodes : ∀ p l, M.loan_invalidated_at.Has p l → CfgNode M p) {l p : Nat}
    (h : Alpha.BothError M dM l p) : Alpha.BothError R dR l p := by
  obtain ⟨⟨hi, a, h, hl⟩, _, hs⟩ := h
  obtain ⟨a', ha, h⟩ := S.contains noDrops h
  exact ⟨⟨S.invalidated.1 hi, a', h, S.live noDrops (nodes _ _ hi) ha hl⟩, S.invalidated.1 hi, S.in_scope noDrops hs⟩

omit noDrops in
theorem known {a b : Region} (h : KnownPlaceholderSubset R a b) : KnownPlaceholderSubset M (σ a) (σ b) := by
  induction h with
  | base h => exact .base (S.declared h)
  | step _ h ih => exact .step ih (S.declared h)

/-- So does an undeclared relation. -/
theorem undeclared {a b p : Nat} (h : SubsetError M a b p) : ∃ a' b', SubsetError R a' b' p := by
  obtain ⟨hs, ha, hb, hk, ne⟩ := h
  obtain ⟨a', rfl, ha'⟩ := S.signature ha
  obtain ⟨b', hb', hr⟩ := S.subset_step noDrops hs ⟨rfl, fun _ => ha'⟩
  have ne' : a' ≠ b' := fun e => ne (e ▸ hb'.1)
  refine ⟨a', b', hr.resolve_left ne', ha', hb'.2 hb, fun hd => hk ?_, ne'⟩
  exact hb'.1 ▸ S.known hd

end Splits

/-! ## The function with other lifetimes -/

def Loan.map (σ : Region → Region) (L : Loan) : Loan := { L with region := σ L.region }

/-- `P` has the lifetime `σ r` where `P'` has `r`. -/
structure Maps (P P' : Program) (σ : Region → Region) : Prop where
  ty : ∀ x, P.ty x = (P'.ty x).map σ
  code : ∀ n, P.code n = (P'.code n).map (Instr.map σ)
  sigs : P.sigs = P'.sigs
  zero : σ 0 = 0

section maps
variable {P P' : Program} {σ : Region → Region} (h : Maps P P' σ)

section
include h

theorem Place.ty_maps (p : Place) : p.ty P = (p.ty P').map (Ty.map σ) := by simp only [Place.ty, h.ty, Ty.map_at]
theorem Place.owned_maps (p : Place) : p.owned P = p.owned P' := by simp only [Place.owned, h.ty, Ty.map_owned]
theorem Place.mutable_maps (p : Place) : p.mutable P = p.mutable P' := by simp only [Place.mutable, h.ty, Ty.map_mutable]

theorem Operand.ty_maps (o : Operand) : o.ty P = (o.ty P').map (Ty.map σ) := by
  cases o with
  | const n => rfl
  | copy p =>
    simp only [Operand.ty, Place.ty_maps h]
    cases p.ty P' with
    | none => rfl
    | some t => simp only [Option.map_some, Option.filter_some, Ty.map_isCopy]; split <;> rfl
  | move p => simp only [Operand.ty, Place.ty_maps h, Place.owned_maps h]; split <;> rfl

theorem Expr.ty_maps (e : Expr) : (e.map σ).ty P = (e.ty P').map (Ty.map σ) := by
  induction e with
  | op o => exact o.ty_maps h
  | pair a b iha ihb =>
    simp only [Expr.map, Expr.ty, iha, ihb]
    cases a.ty P' <;> cases b.ty P' <;> rfl
  | left a t ih | right t a ih =>
    simp only [Expr.map, Expr.ty, ih]
    cases a.ty P' <;> rfl

theorem Rvalue.ty_maps (e : Rvalue) : (e.map σ).ty P = (e.ty P').map (Ty.map σ) := by
  cases e with
  | make e =>
    cases e with
    | op o =>
      cases o with
      | move p =>
        simp only [Rvalue.map, Expr.map, Rvalue.ty, Place.ty_maps h, Place.mutable_maps h]; split <;> rfl
      | const n => exact Expr.ty_maps h (.op (.const n))
      | copy p => exact Expr.ty_maps h (.op (.copy p))
    | pair a b => exact Expr.ty_maps h (.pair a b)
    | left a t => exact Expr.ty_maps h (.left a t)
    | right t a => exact Expr.ty_maps h (.right t a)
  | ref r m p =>
    cases m <;> simp only [Rvalue.map, Rvalue.ty, Place.ty_maps h, Place.mutable_maps h]
    · cases p.ty P' <;> rfl
    · split
      · cases p.ty P' <;> rfl
      · rfl
  | box o =>
    simp only [Rvalue.map, Rvalue.ty, Operand.ty_maps h]
    cases o.ty P' <;> rfl
  | compute e two =>
    simp only [Rvalue.map, Rvalue.ty, Expr.ty_maps h]
    cases e.ty P' <;> cases two <;> rfl
  | tag p values =>
    simp only [Rvalue.map, Rvalue.ty, Place.ty_maps h]
    rcases p.ty P' with _ | t
    · rfl
    · simp only [Option.map_some, Option.any_some, ← Ty.map_unfold, Ty.map_hasVariants]; split <;> rfl
  | input => rfl

end

theorem Expr.places_map (e : Expr) : (e.map σ).places = e.places := by
  induction e <;> simp_all [Expr.map, Expr.places]

theorem Expr.accesses_map (e : Expr) : (e.map σ).accesses = e.accesses := by
  induction e <;> simp_all [Expr.map, Expr.accesses]

theorem Instr.places_map (c : Instr) : (c.map σ).places = c.places := by
  cases c with
  | assign p e n => cases e <;> simp only [Instr.map, Rvalue.map, Instr.places, Rvalue.places, Expr.places_map]
  | _ => rfl

theorem Instr.defs_map (c : Instr) : (c.map σ).defs = c.defs := by cases c <;> rfl
theorem Instr.succs_map (c : Instr) : (c.map σ).succs = c.succs := by cases c <;> rfl
theorem Instr.kills_map (c : Instr) : (c.map σ).kills = c.kills := by cases c <;> rfl

theorem Instr.accesses_map (c : Instr) : (c.map σ).accesses = c.accesses := by
  cases c with
  | assign p e n =>
    cases e <;> simp only [Instr.map, Rvalue.map, Instr.accesses, Rvalue.accesses, Rvalue.writeDepth, Expr.accesses_map]
  | _ => rfl

include h

/-- If the lifetimes of the signature stay such, plain places stay plain. -/
theorem Place.plain_maps {u : Nat} (small : ∀ r < u, σ r < u) {p : Place} (hp : p.plain P' u = true) :
    p.plain P u = true := by
  simp only [Place.plain, Place.owned_maps h, Place.ty_maps h, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hp ⊢
  obtain ⟨hp, t, ht, hr⟩ := hp
  refine ⟨hp, t.map σ, by rw [ht]; rfl, fun r h => ?_⟩
  rw [Ty.map_regions, List.mem_map] at h
  obtain ⟨r, h, rfl⟩ := h
  exact small r (hr r h)

theorem Instr.needs_maps {u : Nat} (small : ∀ r < u, σ r < u) {c : Instr} {x : Var} (hx : x ∈ (c.map σ).needs P u) :
    x ∈ c.needs P' u := by
  simp only [Instr.needs, Instr.places_map, List.mem_map, List.mem_filter] at hx ⊢
  obtain ⟨p, ⟨hp, hn⟩, rfl⟩ := hx
  refine ⟨p, ⟨hp, ?_⟩, rfl⟩
  cases h' : p.plain P' u with
  | false => rfl
  | true => rw [p.plain_maps h small h'] at hn; cases hn

theorem Access.conflicts_maps (a : Access) (L : Loan) : a.conflicts P (L.map σ) = a.conflicts P' L := by
  have hd : ∀ π, a.depth.reaches ((a.place.ty P).getD .int) π = a.depth.reaches ((a.place.ty P').getD .int) π := by
    intro π
    rw [Place.ty_maps h]
    cases a.depth with
    | drop =>
      cases a.place.ty P' with
      | none => rfl
      | some t => exact Ty.map_owned ..
    | _ => rfl
  simp only [Access.conflicts, Loan.map, hd]

theorem Instr.invalidates_maps (c : Instr) (L : Loan) :
    (c.map σ).invalidates P (L.map σ) = c.invalidates P' L := by
  have : (c.map σ).accesses.any (·.conflicts P (L.map σ)) = c.accesses.any (·.conflicts P' L) := by
    rw [Instr.accesses_map]
    exact congrArg (List.any _) (funext fun a => a.conflicts_maps h L)
  cases c <;> exact congrArg (· || _) this

theorem Sig.subsets_maps (g : Sig) (d : Var) (ρ : List Region) (args : List Operand) :
    g.subsets P d (ρ.map σ) args = (g.subsets P' d ρ args).map fun (a, b) => (σ a, σ b) := by
  have hi : ∀ u, inst (ρ.map σ) u = σ (inst ρ u) := by
    intro u
    simp only [inst, List.getElem?_map]
    cases ρ[u]? with
    | none => exact h.zero.symm
    | some r => rfl
  have ht : ∀ t : Ty, t.map (inst (ρ.map σ)) = (t.map (inst ρ)).map σ := by
    intro t
    rw [Ty.map_map]
    exact congrArg (t.map ·) (funext hi)
  simp only [Sig.subsets, List.map_append, List.map_flatMap, List.map_map, h.ty, ht, Ty.map_sub]
  refine congr (congrArg HAppend.hAppend (congr (congrArg HAppend.hAppend ?_) rfl)) ?_
  · refine congrArg (List.flatMap · _) (funext fun (o, t) => ?_)
    simp only [Operand.ty_maps h]
    cases o.ty P' with
    | none => rfl
    | some s => exact Ty.map_sub ..
  · exact congrArg (List.map · _) (funext fun (a, b) => by simp only [Function.comp, hi])

theorem Instr.subsets_maps (c : Instr) :
    (c.map σ).subsets P = (c.subsets P').map fun (a, b) => (σ a, σ b) := by
  cases c with
  | assign p e n =>
    have goal : ∀ t, (e.map σ).goal t = e.goal t := fun t => by
      cases e with
      | make e => cases e <;> rfl
      | _ => rfl
    have h₁ : (match (e.map σ).ty P, p.ty P with
        | some s, some t => s.sub false ((e.map σ).goal t)
        | _, _ => []) = (match e.ty P', p.ty P' with
        | some s, some t => s.sub false (e.goal t)
        | _, _ => []).map fun (a, b) => (σ a, σ b) := by
      rw [Rvalue.ty_maps h, Place.ty_maps h]
      cases e.ty P' <;> cases p.ty P' <;> first
        | rfl
        | (simp only [Option.map_some, goal, Rvalue.map_goal]; exact Ty.map_sub ..)
    simp only [Instr.map, Instr.subsets]
    rw [List.map_append]
    refine congr (congrArg HAppend.hAppend h₁) ?_
    cases e <;> first | rfl | (simp only [Rvalue.map, h.ty, Ty.map_reborrow])
  | call d f ρ args n u =>
    simp only [Instr.map, Instr.subsets, h.sigs]
    cases P'.sigs f with
    | none => rfl
    | some g => exact g.subsets_maps h d ρ args
  | _ => rfl

theorem loan_maps (n : Node) : P.loan n = (P'.loan n).map (Loan.map σ) := by
  simp only [Program.loan, h.code]
  rcases P'.code n with _ | c
  · rfl
  · cases c with
    | assign p e m =>
      cases e <;> try rfl
      simp only [Option.map_some, Instr.map, Rvalue.map, Place.mutable_maps h]
      split <;> rfl
    | _ => rfl

end maps

/-! ## The tables -/

open VP.Sanity

section tables
variable {K : Crate} {F : Fn} {σ : Region → Region}

theorem Fn.vars_map : (F.map σ).vars = F.vars.map (Ty.map σ) := by simp [Fn.vars, Fn.map]

theorem Fn.maps (zero : σ 0 = 0) : Maps ((F.map σ).program K) (F.program K) σ where
  ty x := by
    simp only [Fn.program, Fn.vars_map, List.getElem?_map]
    cases F.vars[x]? <;> rfl
  code n := by simp only [Fn.program, Fn.map, List.getElem?_map]
  sigs := rfl
  zero := zero

theorem Fn.nodes_map : (F.map σ).nodes = F.nodes.map fun (n, i) => (n, i.map σ) := by
  simp only [Fn.nodes, Fn.map, List.zipIdx_map, List.map_map]
  exact congrArg (List.map · _) (funext fun (_, _) => rfl)

theorem Fn.loans_map (zero : σ 0 = 0) : (F.map σ).loans K = (F.loans K).map fun (n, l) => (n, l.map σ) := by
  simp only [Fn.loans, Fn.nodes_map, List.filterMap_map, List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun (n, i) => ?_)
  simp only [Function.comp, loan_maps (Fn.maps (K := K) (F := F) zero)]
  cases (F.program K).loan n <;> rfl

namespace Rows

theorem cfgEdge_map : cfgEdge (F.map σ) = cfgEdge F := by
  simp only [cfgEdge, Fn.nodes_map, List.flatMap_map, Instr.succs_map]

theorem varAt_map (f : Instr → List Var) (h : ∀ c : Instr, f (c.map σ) = f c) : varAt (F.map σ) f = varAt F f := by
  simp only [varAt, Fn.nodes_map, List.flatMap_map, h]

theorem loanKilledAt_map (zero : σ 0 = 0) : loanKilledAt K (F.map σ) = loanKilledAt K F := by
  simp only [loanKilledAt, Fn.nodes_map, Fn.loans_map zero, List.flatMap_map, List.filter_map, List.map_map,
    Instr.kills_map]
  rfl

theorem loanInvalidatedAt_map (zero : σ 0 = 0) : loanInvalidatedAt K (F.map σ) = loanInvalidatedAt K F := by
  simp only [loanInvalidatedAt, Fn.nodes_map, Fn.loans_map zero, List.flatMap_map, List.filter_map, List.map_map,
    Function.comp_def, Instr.invalidates_maps (Fn.maps (K := K) (F := F) zero)]

theorem subsetBase_map (zero : σ 0 = 0) :
    subsetBase K (F.map σ) = (subsetBase K F).map fun (a, b, p) => (σ a, σ b, p) := by
  simp only [subsetBase, Fn.nodes_map, List.flatMap_map, List.map_flatMap, List.map_map,
    Instr.subsets_maps (Fn.maps (K := K) (F := F) zero)]
  rfl

theorem loanIssuedAt_map (zero : σ 0 = 0) :
    loanIssuedAt K (F.map σ) = (loanIssuedAt K F).map fun (a, l, p) => (σ a, l, p) := by
  simp only [loanIssuedAt, Fn.loans_map zero, List.map_map]
  rfl

theorem useOfVarDerefsOrigin_map :
    useOfVarDerefsOrigin (F.map σ) = (useOfVarDerefsOrigin F).map fun (x, a) => (x, σ a) := by
  simp only [useOfVarDerefsOrigin, Fn.vars_map, List.zipIdx_map, List.flatMap_map, List.map_flatMap, List.map_map,
    Prod.map, Ty.map_regions]
  rfl

end Rows

theorem has_type (H : Ranges K F) {x a : Nat} :
    (F.facts K).use_of_var_derefs_origin.Has x a ↔ (x, a) ∈ Rows.useOfVarDerefsOrigin F := by
  refine tab2_has (by decide) ?_
  simp only [Rows.useOfVarDerefsOrigin, List.mem_flatMap, List.mem_map, Prod.exists,
    forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq]
  rintro _ _ t x ht r hr rfl rfl
  have ht := List.mem_zipIdx_iff_getElem?.1 ht
  refine ⟨Nat.lt_trans (List.getElem?_eq_some_iff.1 ht).1 H.vars, H.region _ ?_⟩
  simp only [Fn.regions, List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inr ⟨t, List.mem_of_getElem? ht, hr⟩))

theorem has_forward (H : Ranges K F) {r : Region} : F.directions.forward_only.Has r ↔
    r ∈ F.vars.flatMap Ty.regions ∧ r ∉ F.vars.flatMap Ty.mutRegions := by
  refine (tab1_has (by decide) fun a h => H.region _ ?_).trans (by simp [List.mem_filter])
  simp only [Fn.regions, List.mem_append]
  exact .inl (.inl (.inr (List.mem_filter.1 h).1))

end tables

/-! ## Both together -/

theorem declaredAs_eq (own : List (Region × Region)) (r : Region) :
    declaredAs own r = r ∨ (r, declaredAs own r) ∈ own := by
  simp only [declaredAs]
  cases h : own.lookup r with
  | none => exact .inl rfl
  | some b =>
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 h
    exact .inr (by simp)

theorem Fn.split {K : Crate} {F : Fn} {own : List (Region × Region)} (split : F.splits K own = true)
    (valid : (F.map (declaredAs own)).valid K = true) :
    Splits (F.splitFacts K own) ((F.map (declaredAs own)).facts K) F.directions (F.map (declaredAs own)).directions
      (declaredAs own) := by
  simp only [Fn.splits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall] at split
  simp only [Fn.valid, Bool.and_eq_true] at valid
  obtain ⟨hF, new⟩ := split
  have H := Fn.inRange.ranges hF
  have HM := Fn.inRange.ranges valid.1.2
  -- a lifetime of the signature stays as it is
  have keeps : ∀ {r}, r < F.sig.lifetimes → declaredAs own r = r := fun {r} hr =>
    (declaredAs_eq own r).resolve_right fun h => by have := new _ _ h; omega
  have zero : declaredAs own 0 = 0 := (declaredAs_eq own 0).elim id fun h => by have := new _ _ h; omega
  have all_points : ∀ {a b p}, (a, b) ∈ own ∨ (b, a) ∈ own → p < 2 * F.code.length →
      SubsetBase (F.splitFacts K own) a b p := by
    intro a b p h hp
    refine .inr ⟨(tab2_has (by decide) ?_).2 ?_, hp⟩
    · simp only [List.mem_append, List.mem_map, Prod.exists]
      rintro ⟨a, b⟩ (h | ⟨b, a, h, rfl, rfl⟩) <;> have := new _ _ h <;> constructor <;> simp only <;> omega
    · simp only [List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq]
      exact h.imp_right fun h => ⟨_, _, h, rfl, rfl⟩
  have base : ∀ {a b p}, SubsetBase ((F.map (declaredAs own)).facts K) a b p →
      (a, b, p) ∈ Rows.subsetBase K (F.map (declaredAs own)) := by
    rintro a b p (h | ⟨h, _⟩)
    · exact (has_subset HM).1 h
    · simpa using (tab2_has (rows := []) (by decide) (by simp)).1 h
  have equal : ∀ {a b}, declaredAs own a = declaredAs own b → a = b ∨ declaredAs own a < F.sig.lifetimes ∧
      ∀ p, p < 2 * F.code.length → Link (F.splitFacts K own) p a b := by
    intro a b h
    rcases declaredAs_eq own a with ha | ha <;> rcases declaredAs_eq own b with hb | hb
    · exact .inl (by rw [← ha, h, hb])
    · refine .inr ⟨h ▸ (new _ _ hb).1.1, fun p hp => .step (all_points (.inr ?_) hp) (.refl b)⟩
      rwa [← h, ha] at hb
    · refine .inr ⟨(new _ _ ha).1.1, fun p hp => .step (all_points (.inl ?_) hp) (.refl b)⟩
      rwa [h, hb] at ha
    · refine .inr ⟨(new _ _ ha).1.1, fun p hp => .step (all_points (.inl ha) hp) (.step (all_points (.inr ?_) hp) (.refl b))⟩
      rwa [h]
  have used : ∀ f : Instr → List Var, (∀ c : Instr, f (c.map (declaredAs own)) = f c) →
      tab2 (Rows.varAt (F.map (declaredAs own)) f) = tab2 (Rows.varAt F f) := fun f h => by rw [Rows.varAt_map f h]
  constructor
  case edge => intro p q; rw [has_edge HM, Rows.cfgEdge_map]; exact (has_edge H).symm
  case killed => intro l p; rw [has_killed HM, Rows.loanKilledAt_map zero]; exact (has_killed H).symm
  case invalidated => intro p l; rw [has_invalidated HM, Rows.loanInvalidatedAt_map zero]; exact (has_invalidated H).symm
  case used =>
    intro x p hx
    obtain ⟨n, c, hc, hx, rfl⟩ := (has_var HM fun _ _ h => .inl (Instr.uses_of_needs h)).1 hx
    simp only [Fn.map, List.getElem?_map, Option.map_eq_some_iff] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    exact (has_var H fun _ _ h => .inl (Instr.uses_of_needs h)).2
      ⟨n, c, hc, Instr.needs_maps (Fn.maps zero) (fun r hr => by rwa [keeps hr]) hx, rfl⟩
  case defined => intro x p; exact iff_of_eq (congrArg (fun t => t.Has x p) (used _ Instr.defs_map))
  case type =>
    intro x a h
    rw [has_type HM, Rows.useOfVarDerefsOrigin_map, List.mem_map] at h
    obtain ⟨⟨x, a'⟩, h, he⟩ := h
    cases he
    exact ⟨a', rfl, (has_type H).2 h⟩
  case issued =>
    intro a l p h
    rw [has_issued HM, Rows.loanIssuedAt_map zero, List.mem_map] at h
    obtain ⟨⟨a', l, p⟩, h, he⟩ := h
    cases he
    exact ⟨a', rfl, (has_issued H).2 h⟩
  case subset =>
    intro a b p h
    have h := base h
    rw [Rows.subsetBase_map zero, List.mem_map] at h
    obtain ⟨⟨a', b', p⟩, h, he⟩ := h
    cases he
    exact ⟨a', b', rfl, rfl, .inl ((has_subset H).2 h)⟩
  case declared =>
    intro a b h
    have closed := valid.2
    simp only [Sig.closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall] at closed
    have closed : ∀ a b, (a, b) ∈ F.sig.bounds → a < F.sig.lifetimes ∧ b < F.sig.lifetimes := closed.2
    have := closed a b ((tab2_has (by decide) fun (a, b) h =>
      ⟨universal_lt H (closed a b h).1, universal_lt H (closed a b h).2⟩).1 h)
    rw [keeps this.1, keeps this.2]
    exact h
  case signature =>
    intro a h
    have h := (has_universal HM).1 h
    exact ⟨a, keeps h, (has_universal H).2 h⟩
  case signature' =>
    intro a h
    have h := (has_universal H).1 h
    exact (has_universal HM).2 (by rwa [keeps h])
  case equal =>
    intro a b h
    refine (equal h).imp_right fun ⟨h, link⟩ => ⟨(has_universal HM).2 h, fun p hp => link p ?_⟩
    have inside : ∀ {n i}, (F.map (declaredAs own)).code[n]? = some i → mid n < 2 * F.code.length := fun h => by
      have := node_lt h
      simp only [Fn.map, List.length_map] at this
      simp only [mid]; omega
    rcases hp with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
    · have hp := (has_issued HM).1 hp
      simp only [Rows.loanIssuedAt, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
      obtain ⟨n, l, hl, _, _, rfl⟩ := hp
      obtain ⟨i, hi⟩ := loan_node (mem_loans.1 hl)
      exact inside hi
    · have hp := base hp
      simp only [Rows.subsetBase, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
      obtain ⟨n, i, hi, _, _, _, _, _, rfl⟩ := hp
      exact inside (mem_nodes.1 hi)
  case forward =>
    intro a h
    obtain ⟨h₁, h₂⟩ := (has_forward H).1 h
    by_cases hs : declaredAs own a < F.sig.lifetimes
    · exact .inl ((has_universal HM).2 hs)
    refine .inr ((has_forward HM).2 ⟨?_, fun h => ?_⟩)
    · obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 h₁
      rw [Fn.vars_map]
      exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem ht, by rw [Ty.map_regions]; exact List.mem_map_of_mem ha⟩
    · rw [Fn.vars_map] at h
      obtain ⟨_, ht', ha⟩ := List.mem_flatMap.1 h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      rw [Ty.map_mutRegions, List.mem_map] at ha
      obtain ⟨b, hb, he⟩ := ha
      rcases equal he with rfl | ⟨h, _⟩
      · exact h₂ (List.mem_flatMap.2 ⟨t, ht, hb⟩)
      · exact hs (he ▸ h)
  case backward => exact fun h => (no_backward h).elim

/-- No error with rustc's form of the facts, so none with the simple one. -/
theorem Fn.split_accepted {K : Crate} {F : Fn} {own : List (Region × Region)} (split : F.splits K own = true)
    (valid : (F.map (declaredAs own)).valid K = true)
    (accepted : ∀ loan point, ¬ VP.Alpha.BothError (F.splitFacts K own) F.directions loan point)
    (declared : ∀ a b point, ¬ SubsetError (F.splitFacts K own) a b point) :
    (∀ loan point, ¬ VP.Alpha.BothError ((F.map (declaredAs own)).facts K) (F.map (declaredAs own)).directions loan point) ∧
      ∀ a b point, ¬ SubsetError ((F.map (declaredAs own)).facts K) a b point := by
  have S := Fn.split split valid
  have noDrops := fun x a => no_drops (K := K) (F := F.map (declaredAs own)) (x := x) (r := a)
  refine ⟨fun l p h => accepted l p (S.error noDrops (fun p l h => ?_) h), fun a b p h => ?_⟩
  · -- a node where something is illegal is in the control flow graph
    simp only [Fn.valid, Bool.and_eq_true] at valid
    have H := Fn.inRange.ranges valid.1.2
    have h := (has_invalidated H).1 h
    simp only [Rows.loanInvalidatedAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
      Prod.mk.injEq] at h
    obtain ⟨n, i, hi, _, _, _, rfl, rfl⟩ := h
    refine ⟨mid n, .inl ((has_edge H).2 ?_)⟩
    simp only [Rows.cfgEdge, List.mem_flatMap, Prod.exists]
    exact ⟨n, i, hi, List.mem_cons_self⟩
  · obtain ⟨a, b, h⟩ := S.undeclared noDrops h
    exact declared a b p h

end Safety
