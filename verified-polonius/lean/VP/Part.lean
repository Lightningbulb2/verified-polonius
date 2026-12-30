/-
# The part of a function that some loans can get to

A loan starts in the origin of its borrow, only gets from one origin to another where the first is a
subset of the second, and only gets from one point to another if an origin that has it is live there.
So for the errors about a few loans, most of a large function does not matter: we need no facts about
origins that these loans cannot get to, none about variables that only have such origins, and none about
points where nothing else is live.

`Facts.Part` says what such a part has to contain. This file proves that the errors about these loans are
then the same as in the whole function, for both sets of rules.
-/
import VP.AlphaCheck
import VP.Excerpt

namespace VP
open Spec

variable {f f' : Facts} {d d' : Directions} {l p q a b o v m : Nat} {S O : Nat → Prop}
  {A : Nat → Nat → Prop} {pos : Nat → Nat}

/-- Point `p` of `f'` is point `pos p` of `f`, and both say the same about when a path is assigned or
moved there. -/
structure Facts.SamePaths (f : Facts) (pos : Nat → Nat) (f' : Facts) : Prop where
  child_path : f.child_path = f'.child_path
  path_is_var : f.path_is_var = f'.path_is_var
  assigned : ∀ m p, f'.path_assigned_at_base.Has m p ↔ f.path_assigned_at_base.Has m (pos p)
  moved : ∀ m p, f'.path_moved_at_base.Has m p ↔ f.path_moved_at_base.Has m (pos p)

/-- `f'` is the part of `f` that matters for the loans in `S`: it only has origins in `O`, and point `p`
of `f'` is point `pos p` of `f`. (Where `f'` has no point `p`, `f` has no point `pos p` either.) -/
structure Facts.Part (f : Facts) (S : Nat → Prop) (A : Nat → Nat → Prop) (O : Nat → Prop) (pos : Nat → Nat)
    (f' : Facts) : Prop where
  /-- These loans start in `O`, -/
  start : ∀ o l p, S l → f.loan_issued_at.Has o l p → O o
  /-- and no loan can leave `O`. -/
  closed : ∀ a b p, O a → SubsetBase f a b p → O b
  injective : ∀ p q, pos p = pos q → p = q
  /-- The points where these loans start are there, -/
  issue_point : ∀ o l p, S l → f.loan_issued_at.Has o l p → ∃ p', pos p' = p
  /-- and all edges to where an origin in `O` is live. -/
  edge_live : ∀ o p q, O o → OriginLiveOnEntry f o q → f.cfg_edge.Has p q →
    ∃ p' q', pos p' = p ∧ pos q' = q ∧ f'.cfg_edge.Has p' q'
  /-- If a destructor may use an origin in `O`, then also the edges where its variable may be initialized. -/
  edge_init : ∀ v o p q, O o → f.drop_of_var_derefs_origin.Has v o →
    VarMaybePartlyInitializedOnExit f v p → f.cfg_edge.Has p q →
    ∃ p' q', pos p' = p ∧ pos q' = q ∧ f'.cfg_edge.Has p' q'
  edge : ∀ p q, f'.cfg_edge.Has p q → f.cfg_edge.Has (pos p) (pos q)
  /-- At these points `f'` says the same as `f` about the loans in `S`, the origins in `O`, -/
  issued : ∀ o l p, f'.loan_issued_at.Has o l p ↔ S l ∧ f.loan_issued_at.Has o l (pos p)
  killed : ∀ l p, f'.loan_killed_at.Has l p ↔ S l ∧ f.loan_killed_at.Has l (pos p)
  /-- except that it only mentions the accesses in `A`: nobody asks about others. -/
  invalidated : ∀ p l, f'.loan_invalidated_at.Has p l ↔ S l ∧ A l (pos p) ∧ f.loan_invalidated_at.Has (pos p) l
  subset : ∀ a b p, SubsetBase f' a b p ↔ O a ∧ SubsetBase f a b (pos p)
  universal : ∀ o, f'.universal_region.Has o ↔ O o ∧ f.universal_region.Has o
  use : ∀ v o, f'.use_of_var_derefs_origin.Has v o ↔ O o ∧ f.use_of_var_derefs_origin.Has v o
  drop : ∀ v o, f'.drop_of_var_derefs_origin.Has v o ↔ O o ∧ f.drop_of_var_derefs_origin.Has v o
  /-- and the variables that have such an origin. -/
  used : ∀ v o p, O o → f.use_of_var_derefs_origin.Has v o →
    (f'.var_used_at.Has v p ↔ f.var_used_at.Has v (pos p))
  dropped : ∀ v o p, O o → f.drop_of_var_derefs_origin.Has v o →
    (f'.var_dropped_at.Has v p ↔ f.var_dropped_at.Has v (pos p))
  defined : ∀ v o p, O o →
    f.use_of_var_derefs_origin.Has v o ∨ f.drop_of_var_derefs_origin.Has v o →
    (f'.var_defined_at.Has v p ↔ f.var_defined_at.Has v (pos p))
  paths : ∀ v o, O o → f.drop_of_var_derefs_origin.Has v o → f.SamePaths pos f'
  known : f.known_placeholder_subset = f'.known_placeholder_subset

/-! ## Where a variable is initialized -/

theorem ancestor_congr (hc : f.child_path = f'.child_path) (h : AncestorPath f a m) :
    AncestorPath f' a m := by
  induction h with
  | base h => exact .base (hc ▸ h)
  | step _ h ih => exact .step ih (hc ▸ h)

namespace Facts.SamePaths

theorem begins (t : f.SamePaths pos f') : PathBeginsWithVar f' m v ↔ PathBeginsWithVar f m v := by
  constructor <;> intro h <;> induction h with
  | base h => exact .base (by simpa [t.path_is_var] using h)
  | child _ h ih => first
    | exact .child ih (ancestor_congr t.child_path.symm h)
    | exact .child ih (ancestor_congr t.child_path h)

theorem moved_iff (t : f.SamePaths pos f') : PathMovedAt f' m p ↔ PathMovedAt f m (pos p) := by
  constructor
  · intro h
    induction h with
    | base h => exact .base ((t.moved ..).1 h)
    | child _ h ih => exact .child (ih) (ancestor_congr t.child_path.symm h)
  · intro h
    generalize hq : pos p = q at h
    induction h with
    | base h => exact .base ((t.moved ..).2 (hq ▸ h))
    | child _ h ih => exact .child (ih hq) (ancestor_congr t.child_path h)

theorem assigned_iff (t : f.SamePaths pos f') : PathAssignedAt f' m p ↔ PathAssignedAt f m (pos p) := by
  constructor
  · intro h
    induction h with
    | base h => exact .base ((t.assigned ..).1 h)
    | child _ h ih => exact .child (ih) (ancestor_congr t.child_path.symm h)
  · intro h
    generalize hq : pos p = q at h
    induction h with
    | base h => exact .base ((t.assigned ..).2 (hq ▸ h))
    | child _ h ih => exact .child (ih hq) (ancestor_congr t.child_path h)

end Facts.SamePaths

namespace Facts.Part

theorem init_of (h : f.Part S A O pos f') (t : f.SamePaths pos f')
    (hi : VarMaybePartlyInitializedOnExit f' v p) : VarMaybePartlyInitializedOnExit f v (pos p) := by
  obtain ⟨m, hi, hv⟩ := hi
  refine ⟨m, ?_, t.begins.1 hv⟩
  clear hv
  induction hi with
  | base h => exact .base (t.assigned_iff.1 h)
  | step _ he hn ih => exact .step ih (h.edge _ _ he) fun h => hn (t.moved_iff.2 h)

theorem init_to (h : f.Part S A O pos f') (ho : O o) (hd : f.drop_of_var_derefs_origin.Has v o)
    (hi : VarMaybePartlyInitializedOnExit f v (pos p)) : VarMaybePartlyInitializedOnExit f' v p := by
  have t := h.paths v o ho hd
  obtain ⟨m, hi, hv⟩ := hi
  refine ⟨m, ?_, t.begins.2 hv⟩
  generalize hq : pos p = q at hi
  induction hi generalizing p with
  | base h => exact .base (t.assigned_iff.2 (hq ▸ h))
  | step hi he hn ih =>
    have ⟨p₁, p₂, h₁, h₂, he⟩ := h.edge_init v o _ _ ho hd ⟨m, hi, hv⟩ he
    cases h.injective _ _ (h₂.trans hq.symm)
    exact .step (ih h₁) he fun h => hn (hq ▸ t.moved_iff.1 h)

/-! ## Where an origin is live -/

theorem live_of (h : f.Part S A O pos f') (hl : OriginLiveOnEntry f' o p) :
    O o ∧ OriginLiveOnEntry f o (pos p) := by
  obtain ⟨v, hl, hd⟩ | ⟨v, hl, hu⟩ | ⟨hu, q, hq⟩ := hl
  · have ⟨ho, hd⟩ := (h.drop v o).1 hd
    have t := h.paths v o ho hd
    refine ⟨ho, .inl ⟨v, ?_, hd⟩⟩
    induction hl with
    | base hp hi =>
      have ⟨q, hi, he⟩ := hi
      exact .base ((h.dropped _ _ _ ho hd).1 hp) ⟨_, h.init_of t hi, h.edge _ _ he⟩
    | step _ he hn hi ih =>
      exact .step ih (h.edge _ _ he) (fun hp => hn ((h.defined _ _ _ ho (.inr hd)).2 hp))
        (h.init_of t hi)
  · have ⟨ho, hu⟩ := (h.use v o).1 hu
    refine ⟨ho, .inr (.inl ⟨v, ?_, hu⟩)⟩
    induction hl with
    | base hp => exact .base ((h.used _ _ _ ho hu).1 hp)
    | step _ he hn ih =>
      exact .step ih (h.edge _ _ he) fun hp => hn ((h.defined _ _ _ ho (.inl hu)).2 hp)
  · have ⟨ho, hu⟩ := (h.universal o).1 hu
    exact ⟨ho, .inr (.inr ⟨hu, pos q, hq.imp (h.edge _ _) (h.edge _ _)⟩)⟩

theorem live_to (h : f.Part S A O pos f') (ho : O o) (hl : OriginLiveOnEntry f o (pos p)) :
    OriginLiveOnEntry f' o p := by
  obtain ⟨v, hl, hd⟩ | ⟨v, hl, hu⟩ | ⟨hu, q, hq⟩ := hl
  · refine .inl ⟨v, ?_, (h.drop v o).2 ⟨ho, hd⟩⟩
    generalize hq : pos p = q at hl
    induction hl generalizing p with
    | base hp hi =>
      have ⟨_, hi', he⟩ := hi
      have ⟨p₁, p₂, h₁, h₂, he⟩ := h.edge_live o _ _ ho (.inl ⟨_, .base hp hi, hd⟩) he
      cases h.injective _ _ (h₂.trans hq.symm)
      exact .base ((h.dropped _ _ _ ho hd).2 (hq ▸ hp)) ⟨p₁, h.init_to ho hd (h₁ ▸ hi'), he⟩
    | step hl he hn hi ih =>
      have ⟨p₁, p₂, h₁, h₂, he⟩ := h.edge_live o _ _ ho (.inl ⟨_, hl, hd⟩) he
      cases h.injective _ _ (h₁.trans hq.symm)
      exact .step (ih h₂) he (fun hp => hn (hq ▸ (h.defined _ _ _ ho (.inr hd)).1 hp))
        (h.init_to ho hd (hq ▸ hi))
  · refine .inr (.inl ⟨v, ?_, (h.use v o).2 ⟨ho, hu⟩⟩)
    generalize hq : pos p = q at hl
    induction hl generalizing p with
    | base hp => exact .base ((h.used _ _ _ ho hu).2 (hq ▸ hp))
    | step hl he hn ih =>
      have ⟨p₁, p₂, h₁, h₂, he⟩ := h.edge_live o _ _ ho (.inr (.inl ⟨_, hl, hu⟩)) he
      cases h.injective _ _ (h₁.trans hq.symm)
      exact .step (ih h₂) he fun hp => hn (hq ▸ (h.defined _ _ _ ho (.inl hu)).1 hp)
  · refine .inr (.inr ⟨(h.universal o).2 ⟨ho, hu⟩, ?_⟩)
    obtain he | he := hq
    · have ⟨p₁, p₂, h₁, _, he⟩ := h.edge_live o _ _ ho (.inr (.inr ⟨hu, _, .inr he⟩)) he
      cases h.injective _ _ h₁
      exact ⟨_, .inl he⟩
    · have ⟨p₁, p₂, _, h₂, he⟩ := h.edge_live o _ _ ho (.inr (.inr ⟨hu, _, .inr he⟩)) he
      cases h.injective _ _ h₂
      exact ⟨_, .inr he⟩

/-- An edge to where an origin is live. -/
theorem step_to (h : f.Part S A O pos f') (ho : O o) (hl : OriginLiveOnEntry f o q)
    (he : f.cfg_edge.Has p q) :
    ∃ p' q', pos p' = p ∧ pos q' = q ∧ f'.cfg_edge.Has p' q' ∧ OriginLiveOnEntry f' o q' :=
  have ⟨p', q', hp, hq, he⟩ := h.edge_live o _ _ ho hl he
  ⟨p', q', hp, hq, he, h.live_to ho (hq ▸ hl)⟩

/-! ## Polonius -/

theorem subset_of (h : f.Part S A O pos f') (hs : Subset f' a b p) : Subset f a b (pos p) := by
  induction hs with
  | base hs => exact .base ((h.subset ..).1 hs).2
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | step _ he h₁ h₂ ih => exact .step ih (h.edge _ _ he) (h.live_of h₁).2 (h.live_of h₂).2

theorem subset_to (h : f.Part S A O pos f') (ha : O a) (hs : Subset f a b q) :
    O b ∧ ∀ p, pos p = q → Subset f' a b p := by
  induction hs with
  | base hs => exact ⟨h.closed _ _ _ ha hs, fun p hp => .base ((h.subset ..).2 ⟨ha, hp ▸ hs⟩)⟩
  | trans _ _ ih₁ ih₂ =>
    have ⟨hb, h₁⟩ := ih₁ ha
    have ⟨hc, h₂⟩ := ih₂ hb
    exact ⟨hc, fun p hp => .trans (h₁ p hp) (h₂ p hp)⟩
  | step _ he h₁ h₂ ih =>
    have ⟨hb, hs⟩ := ih ha
    refine ⟨hb, fun p hp => ?_⟩
    have ⟨p₁, p₂, e₁, e₂, he, h₁⟩ := h.step_to ha h₁ he
    cases h.injective _ _ (e₂.trans hp.symm)
    exact .step (hs p₁ e₁) he h₁ (h.live_to hb (hp ▸ h₂))

theorem contains_of (h : f.Part S A O pos f') (hc : OriginContainsLoanOnEntry f' o l p) :
    S l ∧ OriginContainsLoanOnEntry f o l (pos p) := by
  induction hc with
  | base hi => exact ⟨((h.issued ..).1 hi).1, .base ((h.issued ..).1 hi).2⟩
  | subset _ hs ih => exact ⟨ih.1, .subset ih.2 (h.subset_of hs)⟩
  | step _ hk he hl ih =>
    exact ⟨ih.1, .step ih.2 (fun hp => hk ((h.killed ..).2 ⟨ih.1, hp⟩)) (h.edge _ _ he)
      (h.live_of hl).2⟩

theorem contains_to (h : f.Part S A O pos f') (hs : S l) (hc : OriginContainsLoanOnEntry f o l q) :
    O o ∧ ∃ p, pos p = q ∧ OriginContainsLoanOnEntry f' o l p := by
  induction hc with
  | base hi =>
    have ⟨p, hp⟩ := h.issue_point _ _ _ hs hi
    exact ⟨h.start _ _ _ hs hi, p, hp, .base ((h.issued ..).2 ⟨hs, hp ▸ hi⟩)⟩
  | subset _ hb ih =>
    have ⟨ha, p, hp, hc⟩ := ih hs
    have ⟨hb, hs⟩ := h.subset_to ha hb
    exact ⟨hb, p, hp, .subset hc (hs p hp)⟩
  | step _ hk he hl ih =>
    have ⟨ho, p, hp, hc⟩ := ih hs
    have ⟨p₁, p₂, h₁, h₂, he, hl⟩ := h.step_to ho hl he
    cases h.injective _ _ (h₁.trans hp.symm)
    exact ⟨ho, p₂, h₂, .step hc (fun hp' => hk (hp ▸ ((h.killed ..).1 hp').2)) he hl⟩

/-! ## Polonius alpha -/

theorem reaches_of (h : f.Part S A O pos f') (e : d.Part O d') (hr : Alpha.Reaches f' d' l o p) :
    Alpha.Reaches f d l o (pos p) := by
  induction hr with
  | issue hi => exact .issue ((h.issued ..).1 hi).2
  | subset _ hs ih => exact .subset ih ((h.subset ..).1 hs).2
  | forward _ he hl hd ih =>
    have ⟨ho, hl⟩ := h.live_of hl
    exact .forward ih (h.edge _ _ he) hl fun hb =>
      ((h.universal _).1 (hd ((e.backward_only _ ho).2 hb))).2
  | backward _ he hl hd hu ih =>
    have ⟨ho, hl⟩ := h.live_of hl
    exact .backward ih (h.edge _ _ he) hl (fun hf => hd ((e.forward_only _ ho).2 hf))
      fun hv => hu ((h.universal _).2 ⟨ho, hv⟩)

theorem reaches_to (h : f.Part S A O pos f') (e : d.Part O d') (hs : S l) (hr : Alpha.Reaches f d l o q) :
    O o ∧ ∃ p, pos p = q ∧ Alpha.Reaches f' d' l o p := by
  induction hr with
  | issue hi =>
    have ⟨p, hp⟩ := h.issue_point _ _ _ hs hi
    exact ⟨h.start _ _ _ hs hi, p, hp, .issue ((h.issued ..).2 ⟨hs, hp ▸ hi⟩)⟩
  | subset _ hb ih =>
    have ⟨ha, p, hp, hr⟩ := ih
    exact ⟨h.closed _ _ _ ha hb, p, hp, .subset hr ((h.subset ..).2 ⟨ha, hp ▸ hb⟩)⟩
  | forward _ he hl hd ih =>
    have ⟨ho, p, hp, hr⟩ := ih
    have ⟨p₁, p₂, h₁, h₂, he, hl⟩ := h.step_to ho hl he
    cases h.injective _ _ (h₁.trans hp.symm)
    exact ⟨ho, p₂, h₂, .forward hr he hl fun hb =>
      (h.universal _).2 ⟨ho, hd ((e.backward_only _ ho).1 hb)⟩⟩
  | backward _ he hl hd hu ih =>
    have ⟨ho, p, hp, hr⟩ := ih
    have ⟨p₁, p₂, h₁, h₂, he, hl⟩ := h.step_to ho hl he
    cases h.injective _ _ (h₂.trans hp.symm)
    exact ⟨ho, p₁, h₁, .backward hr he hl (fun hf => hd ((e.forward_only _ ho).1 hf))
      fun hv => hu ((h.universal _).1 hv).2⟩

theorem loanLive_of (h : f.Part S A O pos f') (e : d.Part O d') (hl : Alpha.Live f' d' l p) :
    Alpha.Live f d l (pos p) :=
  have ⟨o, hr, hl⟩ := hl
  ⟨o, h.reaches_of e hr, (h.live_of hl).2⟩

/-- An edge to where one of the loans is live. -/
theorem loanStep_to (h : f.Part S A O pos f') (e : d.Part O d') (hs : S l) (hl : Alpha.Live f d l q)
    (he : f.cfg_edge.Has p q) :
    ∃ p' q', pos p' = p ∧ pos q' = q ∧ f'.cfg_edge.Has p' q' ∧ Alpha.Live f' d' l q' := by
  have ⟨o, hr, hl⟩ := hl
  have ⟨ho, p₀, h₀, hr⟩ := h.reaches_to e hs hr
  have ⟨p₁, p₂, h₁, h₂, he, hl⟩ := h.step_to ho hl he
  cases h.injective _ _ (h₂.trans h₀.symm)
  exact ⟨p₁, _, h₁, h₂, he, o, hr, hl⟩

theorem inScope_of (h : f.Part S A O pos f') (e : d.Part O d') (hs : S l) (hi : Alpha.InScope f' d' l p) :
    Alpha.InScope f d l (pos p) := by
  induction hi with
  | issue hi hk he hl =>
    exact .issue ((h.issued ..).1 hi).2 (fun hp => hk ((h.killed ..).2 ⟨hs, hp⟩)) (h.edge _ _ he)
      (h.loanLive_of e hl)
  | step _ hk he hl ih =>
    exact .step ih (fun hp => hk ((h.killed ..).2 ⟨hs, hp⟩)) (h.edge _ _ he) (h.loanLive_of e hl)

theorem inScope_to (h : f.Part S A O pos f') (e : d.Part O d') (hs : S l) (hi : Alpha.InScope f d l q) :
    ∃ p, pos p = q ∧ Alpha.InScope f' d' l p := by
  induction hi with
  | issue hi hk he hl =>
    have ⟨p₁, p₂, h₁, h₂, he, hl⟩ := h.loanStep_to e hs hl he
    exact ⟨p₂, h₂, .issue ((h.issued ..).2 ⟨hs, h₁ ▸ hi⟩)
      (fun hp => hk (h₁ ▸ ((h.killed ..).1 hp).2)) he hl⟩
  | step _ hk he hl ih =>
    have ⟨p, hp, hi⟩ := ih
    have ⟨p₁, p₂, h₁, h₂, he, hl⟩ := h.loanStep_to e hs hl he
    cases h.injective _ _ (h₁.trans hp.symm)
    exact ⟨p₂, h₂, .step hi (fun hp' => hk (h₁ ▸ ((h.killed ..).1 hp').2)) he hl⟩

/-! ## Errors -/

/-- **The errors in the part are exactly the errors of the function about these loans,** as far as somebody asks. -/
theorem bothError_iff (h : f.Part S A O pos f') (e : d.Part O d') :
    (∃ p, pos p = q ∧ Alpha.BothError f' d' l p) ↔ S l ∧ A l q ∧ Alpha.BothError f d l q := by
  constructor
  · rintro ⟨p, rfl, ⟨hi, o, hc, hl⟩, _, hp⟩
    have ⟨hs, ha, hi⟩ := (h.invalidated ..).1 hi
    exact ⟨hs, ha, ⟨hi, o, (h.contains_of hc).2, (h.live_of hl).2⟩, hi, h.inScope_of e hs hp⟩
  · rintro ⟨hs, ha, ⟨hi, o, hc, hl⟩, _, hp⟩
    have ⟨ho, p, hq, hc⟩ := h.contains_to hs hc
    have ⟨p', hq', hp⟩ := h.inScope_to e hs hp
    cases h.injective _ _ (hq'.trans hq.symm)
    have hi := (h.invalidated ..).2 ⟨hs, hq ▸ ha, hq ▸ hi⟩
    exact ⟨p, hq, ⟨hi, o, hc, h.live_to ho (hq ▸ hl)⟩, hi, hp⟩

theorem known_congr (hk : f.known_placeholder_subset = f'.known_placeholder_subset)
    (h : KnownPlaceholderSubset f a b) : KnownPlaceholderSubset f' a b := by
  induction h with
  | base h => exact .base (hk ▸ h)
  | step _ h ih => exact .step ih (hk ▸ h)

/-- An undeclared relation between two universal regions in the part is one in the function. -/
theorem subsetError_of (h : f.Part S A O pos f') (he : SubsetError f' a b p) :
    SubsetError f a b (pos p) :=
  have ⟨hs, ha, hb, hk, hne⟩ := he
  ⟨h.subset_of hs, ((h.universal _).1 ha).2, ((h.universal _).1 hb).2,
    fun hp => hk (known_congr h.known hp), hne⟩

/-- And the other way round, if the part has the first one and this point. -/
theorem subsetError_to (h : f.Part S A O pos f') (ha : O a) (he : SubsetError f a b (pos p)) :
    SubsetError f' a b p :=
  have ⟨hs, hu, hv, hk, hne⟩ := he
  have ⟨hb, hs⟩ := h.subset_to ha hs
  ⟨hs p rfl, (h.universal _).2 ⟨ha, hu⟩, (h.universal _).2 ⟨hb, hv⟩,
    fun hp => hk (known_congr h.known.symm hp), hne⟩

end Facts.Part
end VP
