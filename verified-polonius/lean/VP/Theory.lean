/-
# Theory

Facts about the rules themselves, with no algorithms: why the filters never lose an error
and why the exact stage may ignore irrelevant origins. docs/DESIGN.md says the same in words.
-/
import VP.Prim

namespace VP.Theory
open VP VP.Spec

variable (f : Facts)

/-- `a => b`: some `subset_base` row relates the two origins, at any point. -/
def StaticEdge (a b : Nat) : Prop := ∃ p, SubsetBase f a b p

/-- `a =>* b`. -/
inductive StaticReach (a : Nat) : Nat → Prop
  | refl : StaticReach a a
  | step {b c} : StaticReach a b → StaticEdge f b c → StaticReach a c

/-- `R(l)`: the origins loan `l` could ever flow into, ignoring control flow. -/
def LoanReach (l o : Nat) : Prop :=
  ∃ o0 p0, f.loan_issued_at.Has o0 l p0 ∧ StaticReach f o0 o

/-- Some origin of `R(l)` is live at `p`. -/
def LoanMaybeLive (l p : Nat) : Prop := ∃ o, LoanReach f l o ∧ OriginLiveOnEntry f o p

/-- `Scope(l)`: where loan `l` can still be carried by something live. -/
inductive Scope (l : Nat) : Nat → Prop
  | issue {o p} : f.loan_issued_at.Has o l p → Scope l p
  | step {p q} : Scope l p → ¬ f.loan_killed_at.Has l p → f.cfg_edge.Has p q →
      LoanMaybeLive f l q → Scope l q

/-- Points from whose exit an access of path `m` is reachable without assigning `m`. -/
inductive Need (m : Nat) : Nat → Prop
  | access {p q} : f.cfg_edge.Has p q → PathAccessedAt f m q → Need m p
  | step {p q} : Need m q → ¬ PathAssignedAt f m q → f.cfg_edge.Has p q → Need m p

/-- `K` contains every origin on a static path between two of its members. -/
def Convex (K : Nat → Prop) : Prop :=
  ∀ a b c, K a → K c → StaticReach f a b → StaticReach f b c → K b

/-- The subset rules using origins of `K` only. -/
inductive SubsetIn (K : Nat → Prop) : Nat → Nat → Nat → Prop
  | base {a b p} : K a → K b → SubsetBase f a b p → SubsetIn K a b p
  | trans {a b c p} : SubsetIn K a b p → SubsetIn K b c p → SubsetIn K a c p
  | step {a b p q} : SubsetIn K a b p → f.cfg_edge.Has p q →
      OriginLiveOnEntry f a q → OriginLiveOnEntry f b q → SubsetIn K a b q

/-- The loan rules for loan `l` using origins of `K` only. -/
inductive ContainsIn (K : Nat → Prop) (l : Nat) : Nat → Nat → Prop
  | base {o p} : K o → f.loan_issued_at.Has o l p → ContainsIn K l o p
  | subset {a b p} : ContainsIn K l a p → SubsetIn f K a b p → ContainsIn K l b p
  | step {o p q} : ContainsIn K l o p → ¬ f.loan_killed_at.Has l p → f.cfg_edge.Has p q →
      OriginLiveOnEntry f o q → ContainsIn K l o q

theorem StaticReach.trans {f : Facts} {a b c : Nat} :
    StaticReach f a b → StaticReach f b c → StaticReach f a c := by
  intro hab hbc
  induction hbc with
  | refl => exact hab
  | step _ e ih => exact .step ih e

/-- `R(l)` is closed under `=>*`. -/
theorem LoanReach.trans {f : Facts} {l a b : Nat} :
    LoanReach f l a → StaticReach f a b → LoanReach f l b
  | ⟨o, p, hi, ha⟩, hab => ⟨o, p, hi, ha.trans hab⟩

/-- What is related at a point is also related when control flow is ignored. -/
theorem subset_static {a b p : Nat} : Subset f a b p → StaticReach f a b := by
  intro h
  induction h with
  | base h => exact .step .refl ⟨_, h⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step _ _ _ _ ih => exact ih

/-- A loan stays within the origins it could reach if control flow is ignored, .. -/
theorem contains_loanReach {o l p : Nat} : OriginContainsLoanOnEntry f o l p → LoanReach f l o := by
  intro h
  induction h with
  | base h => exact ⟨_, _, h, .refl⟩
  | subset _ hs ih => exact ih.trans (subset_static f hs)
  | step _ _ _ _ ih => exact ih

/-- .. and within its scope. -/
theorem contains_scope {o l p : Nat} : OriginContainsLoanOnEntry f o l p → Scope f l p := by
  intro h
  induction h with
  | base h => exact .issue h
  | subset _ _ ih => exact ih
  | step hc hk he hl ih => exact .step ih hk he ⟨_, contains_loanReach f hc, hl⟩

/-- The filter of stage L never drops a loan error. -/
theorem loanError_filter {l p : Nat} : LoanError f l p →
    f.loan_invalidated_at.Has p l ∧ LoanMaybeLive f l p ∧ Scope f l p := by
  rintro ⟨hi, o, hc, hl⟩
  exact ⟨hi, ⟨o, contains_loanReach f hc, hl⟩, contains_scope f hc⟩

/-- The filter of stage S never drops a subset error. -/
theorem subsetError_filter {a b p : Nat} : SubsetError f a b p →
    f.universal_region.Has a ∧ f.universal_region.Has b ∧ a ≠ b ∧
    ¬ KnownPlaceholderSubset f a b ∧ StaticReach f a b := by
  rintro ⟨hs, ha, hb, hk, hne⟩
  exact ⟨ha, hb, hne, hk, subset_static f hs⟩

/-- Read a derivation of `Uninit` backwards from a point of `Need`: every step stays inside
`Need`, because it does not enter a point that assigns `m`, until it meets the move. -/
theorem uninit_need {m p : Nat} : PathMaybeUninitializedOnExit f m p → Need f m p →
    ∃ p', Need f m p' ∧ PathMovedAt f m p' := by
  intro h
  induction h with
  | base h => exact fun hn => ⟨_, hn, h⟩
  | step _ he ha ih => exact fun hn => ih (.step hn ha he)

/-- Behind every move error there is a move inside the `Need` region. -/
theorem moveError_need {m q : Nat} : MoveError f m q →
    ∃ p, Need f m p ∧ PathMovedAt f m p := by
  rintro ⟨p, hu, he, ha⟩
  exact uninit_need f hu (.access he ha)

/-- The restricted subset rules derive nothing new. -/
theorem SubsetIn.sound {f : Facts} {K : Nat → Prop} {a b p : Nat} :
    SubsetIn f K a b p → Subset f a b p := by
  intro h
  induction h with
  | base _ _ h => exact .base h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | step _ he h₁ h₂ ih => exact .step ih he h₁ h₂

/-- The restricted loan rules derive nothing new. -/
theorem ContainsIn.sound {f : Facts} {K : Nat → Prop} {l o p : Nat} :
    ContainsIn f K l o p → OriginContainsLoanOnEntry f o l p := by
  intro h
  induction h with
  | base _ h => exact .base h
  | subset _ hs ih => exact .subset ih hs.sound
  | step _ hk he hl ih => exact .step ih hk he hl

/-- Between members of a convex `K` the restricted subset rules lose nothing. -/
theorem subsetIn_iff {K : Nat → Prop} (hK : Convex f K) {a c p : Nat} (ha : K a) (hc : K c) :
    SubsetIn f K a c p ↔ Subset f a c p := by
  refine ⟨SubsetIn.sound, fun h => ?_⟩
  induction h with
  | base h => exact .base ha hc h
  | trans h₁ h₂ ih₁ ih₂ =>
    have hb := hK _ _ _ ha hc (subset_static f h₁) (subset_static f h₂)
    exact .trans (ih₁ ha hb) (ih₂ hb hc)
  | step _ he h₁ h₂ ih => exact .step (ih ha hc) he h₁ h₂

/-- A subset fact that starts in `R(l)` and ends in `K` is derivable inside `K`: every
origin in between is in `R(l)` and reaches `K`. -/
theorem subsetIn_of_loanReach {K : Nat → Prop} {l : Nat}
    (hK : ∀ a c, LoanReach f l a → K c → StaticReach f a c → K a) {a c p : Nat}
    (ha : LoanReach f l a) (hc : K c) (h : Subset f a c p) : SubsetIn f K a c p := by
  induction h with
  | base h => exact .base (hK _ _ ha hc (.step .refl ⟨_, h⟩)) hc h
  | trans h₁ h₂ ih₁ ih₂ =>
    have hb := ha.trans (subset_static f h₁)
    exact .trans (ih₁ ha (hK _ _ hb hc (subset_static f h₂))) (ih₂ hb hc)
  | step _ he h₁ h₂ ih => exact .step (ih ha hc) he h₁ h₂

/-- The same for loans, if `K` also contains every origin of `R(l)` that reaches into it. -/
theorem containsIn_iff {K : Nat → Prop} {l : Nat}
    (hK : ∀ a c, LoanReach f l a → K c → StaticReach f a c → K a) {o p : Nat} (ho : K o) :
    ContainsIn f K l o p ↔ OriginContainsLoanOnEntry f o l p := by
  refine ⟨ContainsIn.sound, fun h => ?_⟩
  induction h with
  | base h => exact .base ho h
  | subset hc hs ih =>
    have hr := contains_loanReach f hc
    exact .subset (ih hK (hK _ _ hr ho (subset_static f hs))) (subsetIn_of_loanReach f hK hr ho hs)
  | step _ hk he hl ih => exact .step (ih hK ho) hk he hl

/-! ## Searches

General facts about `Reach`. In code, `adj x y` is "`y` is on the list of `x`" and `expand`,
`enter` are Boolean tests; `reach_congr` turns that into the predicates used below. -/

/-- A search with more seeds, edges and permissions finds more. -/
theorem reach_mono {s s' x x' n n' : Nat → Prop} {a a' : Nat → Nat → Prop}
    (hs : ∀ p, s p → s' p) (h : ∀ p q, x p → a p q → n q → x' p ∧ a' p q ∧ n' q) {p : Nat}
    (hp : Reach s a x n p) : Reach s' a' x' n' p := by
  induction hp with
  | seed h₀ => exact .seed (hs _ h₀)
  | step _ hx ha hn ih =>
    obtain ⟨hx', ha', hn'⟩ := h _ _ hx ha hn
    exact .step ih hx' ha' hn'

/-- Rewrite the parts of a search. The tests only have to agree at the two ends of an edge,
hence, for well-formed facts, only on ids that are in range. -/
theorem reach_congr {s s' x x' n n' : Nat → Prop} {a a' : Nat → Nat → Prop}
    (hs : ∀ p, s p ↔ s' p) (ha : ∀ p q, a p q ↔ a' p q)
    (hx : ∀ p q, a' p q → (x p ↔ x' p)) (hn : ∀ p q, a' p q → (n q ↔ n' q)) {p : Nat} :
    Reach s a x n p ↔ Reach s' a' x' n' p :=
  ⟨reach_mono (fun p => (hs p).1) fun p q h₁ h₂ h₃ =>
      have e := (ha p q).1 h₂
      ⟨(hx p q e).1 h₁, e, (hn p q e).1 h₃⟩,
    reach_mono (fun p => (hs p).2) fun p q h₁ h₂ h₃ =>
      ⟨(hx p q h₂).2 h₁, (ha p q).2 h₂, (hn p q h₂).2 h₃⟩⟩

/-- A search whose seeds were all found by another search stays inside it. -/
theorem reach_of_seeds {s s' x n : Nat → Prop} {a : Nat → Nat → Prop}
    (hs : ∀ p, s p → Reach s' a x n p) {p : Nat} (hp : Reach s a x n p) : Reach s' a x n p := by
  induction hp with
  | seed h => exact hs _ h
  | step _ hx ha hn ih => exact .step ih hx ha hn

/-- Without tests, `y` is found from `x` iff `x` is found from `y` along reversed edges. -/
theorem reach_swap {a : Nat → Nat → Prop} {x y : Nat} :
    Reach (· = x) a (fun _ => True) (fun _ => True) y ↔
      Reach (· = y) (fun p q => a q p) (fun _ => True) (fun _ => True) x := by
  have key : ∀ (a : Nat → Nat → Prop) {x y : Nat},
      Reach (· = x) a (fun _ => True) (fun _ => True) y →
      Reach (· = y) (fun p q => a q p) (fun _ => True) (fun _ => True) x := by
    intro a x y h
    induction h with
    | seed h => exact .seed h.symm
    | @step y' y _ _ ha _ ih =>
      have first : ∀ p, p = y' →
          Reach (· = y) (fun p q => a q p) (fun _ => True) (fun _ => True) p :=
        fun p hp => .step (.seed rfl) trivial (hp ▸ ha) trivial
      exact reach_of_seeds first ih
  exact ⟨key a, key fun p q => a q p⟩

/-! ## The rules as searches

Each relation of the rules that the checker computes is a reachability problem. The table in
docs/DESIGN.md lists them. -/

/-- `VarLive(v,·)`: backwards from the uses of `v`, never entering a definition of `v`. -/
theorem varLive_iff_reach {v p : Nat} : VarLiveOnEntry f v p ↔
    Reach (f.var_used_at.Has v) (fun x y => f.cfg_edge.Has y x) (fun _ => True)
      (fun y => ¬ f.var_defined_at.Has v y) p := by
  constructor
  · intro h
    induction h with
    | base h => exact .seed h
    | step _ he hd ih => exact .step ih trivial he hd
  · intro h
    induction h with
    | seed h => exact .base h
    | step _ _ he hd ih => exact .step ih he hd

/-- `VarDropLive(v,·)`: backwards from the drops of `v` that may drop something, through points
that do not define `v` and leave it partly initialized. -/
theorem varDropLive_iff_reach {v p : Nat} : VarDropLiveOnEntry f v p ↔
    Reach (fun x => f.var_dropped_at.Has v x ∧ VarMaybePartlyInitializedOnEntry f v x)
      (fun x y => f.cfg_edge.Has y x) (fun _ => True)
      (fun y => ¬ f.var_defined_at.Has v y ∧ VarMaybePartlyInitializedOnExit f v y) p := by
  constructor
  · intro h
    induction h with
    | base hd hi => exact .seed ⟨hd, hi⟩
    | step _ he hd hi ih => exact .step ih trivial he ⟨hd, hi⟩
  · intro h
    induction h with
    | seed h => exact .base h.1 h.2
    | step _ _ he h ih => exact .step ih he h.1 h.2

/-- `Init(m,·)`: forwards from the assignments of `m`, never entering a move of `m`. -/
theorem init_iff_reach {m p : Nat} : PathMaybeInitializedOnExit f m p ↔
    Reach (PathAssignedAt f m) f.cfg_edge.Has (fun _ => True)
      (fun y => ¬ PathMovedAt f m y) p := by
  constructor
  · intro h
    induction h with
    | base h => exact .seed h
    | step _ he hm ih => exact .step ih trivial he hm
  · intro h
    induction h with
    | seed h => exact .base h
    | step _ _ he hm ih => exact .step ih he hm

/-- `Uninit(m,·)`: forwards from the moves of `m`, never entering an assignment of `m`. -/
theorem uninit_iff_reach {m p : Nat} : PathMaybeUninitializedOnExit f m p ↔
    Reach (PathMovedAt f m) f.cfg_edge.Has (fun _ => True)
      (fun y => ¬ PathAssignedAt f m y) p := by
  constructor
  · intro h
    induction h with
    | base h => exact .seed h
    | step _ he ha ih => exact .step ih trivial he ha
  · intro h
    induction h with
    | seed h => exact .base h
    | step _ _ he ha ih => exact .step ih he ha

/-- `a =>* ·`: forwards along the static edges. -/
theorem staticReach_iff_reach {a b : Nat} : StaticReach f a b ↔
    Reach (· = a) (StaticEdge f) (fun _ => True) (fun _ => True) b := by
  constructor
  · intro h
    induction h with
    | refl => exact .seed rfl
    | step _ he ih => exact .step ih trivial he trivial
  · intro h
    induction h with
    | seed h => exact h ▸ .refl
    | step _ _ he _ ih => exact .step ih he

/-- `Scope(l,·)`: forwards from the issue points of `l`, never leaving a kill of `l` and only
entering points where some origin of `R(l)` is live. -/
theorem scope_iff_reach {l p : Nat} : Scope f l p ↔
    Reach (fun x => ∃ o, f.loan_issued_at.Has o l x) f.cfg_edge.Has
      (fun x => ¬ f.loan_killed_at.Has l x) (LoanMaybeLive f l) p := by
  constructor
  · intro h
    induction h with
    | issue h => exact .seed ⟨_, h⟩
    | step _ hk he hl ih => exact .step ih hk he hl
  · intro h
    induction h with
    | seed h => obtain ⟨o, hi⟩ := h; exact .issue hi
    | step _ hk he hl ih => exact .step ih hk he hl

/-! ## Facts of a path, through its ancestors -/

/-- `m` and its ancestors: up the `child_path` edges from `m`. -/
abbrev Up (m : Nat) : Nat → Prop :=
  Reach (· = m) f.child_path.Has (fun _ => True) (fun _ => True)

/-- `Up` adds `m` itself to its ancestors. -/
theorem up_iff {m a : Nat} : Up f m a ↔ a = m ∨ AncestorPath f a m := by
  constructor
  · intro h
    induction h with
    | seed h => exact .inl h
    | step _ _ hc _ ih =>
      rcases ih with rfl | ih
      · exact .inr (.base hc)
      · exact .inr (.step ih hc)
  · rintro (rfl | h)
    · exact .seed rfl
    · induction h with
      | base hc => exact .step (.seed rfl) trivial hc trivial
      | step _ hc ih => exact .step ih trivial hc trivial

/-- The other way round: `m` and its descendants, down the lists of children. -/
theorem up_iff_down {m a : Nat} : Up f m a ↔
    Reach (· = a) (fun x y => f.child_path.Has y x) (fun _ => True) (fun _ => True) m :=
  reach_swap

/-- What is above a parent is above its children. -/
theorem up_of_ancestor {parent child a : Nat} (hc : AncestorPath f parent child)
    (hu : Up f parent a) : Up f child a :=
  reach_of_seeds (fun _ h => (up_iff f).2 (.inr (h ▸ hc))) hu

/-- `m` is moved where it or an ancestor is moved. -/
theorem moved_iff_up {m p : Nat} :
    PathMovedAt f m p ↔ ∃ a, Up f m a ∧ f.path_moved_at_base.Has a p := by
  constructor
  · intro h
    induction h with
    | base h => exact ⟨_, .seed rfl, h⟩
    | child _ hc ih => obtain ⟨a, hu, hb⟩ := ih; exact ⟨a, up_of_ancestor f hc hu, hb⟩
  · rintro ⟨a, hu, hb⟩
    rcases (up_iff f).1 hu with rfl | hc
    · exact .base hb
    · exact .child (.base hb) hc

/-- `m` is assigned where it or an ancestor is assigned. -/
theorem assigned_iff_up {m p : Nat} :
    PathAssignedAt f m p ↔ ∃ a, Up f m a ∧ f.path_assigned_at_base.Has a p := by
  constructor
  · intro h
    induction h with
    | base h => exact ⟨_, .seed rfl, h⟩
    | child _ hc ih => obtain ⟨a, hu, hb⟩ := ih; exact ⟨a, up_of_ancestor f hc hu, hb⟩
  · rintro ⟨a, hu, hb⟩
    rcases (up_iff f).1 hu with rfl | hc
    · exact .base hb
    · exact .child (.base hb) hc

/-- `m` is accessed where it or an ancestor is accessed. -/
theorem accessed_iff_up {m p : Nat} :
    PathAccessedAt f m p ↔ ∃ a, Up f m a ∧ f.path_accessed_at_base.Has a p := by
  constructor
  · intro h
    induction h with
    | base h => exact ⟨_, .seed rfl, h⟩
    | child _ hc ih => obtain ⟨a, hu, hb⟩ := ih; exact ⟨a, up_of_ancestor f hc hu, hb⟩
  · rintro ⟨a, hu, hb⟩
    rcases (up_iff f).1 hu with rfl | hc
    · exact .base hb
    · exact .child (.base hb) hc

/-- `m` belongs to variable `v` iff it or an ancestor is a root path of `v`. -/
theorem beginsWithVar_iff_up {m v : Nat} :
    PathBeginsWithVar f m v ↔ ∃ a, Up f m a ∧ f.path_is_var.Has a v := by
  constructor
  · intro h
    induction h with
    | base h => exact ⟨_, .seed rfl, h⟩
    | child _ hc ih => obtain ⟨a, hu, hb⟩ := ih; exact ⟨a, up_of_ancestor f hc hu, hb⟩
  · rintro ⟨a, hu, hb⟩
    rcases (up_iff f).1 hu with rfl | hc
    · exact .base hb
    · exact .child (.base hb) hc

/-- All paths of variable `v`: down the lists of children from its root paths. -/
theorem beginsWithVar_iff_reach {m v : Nat} : PathBeginsWithVar f m v ↔
    Reach (fun x => f.path_is_var.Has x v) (fun x y => f.child_path.Has y x) (fun _ => True)
      (fun _ => True) m := by
  rw [beginsWithVar_iff_up]
  constructor
  · rintro ⟨a, hu, hb⟩
    exact reach_of_seeds (fun x hx => .seed (hx ▸ hb)) ((up_iff_down f).1 hu)
  · intro h
    induction h with
    | seed h => exact ⟨_, .seed rfl, h⟩
    | step _ _ hc _ ih =>
      obtain ⟨a, hu, hb⟩ := ih
      exact ⟨a, up_of_ancestor f (.base hc) hu, hb⟩

/-! ## Choosing `K` for the exact stage

`A` is a set of origins closed under `=>`: `R(l)`, a union of such sets, or everything reached
from a universal origin. `T` is the set of targets the answer depends on. The exact stage may use
`K = A ∩ {o | o =>* t for some t in T}`, which `inter_canReach_iff_reach` computes by one
backward search. -/

/-- `o` reaches some target. -/
def CanReach (T : Nat → Prop) (o : Nat) : Prop := ∃ t, T t ∧ StaticReach f o t

/-- The hypothesis of `subsetIn_iff` holds for this `K`. -/
theorem convex_inter_canReach {A T : Nat → Prop} (hA : ∀ a b, A a → StaticEdge f a b → A b) :
    Convex f (fun o => A o ∧ CanReach f T o) := by
  rintro a b c ⟨ha, _⟩ ⟨_, t, ht, hct⟩ hab hbc
  refine ⟨?_, t, ht, hbc.trans hct⟩
  clear hbc
  induction hab with
  | refl => exact ha
  | step _ he ih => exact hA _ _ ih he

/-- The hypothesis of `containsIn_iff` holds for this `K` and every loan with `R(l) ⊆ A`; so
one `K` can serve several loans. -/
theorem loanClosed_inter_canReach {A T : Nat → Prop} {l : Nat} (hA : ∀ o, LoanReach f l o → A o) :
    ∀ a c, LoanReach f l a → (A c ∧ CanReach f T c) → StaticReach f a c →
      (A a ∧ CanReach f T a) :=
  fun _ _ ha ⟨_, t, ht, hct⟩ hac => ⟨hA _ ha, t, ht, hac.trans hct⟩

/-- This `K` is one search: backwards from the targets in `A`, staying in `A`. -/
theorem inter_canReach_iff_reach {A T : Nat → Prop} (hA : ∀ a b, A a → StaticEdge f a b → A b)
    {o : Nat} : (A o ∧ CanReach f T o) ↔
      Reach (fun t => A t ∧ T t) (fun x y => StaticEdge f y x) (fun _ => True) A o := by
  constructor
  · rintro ⟨ho, t, ht, hot⟩
    suffices h : A t ∧ (Reach (fun t => A t ∧ T t) (fun x y => StaticEdge f y x) (fun _ => True)
        A t → Reach (fun t => A t ∧ T t) (fun x y => StaticEdge f y x) (fun _ => True) A o) from
      h.2 (.seed ⟨h.1, ht⟩)
    clear ht
    induction hot with
    | refl => exact ⟨ho, id⟩
    | step _ he ih => exact ⟨hA _ _ ih.1 he, fun hr => ih.2 (.step hr trivial he ih.1)⟩
  · intro h
    induction h with
    | seed h => exact ⟨h.1, _, h.2, .refl⟩
    | step _ _ he hy ih =>
      obtain ⟨_, t, ht, hr⟩ := ih
      exact ⟨hy, t, ht, StaticReach.trans (.step .refl he) hr⟩

end VP.Theory
