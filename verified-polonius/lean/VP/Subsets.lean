/-
# The two forms of `subset_base`

Most rows of `subset_base` belong to a pair of origins that is related at every point. The table
`subset_everywhere` has one row for such a pair instead of one for each point. Here the two tables
become what the stages need: the static graph, and the edges of the exact stage.
-/
import VP.Rows

namespace VP

/-! ## Code -/

/-- Adds to `g` an edge `num a - 1 -> num b - 1` for every row `(a, b)` of `subset_everywhere`,
unless a number is 0 or both are the same. `none` if an origin is out of range. -/
@[inline] def Facts.everywhere? (f : Facts) (num : Nat → Nat) (g : Edges) : Option Edges :=
  -- without points, "everywhere" is nowhere
  if f.nPoints = 0 then some g
  else f.subset_everywhere.fold? f.nOrigins f.nOrigins (fun g a b =>
    let i := num a
    let j := num b
    if i = 0 || j = 0 || i = j then g else g.push (i - 1) (j - 1)) g

/-- The static graph: `a -> b` if `a ≠ b` and `subset_base` relates the two at some point. -/
def Facts.static? (f : Facts) : Option Edges := do
  let c := min (f.subset_everywhere.rows + f.subset_base.rows) 32
  let g ← f.everywhere? (· + 1)
    { src := Array.emptyWithCapacity c, dst := Array.emptyWithCapacity c }
  f.subset_base.static? f.nOrigins g

/-- `subset_base`, points included, restricted to the origins numbered by `kx`. -/
def Facts.base? (f : Facts) (kx : Array Nat) : Option Base := do
  let all ← f.everywhere? (rd kx) { src := #[], dst := #[] }
  f.subset_base.base? f.nOrigins f.nPoints kx all

/-! ## Contracts -/

variable {f : Facts} {num : Nat → Nat} {g g' : Edges} {kx : Array Nat}

/-- `everywhere?` adds the edges that hold everywhere. -/
theorem Facts.everywhere?_some (hs : g.dst.size = g.src.size) (h : f.everywhere? num g = some g') :
    g.Adds (fun i j => i ≠ j ∧ ∃ a b, num a = i + 1 ∧ num b = j + 1 ∧
      f.subset_everywhere.Has a b ∧ 0 < f.nPoints) g' ∧
    ∀ a b, f.subset_everywhere.Has a b → 0 < f.nPoints → a < f.nOrigins ∧ b < f.nOrigins := by
  unfold Facts.everywhere? at h
  split at h
  · next h0 => cases h; exact ⟨⟨hs, by simp [h0]⟩, by omega⟩
  · next h0 =>
    obtain ⟨rfl, hr⟩ := Rel2.fold?_some h
    refine ⟨?_, fun a b h _ => hr a b h⟩
    simp only [← Rel2.mem_toList, Nat.pos_of_ne_zero h0, and_true, Bool.or_eq_true, decide_eq_true_eq,
      or_assoc]
    clear h hr
    generalize f.subset_everywhere.toList = l
    induction l generalizing g with
    | nil => exact ⟨hs, by simp⟩
    | cons c l ih =>
      rw [List.foldl_cons]
      split
      · next hc =>
        have a := ih hs
        refine ⟨a.size, fun i j => ?_⟩
        rw [a.edge]
        simp only [List.mem_cons, Prod.ext_iff]
        grind
      · next hc =>
        have a₁ := Edges.adds_push hs (num c.1 - 1) (num c.2 - 1)
        have a := ih a₁.size
        refine ⟨a.size, fun i j => ?_⟩
        rw [a.edge, a₁.edge]
        simp only [List.mem_cons, Prod.ext_iff]
        grind

/-- It gives up only on input with an id out of range. -/
theorem Facts.everywhere?_none (h : f.everywhere? num g = none) : ¬ f.WF := by
  intro wf
  unfold Facts.everywhere? at h
  split at h
  · cases h
  · obtain ⟨a, b, hr, hn⟩ := Rel2.fold?_none h
    exact hn (wf.subset_everywhere a b hr)

/-- Related at some point: by a row, or everywhere if there is a point at all. -/
theorem Facts.subsetBase_some {a b : Nat} : (∃ p, Spec.SubsetBase f a b p) ↔
    (∃ p, f.subset_base.Has a b p) ∨ f.subset_everywhere.Has a b ∧ 0 < f.nPoints := by
  constructor
  · rintro ⟨p, h | ⟨h, hp⟩⟩
    · exact .inl ⟨p, h⟩
    · exact .inr ⟨h, Nat.zero_lt_of_lt hp⟩
  · rintro (⟨p, h⟩ | ⟨h, hp⟩)
    · exact ⟨p, .inl h⟩
    · exact ⟨0, .inr ⟨h, hp⟩⟩

/-- `static?` returns the static graph. -/
theorem Facts.static?_some (h : f.static? = some g) :
    g.Is f.nOrigins f.nOrigins (fun a b => a ≠ b ∧ ∃ p, Spec.SubsetBase f a b p) := by
  simp only [Facts.static?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Array.emptyWithCapacity_eq] at h
  obtain ⟨g₁, h₁, h⟩ := h
  have ⟨a₁, hr₁⟩ := Facts.everywhere?_some rfl h₁
  have ⟨a, hr⟩ := Rel3.static?_some a₁.size h
  refine ⟨a.size, fun x y => ?_, fun x y h => ?_⟩
  · rw [a.edge, a₁.edge, Facts.subsetBase_some]
    simp only [Edges.not_edge_nil, false_or, Nat.add_right_cancel_iff]
    grind
  · obtain ⟨_, p, h | ⟨h, hp⟩⟩ := h
    · exact hr x y p h
    · exact hr₁ x y h (Nat.zero_lt_of_lt hp)

/-- It gives up only on input with an id out of range. -/
theorem Facts.static?_none (h : f.static? = none) : ¬ f.WF := by
  intro wf
  simp only [Facts.static?, Option.bind_eq_bind, Array.emptyWithCapacity_eq,
    Option.bind_eq_none_iff] at h
  match h₁ : f.everywhere? (· + 1) { src := #[], dst := #[] } with
  | none => exact Facts.everywhere?_none h₁ wf
  | some g₁ =>
    obtain ⟨a, b, p, hr, hn⟩ := Rel3.static?_none (Facts.everywhere?_some rfl h₁).1.size (h g₁ h₁)
    have := wf.subset_base a b p hr
    exact hn ⟨this.1, this.2.1⟩

/-- `base?` returns `subset_base`, cut down to the numbered origins. -/
theorem Facts.base?_some {B : Base} (h : f.base? kx = some B) :
    B.Is (Spec.SubsetBase f) f.nPoints kx ∧ ∀ a b p, Spec.SubsetBase f a b p → p < f.nPoints := by
  simp only [Facts.base?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨g₁, h₁, h⟩ := h
  have ⟨a₁, _⟩ := Facts.everywhere?_some rfl h₁
  have ⟨ok, he, hr⟩ := Rel3.base?_some a₁.size h
  refine ⟨⟨ok.sizeAll, ok.sizeDst, ok.sizeAt, fun i j p hp => (he i j p hp).trans ?_⟩, ?_⟩
  · simp only [a₁.edge, Edges.not_edge_nil, false_or, Spec.SubsetBase]
    grind
  · rintro a b p (h | ⟨_, hp⟩)
    · exact (hr a b p h).2.2
    · exact hp

/-- It gives up only on input with an id out of range. -/
theorem Facts.base?_none (h : f.base? kx = none) : ¬ f.WF := by
  intro wf
  simp only [Facts.base?, Option.bind_eq_bind, Option.bind_eq_none_iff] at h
  match h₁ : f.everywhere? (rd kx) { src := #[], dst := #[] } with
  | none => exact Facts.everywhere?_none h₁ wf
  | some g₁ =>
    obtain ⟨a, b, p, hr, hn⟩ := Rel3.base?_none (Facts.everywhere?_some rfl h₁).1.size (h g₁ h₁)
    exact hn (wf.subset_base a b p hr)

/-! ## Written out

rustc gives the official engine a single table, in which a pair that holds everywhere has a row for
every point. The two inputs have the same errors. -/

section
open Spec
variable {f' : Facts} {a b l m p v : Nat}

/-- `f` and `f'` are about the same function, but may differ in what they say about loans, and in how they
say what they say about subsets. What is shown below in one direction holds in the other as well. -/
structure Facts.Alike (f f' : Facts) : Prop where
  universal_region : f.universal_region = f'.universal_region
  cfg_edge : f.cfg_edge = f'.cfg_edge
  var_used_at : f.var_used_at = f'.var_used_at
  var_defined_at : f.var_defined_at = f'.var_defined_at
  var_dropped_at : f.var_dropped_at = f'.var_dropped_at
  use_of_var_derefs_origin : f.use_of_var_derefs_origin = f'.use_of_var_derefs_origin
  drop_of_var_derefs_origin : f.drop_of_var_derefs_origin = f'.drop_of_var_derefs_origin
  child_path : f.child_path = f'.child_path
  path_is_var : f.path_is_var = f'.path_is_var
  path_assigned_at_base : f.path_assigned_at_base = f'.path_assigned_at_base
  path_moved_at_base : f.path_moved_at_base = f'.path_moved_at_base
  path_accessed_at_base : f.path_accessed_at_base = f'.path_accessed_at_base
  known_placeholder_subset : f.known_placeholder_subset = f'.known_placeholder_subset
  subset : ∀ a b p, SubsetBase f a b p ↔ SubsetBase f' a b p

namespace Facts.Alike

theorem symm (e : f.Alike f') : f'.Alike f :=
  ⟨e.1.symm, e.2.symm, e.3.symm, e.4.symm, e.5.symm, e.6.symm, e.7.symm, e.8.symm, e.9.symm,
    e.10.symm, e.11.symm, e.12.symm, e.13.symm, fun a b p => (e.subset a b p).symm⟩

theorem ancestor (e : f.Alike f') (h : AncestorPath f a m) : AncestorPath f' a m := by
  induction h with
  | base h => exact .base (e.child_path ▸ h)
  | step _ h ih => exact .step ih (e.child_path ▸ h)

theorem moved (e : f.Alike f') (h : PathMovedAt f m p) : PathMovedAt f' m p := by
  induction h with
  | base h => exact .base (e.path_moved_at_base ▸ h)
  | child _ h ih => exact .child ih (e.ancestor h)

theorem assigned (e : f.Alike f') (h : PathAssignedAt f m p) : PathAssignedAt f' m p := by
  induction h with
  | base h => exact .base (e.path_assigned_at_base ▸ h)
  | child _ h ih => exact .child ih (e.ancestor h)

theorem accessed (e : f.Alike f') (h : PathAccessedAt f m p) : PathAccessedAt f' m p := by
  induction h with
  | base h => exact .base (e.path_accessed_at_base ▸ h)
  | child _ h ih => exact .child ih (e.ancestor h)

theorem beginsWithVar (e : f.Alike f') (h : PathBeginsWithVar f m v) : PathBeginsWithVar f' m v := by
  induction h with
  | base h => exact .base (e.path_is_var ▸ h)
  | child _ h ih => exact .child ih (e.ancestor h)

theorem init (e : f.Alike f') (h : PathMaybeInitializedOnExit f m p) :
    PathMaybeInitializedOnExit f' m p := by
  induction h with
  | base h => exact .base (e.assigned h)
  | step _ he hn ih => exact .step ih (e.cfg_edge ▸ he) fun h => hn (e.symm.moved h)

theorem uninit (e : f.Alike f') (h : PathMaybeUninitializedOnExit f m p) :
    PathMaybeUninitializedOnExit f' m p := by
  induction h with
  | base h => exact .base (e.moved h)
  | step _ he hn ih => exact .step ih (e.cfg_edge ▸ he) fun h => hn (e.symm.assigned h)

theorem varInit (e : f.Alike f') (h : VarMaybePartlyInitializedOnExit f v p) :
    VarMaybePartlyInitializedOnExit f' v p :=
  have ⟨m, hi, hv⟩ := h; ⟨m, e.init hi, e.beginsWithVar hv⟩

theorem varLive (e : f.Alike f') (h : VarLiveOnEntry f v p) : VarLiveOnEntry f' v p := by
  induction h with
  | base h => exact .base (e.var_used_at ▸ h)
  | step _ he hn ih => exact .step ih (e.cfg_edge ▸ he) (e.var_defined_at ▸ hn)

theorem varDropLive (e : f.Alike f') (h : VarDropLiveOnEntry f v p) : VarDropLiveOnEntry f' v p := by
  induction h with
  | base h hi =>
    exact have ⟨q, hq, he⟩ := hi
      .base (e.var_dropped_at ▸ h) ⟨q, e.varInit hq, e.cfg_edge ▸ he⟩
  | step _ he hn hi ih => exact .step ih (e.cfg_edge ▸ he) (e.var_defined_at ▸ hn) (e.varInit hi)

theorem live (e : f.Alike f') (h : OriginLiveOnEntry f a p) : OriginLiveOnEntry f' a p :=
  match h with
  | .inl ⟨v, hv, h⟩ => .inl ⟨v, e.varDropLive hv, e.drop_of_var_derefs_origin ▸ h⟩
  | .inr (.inl ⟨v, hv, h⟩) => .inr (.inl ⟨v, e.varLive hv, e.use_of_var_derefs_origin ▸ h⟩)
  | .inr (.inr ⟨h, q, hq⟩) => .inr (.inr ⟨e.universal_region ▸ h, q, e.cfg_edge ▸ hq⟩)

theorem known (e : f.Alike f') (h : KnownPlaceholderSubset f a b) : KnownPlaceholderSubset f' a b := by
  induction h with
  | base h => exact .base (e.known_placeholder_subset ▸ h)
  | step _ h ih => exact .step ih (e.known_placeholder_subset ▸ h)

theorem subset_trans (e : f.Alike f') (h : Subset f a b p) : Subset f' a b p := by
  induction h with
  | base h => exact .base ((e.subset ..).1 h)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | step _ he h₁ h₂ ih => exact .step ih (e.cfg_edge ▸ he) (e.live h₁) (e.live h₂)

theorem subsetError (e : f.Alike f') (h : SubsetError f a b p) : SubsetError f' a b p :=
  have ⟨h, ha, hb, hk, hne⟩ := h
  ⟨e.subset_trans h, e.universal_region ▸ ha, e.universal_region ▸ hb, fun h => hk (e.symm.known h),
    hne⟩

theorem moveError (e : f.Alike f') (h : MoveError f m p) : MoveError f' m p :=
  have ⟨q, hu, he, ha⟩ := h; ⟨q, e.uninit hu, e.cfg_edge ▸ he, e.accessed ha⟩

end Facts.Alike

/-- `f` and `f'` say the same about loan `l`. -/
structure Facts.SameLoan (f f' : Facts) (l : Nat) : Prop where
  issued : ∀ o p, f.loan_issued_at.Has o l p ↔ f'.loan_issued_at.Has o l p
  killed : ∀ p, f.loan_killed_at.Has l p ↔ f'.loan_killed_at.Has l p
  invalidated : ∀ p, f.loan_invalidated_at.Has p l ↔ f'.loan_invalidated_at.Has p l

theorem Facts.SameLoan.symm (h : f.SameLoan f' l) : f'.SameLoan f l :=
  ⟨fun o p => (h.issued o p).symm, fun p => (h.killed p).symm, fun p => (h.invalidated p).symm⟩

theorem Facts.Alike.contains (e : f.Alike f') (hi : ∀ o p, f.loan_issued_at.Has o l p → f'.loan_issued_at.Has o l p)
    (hk : ∀ p, f'.loan_killed_at.Has l p → f.loan_killed_at.Has l p)
    (h : OriginContainsLoanOnEntry f a l p) : OriginContainsLoanOnEntry f' a l p := by
  induction h with
  | base h => exact .base (hi _ _ h)
  | subset _ h ih => exact .subset (ih hi hk) (e.subset_trans h)
  | step _ hn he h ih => exact .step (ih hi hk) (fun h => hn (hk _ h)) (e.cfg_edge ▸ he) (e.live h)

/-- Nothing else matters for the errors about this loan. -/
theorem Facts.Alike.loanError (e : f.Alike f') (s : f.SameLoan f' l) (h : LoanError f l p) :
    LoanError f' l p :=
  have ⟨hi, o, hc, hl⟩ := h
  ⟨(s.invalidated p).1 hi, o, e.contains (fun o p => (s.issued o p).1) (fun p => (s.killed p).2) hc, e.live hl⟩

/-- An empty table has no row. -/
theorem Rel2.not_has_empty : ¬ (⟨.empty⟩ : Rel2).Has a b := by
  rintro ⟨_, h, _⟩
  simp [Rel2.rows] at h

/-- If `t` has exactly the rows that the two tables of `f` stand for, then a correct answer for `f`
is one for the input with the single table `t`. -/
theorem Output.Correct.written_out {out : Output} {t : Rel3}
    (ht : ∀ a b p, t.Has a b p ↔ SubsetBase f a b p) (h : out.Correct f) :
    out.Correct { f with subset_base := t, subset_everywhere := ⟨.empty⟩ } := by
  have e : f.Alike { f with subset_base := t, subset_everywhere := ⟨.empty⟩ } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a b p => by
      rw [← ht]
      exact ⟨.inl, fun h => h.elim id fun ⟨h, _⟩ => absurd h Rel2.not_has_empty⟩⟩
  have s : ∀ l, f.SameLoan { f with subset_base := t, subset_everywhere := ⟨.empty⟩ } l :=
    fun l => ⟨fun _ _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩
  exact ⟨fun l p => (h.loan l p).trans ⟨e.loanError (s l), e.symm.loanError (s l).symm⟩,
    fun a b p => (h.subset a b p).trans ⟨e.subsetError, e.symm.subsetError⟩,
    fun m p => (h.move m p).trans ⟨e.moveError, e.symm.moveError⟩⟩
end

end VP
