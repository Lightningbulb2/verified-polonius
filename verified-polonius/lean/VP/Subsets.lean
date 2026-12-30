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
variable {t : Rel3} {e : Rel2} {a b l m p v : Nat}

/-- `f` with other tables for `subset_base`. Doing it twice can restore `f`, so what is shown below
in one direction holds in the other as well. -/
abbrev Facts.swap (f : Facts) (t : Rel3) (e : Rel2) : Facts :=
  { f with subset_base := t, subset_everywhere := e }

theorem swap_ancestor (h : AncestorPath f a m) : AncestorPath (f.swap t e) a m := by
  induction h with
  | base h => exact .base h
  | step _ h ih => exact .step ih h

theorem swap_moved (h : PathMovedAt f m p) : PathMovedAt (f.swap t e) m p := by
  induction h with
  | base h => exact .base h
  | child _ h ih => exact .child ih (swap_ancestor h)

theorem swap_assigned (h : PathAssignedAt f m p) : PathAssignedAt (f.swap t e) m p := by
  induction h with
  | base h => exact .base h
  | child _ h ih => exact .child ih (swap_ancestor h)

theorem swap_accessed (h : PathAccessedAt f m p) : PathAccessedAt (f.swap t e) m p := by
  induction h with
  | base h => exact .base h
  | child _ h ih => exact .child ih (swap_ancestor h)

theorem swap_beginsWithVar (h : PathBeginsWithVar f m v) : PathBeginsWithVar (f.swap t e) m v := by
  induction h with
  | base h => exact .base h
  | child _ h ih => exact .child ih (swap_ancestor h)

theorem swap_init (h : PathMaybeInitializedOnExit f m p) :
    PathMaybeInitializedOnExit (f.swap t e) m p := by
  induction h with
  | base h => exact .base (swap_assigned h)
  | step _ he hn ih => exact .step ih he fun h => hn (swap_moved (f := f.swap t e) h)

theorem swap_uninit (h : PathMaybeUninitializedOnExit f m p) :
    PathMaybeUninitializedOnExit (f.swap t e) m p := by
  induction h with
  | base h => exact .base (swap_moved h)
  | step _ he hn ih => exact .step ih he fun h => hn (swap_assigned (f := f.swap t e) h)

theorem swap_varInit (h : VarMaybePartlyInitializedOnExit f v p) :
    VarMaybePartlyInitializedOnExit (f.swap t e) v p :=
  have ⟨m, hi, hv⟩ := h; ⟨m, swap_init hi, swap_beginsWithVar hv⟩

theorem swap_varLive (h : VarLiveOnEntry f v p) : VarLiveOnEntry (f.swap t e) v p := by
  induction h with
  | base h => exact .base h
  | step _ he hn ih => exact .step ih he hn

theorem swap_varDropLive (h : VarDropLiveOnEntry f v p) : VarDropLiveOnEntry (f.swap t e) v p := by
  induction h with
  | base h hi => exact have ⟨q, hq, he⟩ := hi; .base h ⟨q, swap_varInit hq, he⟩
  | step _ he hn hi ih => exact .step ih he hn (swap_varInit hi)

theorem swap_live (h : OriginLiveOnEntry f a p) : OriginLiveOnEntry (f.swap t e) a p :=
  match h with
  | .inl ⟨v, hv, h⟩ => .inl ⟨v, swap_varDropLive hv, h⟩
  | .inr (.inl ⟨v, hv, h⟩) => .inr (.inl ⟨v, swap_varLive hv, h⟩)
  | .inr (.inr h) => .inr (.inr h)

theorem swap_known (h : KnownPlaceholderSubset f a b) : KnownPlaceholderSubset (f.swap t e) a b := by
  induction h with
  | base h => exact .base h
  | step _ h ih => exact .step ih h

theorem swap_subset (hs : ∀ a b p, SubsetBase f a b p → SubsetBase (f.swap t e) a b p)
    (h : Subset f a b p) : Subset (f.swap t e) a b p := by
  induction h with
  | base h => exact .base (hs _ _ _ h)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | step _ he h₁ h₂ ih => exact .step ih he (swap_live h₁) (swap_live h₂)

theorem swap_contains (hs : ∀ a b p, SubsetBase f a b p → SubsetBase (f.swap t e) a b p)
    (h : OriginContainsLoanOnEntry f a l p) : OriginContainsLoanOnEntry (f.swap t e) a l p := by
  induction h with
  | base h => exact .base h
  | subset _ h ih => exact .subset ih (swap_subset hs h)
  | step _ hk he h ih => exact .step ih hk he (swap_live h)

theorem swap_loanError (hs : ∀ a b p, SubsetBase f a b p → SubsetBase (f.swap t e) a b p)
    (h : LoanError f l p) : LoanError (f.swap t e) l p :=
  have ⟨hi, o, hc, hl⟩ := h; ⟨hi, o, swap_contains hs hc, swap_live hl⟩

theorem swap_subsetError (hs : ∀ a b p, SubsetBase f a b p → SubsetBase (f.swap t e) a b p)
    (h : SubsetError f a b p) : SubsetError (f.swap t e) a b p :=
  have ⟨h, ha, hb, hk, hne⟩ := h
  ⟨swap_subset hs h, ha, hb, fun h => hk (swap_known (f := f.swap t e) h), hne⟩

theorem swap_moveError (h : MoveError f m p) : MoveError (f.swap t e) m p :=
  have ⟨q, hu, he, ha⟩ := h; ⟨q, swap_uninit hu, he, swap_accessed ha⟩

/-- An empty table has no row. -/
theorem Rel2.not_has_empty : ¬ (⟨.empty⟩ : Rel2).Has a b := by
  rintro ⟨_, h, _⟩
  simp [Rel2.rows] at h

/-- If `t` has exactly the rows that the two tables of `f` stand for, then a correct answer for `f`
is one for the input with the single table `t`. -/
theorem Output.Correct.written_out {out : Output} (ht : ∀ a b p, t.Has a b p ↔ SubsetBase f a b p)
    (h : out.Correct f) : out.Correct (f.swap t ⟨.empty⟩) := by
  have hs : ∀ a b p, SubsetBase (f.swap t ⟨.empty⟩) a b p ↔ SubsetBase f a b p := fun a b p => by
    rw [← ht]
    exact ⟨fun h => h.elim id fun ⟨h, _⟩ => absurd h Rel2.not_has_empty, .inl⟩
  refine ⟨fun l p => (h.loan l p).trans ⟨?_, ?_⟩, fun a b p => (h.subset a b p).trans ⟨?_, ?_⟩,
    fun m p => (h.move m p).trans ⟨swap_moveError, swap_moveError (f := f.swap t ⟨.empty⟩)⟩⟩
  · exact swap_loanError fun a b p => (hs a b p).2
  · exact swap_loanError (f := f.swap t ⟨.empty⟩) fun a b p => (hs a b p).1
  · exact swap_subsetError fun a b p => (hs a b p).2
  · exact swap_subsetError (f := f.swap t ⟨.empty⟩) fun a b p => (hs a b p).1
end

end VP
