/-
# Loans that the quick check leaves open

If an access may conflict with a loan, then only the exact checker can tell whether it is an error. But
this says nothing about the other loans. So the quick check still gets an outline, as if this loan did
not exist, and the exact checker gets facts that are only about such *open* loans.

Both answers together are the answer for the function, because the rules for one loan never ask about
another one. That is what this file proves.
-/
import VP.AlphaCheck
import VP.QuickScope

namespace VP
open Spec

variable {f f' : Facts} {d : Directions} {l p : Nat} {S : Nat → Prop}

/-! ## Polonius alpha, for one loan -/

namespace Alpha

theorem reaches_alike (e : f.Alike f') (s : f.SameLoan f' l) {o : Nat} (h : Reaches f d l o p) :
    Reaches f' d l o p := by
  induction h with
  | issue h => exact .issue ((s.issued ..).1 h)
  | subset _ h ih => exact .subset ih ((e.subset ..).1 h)
  | forward _ he h hd ih =>
    exact .forward ih (e.cfg_edge ▸ he) (e.live h) fun h => e.universal_region ▸ hd h
  | backward _ he h hd hu ih =>
    exact .backward ih (e.cfg_edge ▸ he) (e.live h) hd (e.universal_region ▸ hu)

theorem live_alike (e : f.Alike f') (s : f.SameLoan f' l) (h : Live f d l p) : Live f' d l p :=
  have ⟨o, hr, h⟩ := h; ⟨o, reaches_alike e s hr, e.live h⟩

theorem inScope_alike (e : f.Alike f') (s : f.SameLoan f' l) (h : InScope f d l p) :
    InScope f' d l p := by
  induction h with
  | issue h hk he hl =>
    exact .issue ((s.issued ..).1 h) (fun h => hk ((s.killed _).2 h)) (e.cfg_edge ▸ he)
      (live_alike e s hl)
  | step _ hk he hl ih =>
    exact .step ih (fun h => hk ((s.killed _).2 h)) (e.cfg_edge ▸ he) (live_alike e s hl)

theorem bothError_alike (e : f.Alike f') (s : f.SameLoan f' l) (h : BothError f d l p) :
    BothError f' d l p :=
  have ⟨h, hi, hs⟩ := h; ⟨e.loanError s h, (s.invalidated p).1 hi, inScope_alike e s hs⟩

end Alpha

/-! ## All loans -/

/-- `f'` says the same as `f`, but only about the loans in `S`. -/
structure Facts.Only (f : Facts) (S : Nat → Prop) (f' : Facts) : Prop where
  alike : f.Alike f'
  issued : ∀ o l p, f'.loan_issued_at.Has o l p ↔ S l ∧ f.loan_issued_at.Has o l p
  killed : ∀ l p, f'.loan_killed_at.Has l p ↔ S l ∧ f.loan_killed_at.Has l p
  invalidated : ∀ p l, f'.loan_invalidated_at.Has p l ↔ S l ∧ f.loan_invalidated_at.Has p l

theorem Facts.Only.sameLoan (h : f.Only S f') (hl : S l) : f.SameLoan f' l :=
  ⟨fun o p => by simp [h.issued, hl], fun p => by simp [h.killed, hl],
    fun p => by simp [h.invalidated, hl]⟩

/-- **What vp-rustc says about a function with open loans.** Let `f` be the facts of the function, and `S`
its open loans. If the quick check accepts an outline of the function without these, and the exact checker
gets the facts about nothing but these, then what the exact checker lists are the errors in `f`. -/
theorem split_correct {f₁ f₂ : Facts} {c : Outline} {conditions : Bool} {out : Output}
    (h₁ : f.Only (fun l => ¬ S l) f₁) (hc : c.Describes f₁) (ha : Quick.accept c conditions = true)
    (h₂ : f.Only S f₂) (ho : Alpha.checkBoth f₂ d = some out) :
    (∀ l p, (l, p) ∈ out.loanErrors ↔ Alpha.BothError f d l p) ∧
      (∀ a b p, (a, b, p) ∈ out.subsetErrors ↔ SubsetError f a b p) ∧
      ∀ m p, (m, p) ∈ out.moveErrors ↔ MoveError f m p := by
  obtain ⟨loan, subset, move⟩ := Alpha.checkBoth_correct ho
  refine ⟨fun l p => (loan l p).trans ⟨fun h => ?_, fun h => ?_⟩,
    fun a b p => (subset a b p).trans ⟨h₂.alike.symm.subsetError, h₂.alike.subsetError⟩,
    fun m p => (move m p).trans ⟨h₂.alike.symm.moveError, h₂.alike.moveError⟩⟩
  · have hl := ((h₂.invalidated ..).1 h.1.1).1
    exact Alpha.bothError_alike h₂.alike.symm (h₂.sameLoan hl).symm h
  · by_cases hl : S l
    · exact Alpha.bothError_alike h₂.alike (h₂.sameLoan hl) h
    · exact absurd (h₁.alike.loanError (h₁.sameLoan hl) h.1) ((Quick.accept_sound hc ha).1 l p)

end VP
