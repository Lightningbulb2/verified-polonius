/-
# What vp-rustc says about a function that the quick check does not accept

The quick check only accepts functions without errors. For the others, it says what may be wrong: some accesses to
borrowed places, and some relations between universal regions. It leaves these accesses out of the outline, and accepts
the rest: so there is no other error (`suspected`, `accept_sound`). The exact checker has the last word about these:

* If it finds all suspected errors of a loan in an excerpt of the function, then these are the errors of this loan
  (`errors_confirmed`). The same goes for the undeclared relations (`relations_confirmed`).
* Otherwise, what it finds there is an error (`error_confirmed`). For the accesses that are left, it gets everything
  that their loans can get to (`errors_correct`). The same goes for the relations (`relations_correct`).

All of this together is the answer for the function, because the rules for one loan never ask about another one.
-/
import VP.Excerpt
import VP.Part
import VP.QuickScope

namespace VP
open Spec

variable {f f₁ f₂ : Facts} {d d' : Directions} {c : Outline} {conditions : Bool} {out : Output} {l p : Nat}
  {E A Found : Nat → Nat → Prop} {S O : Nat → Prop} {pos : Nat → Nat}

/-- `f'` says the same as `f`, but not that the accesses in `E` conflict with a loan. -/
structure Facts.Except (f : Facts) (E : Nat → Nat → Prop) (f' : Facts) : Prop where
  alike : f.Alike f'
  issued : f.loan_issued_at = f'.loan_issued_at
  killed : f.loan_killed_at = f'.loan_killed_at
  invalidated : ∀ p l, f'.loan_invalidated_at.Has p l ↔ f.loan_invalidated_at.Has p l ∧ ¬ E l p

/-- If the quick check accepts an outline of the function without some of the conflicts, then there is no other
illegal access. -/
theorem suspected (h₁ : f.Except E f₁) (hc : c.Describes f₁) (ha : Quick.accept c conditions = true)
    (h : LoanError f l p) : E l p :=
  Classical.byContradiction fun he =>
    have ⟨hi, o, ho, hl⟩ := h
    (Quick.accept_sound hc ha).1 l p ⟨(h₁.invalidated p l).2 ⟨hi, he⟩, o,
      h₁.alike.contains (fun _ _ h => h₁.issued ▸ h) (fun _ h => h₁.killed ▸ h) ho, h₁.alike.live hl⟩

/-- **Illegal accesses.** If the exact checker finds everything that is suspected about loan `l` in an excerpt of the
function, then that is what is wrong. -/
theorem errors_confirmed (h₁ : f.Except E f₁) (hc : c.Describes f₁) (ha : Quick.accept c conditions = true)
    (h₂ : f.Excerpt O pos f₂) (hd : d.Part O d') (ho : Alpha.checkBoth f₂ d' = some out)
    (all : ∀ p, E l p → ∃ p', pos p' = p ∧ (l, p') ∈ out.loanErrors) (p : Nat) :
    (∃ p', pos p' = p ∧ (l, p') ∈ out.loanErrors) ↔ Alpha.BothError f d l p := by
  constructor
  · rintro ⟨p, rfl, h⟩
    exact h₂.bothError hd (((Alpha.checkBoth_correct ho).1 l p).1 h)
  · exact fun h => all p (suspected h₁ hc ha h.1)

/-- **What it finds in an excerpt is an error,** also if that is not all that is suspected. -/
theorem error_confirmed (h₂ : f.Excerpt O pos f₂) (hd : d.Part O d') (ho : Alpha.checkBoth f₂ d' = some out)
    (h : (l, p) ∈ out.loanErrors) : Alpha.BothError f d l (pos p) :=
  h₂.bothError hd (((Alpha.checkBoth_correct ho).1 l p).1 h)

/-- For the rest, here the accesses in `A` to the loans in `S`, it gets the part of the function that matters for them.
What it has `Found` in excerpts and what it finds there is together what is wrong. -/
theorem errors_correct (h₁ : f.Except E f₁) (hc : c.Describes f₁) (ha : Quick.accept c conditions = true)
    (hf : ∀ l p, Found l p → Alpha.BothError f d l p) (all : ∀ p, E l p → Found l p ∨ S l ∧ A l p)
    (h₂ : f.Part S A O pos f₂) (hd : d.Part O d') (ho : Alpha.checkBoth f₂ d' = some out) (p : Nat) :
    (Found l p ∨ ∃ p', pos p' = p ∧ (l, p') ∈ out.loanErrors) ↔ Alpha.BothError f d l p := by
  simp only [(Alpha.checkBoth_correct ho).1, h₂.bothError_iff hd]
  constructor
  · exact fun h => h.elim (hf l p) (·.2.2)
  · exact fun h => (all p (suspected h₁ hc ha h.1)).imp_right fun ⟨hs, ha⟩ => ⟨hs, ha, h⟩

/-- **Undeclared relations.** If the exact checker finds everything that is suspected in an excerpt, then these are the
undeclared relations. (rustc does not ask where they are needed.) -/
theorem relations_confirmed (h₁ : f.Except E f₁) (hc : c.Describes f₁) (ha : Quick.accept c true = true)
    (h₂ : f.Excerpt O pos f₂) (ho : Alpha.checkBoth f₂ d' = some out)
    (all : ∀ a b, c.Condition a b → ∃ p, (a, b, p) ∈ out.subsetErrors) (a b : Nat) :
    (∃ p, (a, b, p) ∈ out.subsetErrors) ↔ ∃ p, SubsetError f a b p := by
  constructor
  · exact fun ⟨p, h⟩ => ⟨pos p, h₂.subsetError (((Alpha.checkBoth_correct ho).2.1 a b p).1 h)⟩
  · exact fun ⟨p, h⟩ => all a b ((Quick.accept_sound hc ha).2 a b p (h₁.alike.subsetError h)).2

/-- Otherwise it gets a part with all universal regions and all points. -/
theorem relations_correct (h₂ : f.Part S A O pos f₂) (hu : ∀ o, f.universal_region.Has o → O o)
    (hp : ∀ p, ∃ p', pos p' = p) (ho : Alpha.checkBoth f₂ d' = some out) (a b p : Nat) :
    (∃ p', pos p' = p ∧ (a, b, p') ∈ out.subsetErrors) ↔ SubsetError f a b p := by
  simp only [(Alpha.checkBoth_correct ho).2.1]
  constructor
  · rintro ⟨p, rfl, h⟩
    exact h₂.subsetError_of h
  · intro h
    have ⟨p, hp⟩ := hp p
    cases hp
    exact ⟨p, rfl, h₂.subsetError_to (hu a h.2.1) h⟩

/-- And if the quick check accepts without conditions, then all relations are declared. -/
theorem no_relations (h₁ : f.Except E f₁) (hc : c.Describes f₁) (ha : Quick.accept c = true) (a b p : Nat) :
    ¬ SubsetError f a b p := fun h =>
  Bool.noConfusion ((Quick.accept_sound hc ha).2 a b p (h₁.alike.subsetError h)).1

end VP
