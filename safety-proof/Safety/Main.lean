/-
# The theorem

If the rules of Polonius find no illegal access in any function of a program, and every relation between the lifetimes
of a signature that a function needs is declared there, then the program never accesses freed memory, and its references
never lead to something that was moved away or dropped. And no box is ever inside of itself, so that dropping a value
comes to an end. If a second check succeeds for each function, too, then the program never uses a variable without a
value. If a third one succeeds, then it never looks into the wrong variant of an enum. All three together say that the program
never goes wrong at all: each step gives a next one, or the program is at its end.

* The program and what it does: `Safety/Lang.lean`.
* The facts that the rules work on: `Safety/Facts.lean`. There is one set of facts for each function. Of the functions
  that it calls, it contains only the signature.
* The rules, in `verified-polonius`: `VP/Spec.lean` has the official ones, `VP/Alpha.lean` those of
  `-Zpolonius=next`. `BothError` is an access that both forbid because of the same loan. `vp-rustc` reports only
  these. `SubsetError` is a relation between lifetimes of the signature that is not declared.
* The second check: `Safety/Gaps.lean`. The third one: `Safety/Variants.lean`. Nobody has to trust them.
-/
import Safety.Run
import Safety.Instance
import VP.AlphaCheck

namespace Safety

/-- What is proved about each step of a program that the rules accept. The theorems below have the parts of it. -/
theorem accepted_step {K : Crate} (valid : K.valid = true)
    (accepted : ∀ F ∈ K, ∀ loan point, ¬ VP.Alpha.BothError (F.facts K) F.directions loan point)
    (declared : ∀ F ∈ K, ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point) (sol : Nat → Node → Option Gaps)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) {e : Err} (h : m.step K = .error e) :
    Allowed (K.Fills sol) (K ≠ [] ∧ K.Tests) e := by
  have hK : ∀ F ∈ K, F.Accepted K := by
    intro F hF
    have := List.all_eq_true.1 valid F hF
    simp only [Fn.valid, Bool.and_eq_true] at this
    exact ⟨this.1.1, Fn.inRange.ranges this.1.2, this.2, accepted F hF, declared F hF⟩
  cases hm : K[0]? with
  | none =>
    -- there is no `main`
    have stuck : (K.start inputs).step K = .error .invalid := by simp only [Machine.step, Crate.start, hm]
    have : m = K.start inputs := by
      clear h
      induction reached with
      | refl => rfl
      | step _ h ih => rw [ih, stuck] at h; cases h
    rw [this, stuck] at h
    cases h
    exact ⟨by simp [Bad], by simp, fun v => absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 (List.getElem?_eq_none_iff.1 hm))) v.1⟩
  | some F =>
    have inv : MachineInv K sol m := by
      clear h
      induction reached with
      | refl => exact start_machine hK sol inputs hm
      | step _ h ih =>
        have := machine_step hK ih
        rw [h] at this; exact this
    have := machine_step hK inv
    rw [h] at this
    exact ⟨this.1, this.2.1, fun v => this.2.2 v.2⟩

/-- Main theorem. Take a program that is well typed. In each of its functions the two rule sets have no error in common,
and there is no undeclared relation between lifetimes. Run it with any inputs, for any number of steps: the next step
does not access or free a freed cell, it does not follow a reference to a place whose value was moved away or dropped,
and where it goes through all boxes of a value, this comes to an end. -/
theorem accepted_safe {K : Crate} (valid : K.valid = true)
    (accepted : ∀ F ∈ K, ∀ loan point, ¬ VP.Alpha.BothError (F.facts K) F.directions loan point)
    (declared : ∀ F ∈ K, ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) :
    m.step K ≠ .error .freed ∧ m.step K ≠ .error .gone ∧ m.step K ≠ .error .loop := by
  have step : ∀ {e}, m.step K = .error e → ¬ Bad e := fun h =>
    (accepted_step valid accepted declared (fun _ _ => none) inputs reached h).1
  exact ⟨fun h => step h (by simp [Bad]), fun h => step h (by simp [Bad]), fun h => step h (by simp [Bad])⟩

/-- **No value is missing.** If the check in `Safety/Gaps.lean` succeeds for each function, too, then the program never uses
a variable, or something that a variable owns, that has no value: because it was never assigned, or because the value was
moved away or dropped. No value is passed to `main`, so it must not have parameters. -/
theorem accepted_filled {K : Crate} (valid : K.valid = true) (main : K.main.sig.inputs = [])
    (accepted : ∀ F ∈ K, ∀ loan point, ¬ VP.Alpha.BothError (F.facts K) F.directions loan point)
    (declared : ∀ F ∈ K, ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point)
    (filled : ∀ F ∈ K, ∃ g, F.fills g = true)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) : m.step K ≠ .error .uninit := by
  have some_sol : ∀ f : Nat, ∃ g, ∀ F : Fn, K[f]? = some F → F.fills g = true := by
    intro f
    cases h : K[f]? with
    | none => exact ⟨fun _ => none, fun _ h => by cases h⟩
    | some F =>
      obtain ⟨g, hg⟩ := filled F (List.mem_of_getElem? h)
      exact ⟨g, fun _ h => by cases h; exact hg⟩
  obtain ⟨sol, hsol⟩ := Classical.axiomOfChoice some_sol
  exact fun h => (accepted_step valid accepted declared sol inputs reached h).2.1 ⟨main, hsol _ _⟩ rfl

/-- **No enum is in the wrong variant.** If the check in `Safety/Variants.lean` succeeds for each function, too, then the program
never looks into a variant in which an enum is not, and it never gets to a place that it should not reach (`Instr.unreachable`).
Nor is it ill formed in another way. -/
theorem accepted_tested {K : Crate} (valid : K.valid = true) (main : K ≠ [])
    (accepted : ∀ F ∈ K, ∀ loan point, ¬ VP.Alpha.BothError (F.facts K) F.directions loan point)
    (declared : ∀ F ∈ K, ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point)
    (tested : ∀ F ∈ K, ∃ g, F.tests g = true)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) :
    m.step K ≠ .error .variant ∧ m.step K ≠ .error .invalid := by
  have step : ∀ {e}, m.step K = .error e → ¬ Odd e := fun h =>
    (accepted_step valid accepted declared (fun _ _ => none) inputs reached h).2.2 ⟨main, tested⟩
  exact ⟨fun h => step h (.inl rfl), fun h => step h (.inr rfl)⟩

/-- So it is enough if the official rules find no error. -/
theorem official_safe {K : Crate} (valid : K.valid = true)
    (accepted : ∀ F ∈ K, ∀ loan point, ¬ VP.Spec.LoanError (F.facts K) loan point)
    (declared : ∀ F ∈ K, ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) :
    m.step K ≠ .error .freed ∧ m.step K ≠ .error .gone ∧ m.step K ≠ .error .loop :=
  accepted_safe valid (fun F hF loan point h => accepted F hF loan point h.1) declared inputs reached

/-- It is also enough if the rules of `-Zpolonius=next` find no illegal access. -/
theorem next_safe {K : Crate} (valid : K.valid = true)
    (accepted : ∀ F ∈ K, ∀ loan point, ¬ VP.Alpha.LoanError (F.facts K) F.directions loan point)
    (declared : ∀ F ∈ K, ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) :
    m.step K ≠ .error .freed ∧ m.step K ≠ .error .gone ∧ m.step K ≠ .error .loop :=
  accepted_safe valid (fun F hF loan point h => accepted F hF loan point h.2) declared inputs reached

/-- The same for the facts as rustc makes them, where the types of the parameters and of the result have lifetimes of
their own (see the end of `Safety/Facts.lean`). `F'` is the function with these lifetimes. -/
theorem split_safe {K : Crate} (valid : K.valid = true)
    (accepted : ∀ F ∈ K, ∃ (F' : Fn) (own : List (Region × Region)), F'.splits K own = true ∧
      F'.map (declaredAs own) = F ∧
      (∀ loan point, ¬ VP.Alpha.BothError (F'.splitFacts K own) F'.directions loan point) ∧
      ∀ a b point, ¬ VP.Spec.SubsetError (F'.splitFacts K own) a b point)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) :
    m.step K ≠ .error .freed ∧ m.step K ≠ .error .gone ∧ m.step K ≠ .error .loop := by
  have both : ∀ F ∈ K, (∀ loan point, ¬ VP.Alpha.BothError (F.facts K) F.directions loan point) ∧
      ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point := by
    intro F hF
    obtain ⟨F', own, split, rfl, h₁, h₂⟩ := accepted F hF
    exact Fn.split_accepted split (List.all_eq_true.1 valid _ hF) h₁ h₂
  exact accepted_safe valid (fun F hF => (both F hF).1) (fun F hF => (both F hF).2) inputs reached

theorem no_errors {f : VP.Facts} {d : VP.Directions} {out : VP.Output} (checked : VP.Alpha.checkBoth f d = some out)
    (loans : out.loanErrors = #[]) (subsets : out.subsetErrors = #[]) :
    (∀ loan point, ¬ VP.Alpha.BothError f d loan point) ∧ ∀ a b point, ¬ VP.Spec.SubsetError f a b point := by
  refine ⟨fun loan point h => ?_, fun a b point h => ?_⟩
  · have := ((VP.Alpha.checkBoth_correct checked).1 loan point).2 h
    simp [loans] at this
  · have := ((VP.Alpha.checkBoth_correct checked).2.1 a b point).2 h
    simp [subsets] at this

/-- And it is enough if `checkBoth`, the verified checker in `vp-rustc`, lists neither an illegal access nor an
undeclared relation for any function. -/
theorem checked_safe {K : Crate} (valid : K.valid = true)
    (checked : ∀ F ∈ K, ∃ out, VP.Alpha.checkBoth (F.facts K) F.directions = some out ∧
      out.loanErrors = #[] ∧ out.subsetErrors = #[])
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) :
    m.step K ≠ .error .freed ∧ m.step K ≠ .error .gone ∧ m.step K ≠ .error .loop := by
  refine accepted_safe valid (fun F hF => ?_) (fun F hF => ?_) inputs reached <;>
    obtain ⟨out, checked, loans, subsets⟩ := checked F hF
  · exact (no_errors checked loans subsets).1
  · exact (no_errors checked loans subsets).2

/-- The same for the facts as rustc makes them. -/
theorem split_checked_safe {K : Crate} (valid : K.valid = true)
    (checked : ∀ F ∈ K, ∃ (F' : Fn) (own : List (Region × Region)) (out : VP.Output), F'.splits K own = true ∧
      F'.map (declaredAs own) = F ∧ VP.Alpha.checkBoth (F'.splitFacts K own) F'.directions = some out ∧
      out.loanErrors = #[] ∧ out.subsetErrors = #[])
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) :
    m.step K ≠ .error .freed ∧ m.step K ≠ .error .gone ∧ m.step K ≠ .error .loop := by
  refine split_safe valid (fun F hF => ?_) inputs reached
  obtain ⟨F', own, out, split, same, checked, loans, subsets⟩ := checked F hF
  exact ⟨F', own, split, same, no_errors checked loans subsets⟩

/-! ## The facts that rustc really made, and functions with black boxes -/

/-- The check for one function of a real crate. `r` has what the tool in `extract/` reads from the compiler: the translation
of the function into this language, and rustc's facts. The check succeeds if the translation is well typed, if rustc's facts
contain at least those of `Safety/Facts.lean`, if `checkBoth`, the verified checker in `vp-rustc`, finds no error, if the
function never uses a place that may have no value (`Safety/Gaps.lean`), and if it looks into an enum only where the variant is
certain (`Safety/Variants.lean`). -/
def Real.passes (r : Real) : Bool :=
  r.written.valid r.context && r.generic.clean r.known && r.covered r.context && r.written.filled && r.written.tested &&
    match VP.Alpha.checkBoth r.facts r.directions with
    | some out => out.loanErrors.isEmpty && out.subsetErrors.isEmpty
    | none => false

/-- What the check finds out about a function with black boxes. `C` has the function itself, and those that it calls, of which
only the signatures matter. -/
structure Generic.Good (G : Generic) (C : Crate) : Prop where
  valid : G.fn.valid C = true
  clean : G.clean (fun f => C[f]?.map Fn.sig) = true
  accepted : ∀ loan point, ¬ VP.Alpha.BothError (G.fn.facts C) G.fn.directions loan point
  declared : ∀ a b point, ¬ VP.Spec.SubsetError (G.fn.facts C) a b point
  filled : ∃ g, G.fn.fills g = true
  tested : ∃ g, G.fn.tests g = true

theorem Real.good {r : Real} (passes : r.passes = true) : r.generic.Good r.context := by
  simp only [Real.passes, Bool.and_eq_true] at passes
  obtain ⟨⟨⟨⟨⟨valid, clean⟩, covered⟩, filled⟩, tested⟩, checked⟩ := passes
  cases h : VP.Alpha.checkBoth r.facts r.directions with
  | none => rw [h] at checked; cases checked
  | some out =>
    rw [h] at checked
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at checked
    have h := no_errors h checked.1 checked.2
    have h := r.accepted valid covered h.1 h.2
    exact ⟨valid, clean, h.1, h.2, ⟨fun n => r.written.solve[n]?.join, filled⟩, ⟨fun n => r.written.search[n]?.join, tested⟩⟩

/-- A program that consists of instances of such functions never goes wrong. -/
theorem good_safe {K : Crate} (valid : K.valid = true) (main : ∃ F, K[0]? = some F ∧ F.sig.inputs = [])
    (good : ∀ F ∈ K, ∃ (G : Generic) (C : Crate) (φ : Filling), G.Good C ∧ F = φ.fn G ∧
      φ.fits G K (fun f => C[f]?.map Fn.sig) = true)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) : ∃ next, m.step K = .ok next := by
  have both : ∀ F ∈ K, (∀ loan point, ¬ VP.Alpha.BothError (F.facts K) F.directions loan point) ∧
      ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point := by
    intro F hF
    obtain ⟨G, C, φ, H, rfl, fits⟩ := good F hF
    exact Filling.accepted H.valid (List.all_eq_true.1 valid _ hF) H.clean fits H.accepted H.declared
  have filled : ∀ F ∈ K, ∃ g, F.fills g = true := by
    intro F hF
    obtain ⟨G, C, φ, H, rfl, _⟩ := good F hF
    exact H.filled.imp fun g => Filling.filled
  have tested : ∀ F ∈ K, ∃ g, F.tests g = true := by
    intro F hF
    obtain ⟨G, C, φ, H, rfl, _⟩ := good F hF
    exact H.tested.imp fun g => Filling.tested
  have accepted := fun F hF => (both F hF).1
  have declared := fun F hF => (both F hF).2
  obtain ⟨M, first, params⟩ := main
  have main : K.main.sig.inputs = [] := by simp [Crate.main, first, params]
  have some : K ≠ [] := by rintro rfl; cases first
  have ⟨freed, gone, loop⟩ := accepted_safe valid accepted declared inputs reached
  have ⟨variant, invalid⟩ := accepted_tested valid some accepted declared tested inputs reached
  have uninit := accepted_filled valid main accepted declared filled inputs reached
  cases h : m.step K with
  | ok next => exact ⟨next, rfl⟩
  | error e => cases e <;> contradiction

/-- **A program that passes the check never goes wrong.** Take a program in which each function `F` is an instance of a function
`r` that passed the check: black boxes are filled, and for each call there is a function in the program whose signature fits to
the one that was used in the check. The first function is `main`, and it has no parameters. Run the program with any inputs, for
any number of steps: then it can go on, or it is at its end. It does not access or free a freed cell, follow a reference to
something that was moved away or dropped, use a value that is not there, look into the wrong variant of an enum, or anything else
that `Err` lists. It is enough to check each generic function once.

Nobody has to trust `Safety/Facts.lean` or the check for this. What has to be trusted is that `K` is the program. -/
theorem rustc_safe {K : Crate} (valid : K.valid = true) (main : ∃ F, K[0]? = some F ∧ F.sig.inputs = [])
    (checked : ∀ F ∈ K, ∃ (r : Real) (φ : Filling), r.passes = true ∧ F = φ.fn r.generic ∧ φ.fits r.generic K r.known = true)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) : ∃ next, m.step K = .ok next :=
  good_safe valid main (fun F hF =>
    let ⟨r, φ, passes, same, fits⟩ := checked F hF
    ⟨r.generic, r.context, φ, Real.good passes, same, fits⟩) inputs reached

/-! ## Undeclared relations in today's borrow checker

The official rules follow the relations between lifetimes from point to point. Today's borrow checker, and with it
`-Zpolonius=next`, does not look at points here: it takes together all relations that any instruction requires. This is
stricter, so the condition `declared` holds for every function that passes this check. -/

/-- The relations that follow from those of all instructions. -/
inductive Everywhere (f : VP.Facts) : Nat → Nat → Prop
  | base {a b point : Nat} : VP.Spec.SubsetBase f a b point → Everywhere f a b
  | trans {a b c : Nat} : Everywhere f a b → Everywhere f b c → Everywhere f a c

theorem declared_everywhere {f : VP.Facts} (declared : ∀ a b, f.universal_region.Has a → f.universal_region.Has b →
    Everywhere f a b → a = b ∨ VP.Spec.KnownPlaceholderSubset f a b) (a b point : Nat) :
    ¬ VP.Spec.SubsetError f a b point := by
  rintro ⟨subset, ha, hb, unknown, ne⟩
  have : Everywhere f a b := by
    clear ha hb unknown ne
    induction subset with
    | base h => exact .base h
    | trans _ _ h₁ h₂ => exact .trans h₁ h₂
    | step _ _ _ _ h => exact h
  exact (declared a b ha hb this).elim ne unknown

end Safety
