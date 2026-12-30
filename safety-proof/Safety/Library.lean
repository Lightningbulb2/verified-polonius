/-
# `mem::swap`, `mem::replace` and `Option::take`

A value may not be moved out from behind a reference, because then there would be nothing behind it. rustc makes no exception.
But the standard library has functions that get around this check, and put another value there at once. Nobody can see the
moment in between. In the core language this is allowed if it is done by two instructions, one directly after the other
(`Rvalue.taken` in `Safety/Lang.lean`). So these functions can be written in it. `extract/` cannot translate the real ones, so
here they are written by hand, for every type `T`.

If rustc puts the functions that `mem::replace` calls into its code (`-Zinline-mir -Zmir-opt-level=2 --emit=mir`), then what is
left is

    _0 = copy (*_1);  (*_1) = copy _2;  return;

and for `Option::take` it is the same with `None` in place of `_2`. `mem::swap` is built into the compiler. Two tests compare the
functions here with the real ones, by running both: `scripts/link.sh` and `scripts/native.sh`.

`library_safe` is the theorem `rustc_safe` for programs that also use these functions. For them no check has to run: that they
are fine is proved here.
-/
import Safety.Main

namespace Safety
namespace Library

/-- The type parameter. The last lifetime of each signature stands for everything that is in it. -/
abbrev T : Ty := .named 0 [] []
abbrev Option' : Ty := .sum .int (.pair T .int)

/-- `sigs` has the signatures of the functions that it calls. -/
def generic (sigs : List Sig) (fn : Fn) : Real where
  fn := fn
  params := 1
  sigs := sigs
  own := []
  facts := fn.splitFacts (fn :: sigs.map fun sig => { sig, locals := [], code := [] }) []
  directions := fn.directions
  nodes := #[]

/-- `fn replace<T>(dest: &mut T, src: T) -> T` -/
def replace : Real := generic [] {
  sig := { lifetimes := 3, bounds := [(0, 1), (2, 1)], inputs := [.ref 1 .mut T, T], output := T }
  locals := []
  code := [
    /- `_0 = move *_1` -/ .assign ⟨0, []⟩ (.make (.op (.move ⟨1, [.deref]⟩))) 1,
    /- `*_1 = move _2` -/ .assign ⟨1, [.deref]⟩ (.make (.op (.move ⟨2, []⟩))) 2,
    .ret] }

/-- `fn swap<T>(x: &mut T, y: &mut T)` -/
def swap : Real := generic [] {
  sig := { lifetimes := 4, bounds := [(0, 1), (0, 2), (3, 1), (3, 2)], inputs := [.ref 1 .mut T, .ref 2 .mut T], output := .int }
  locals := [T]
  code := [
    /- `_3 = move *_1` -/ .assign ⟨3, []⟩ (.make (.op (.move ⟨1, [.deref]⟩))) 1,
    /- `*_1 = move *_2` -/ .assign ⟨1, [.deref]⟩ (.make (.op (.move ⟨2, [.deref]⟩))) 2,
    /- `*_2 = move _3` -/ .assign ⟨2, [.deref]⟩ (.make (.op (.move ⟨3, []⟩))) 3,
    /- `_0 = ()` -/ .assign ⟨0, []⟩ (.make (.op (.const 0))) 4,
    .ret] }

/-- `fn take<T: Default>(dest: &mut T) -> T`. The function that it calls is `T::default`. If that one panics, nothing has been
moved yet. -/
def take : Real := generic [{ lifetimes := 1, bounds := [], inputs := [], output := T }] {
  sig := { lifetimes := 3, bounds := [(0, 1), (2, 1)], inputs := [.ref 1 .mut T], output := T }
  locals := [T]
  code := [
    /- `_2 = T::default()` -/ .call 2 1 [0] [] 1 (some 4),
    /- `_0 = move *_1` -/ .assign ⟨0, []⟩ (.make (.op (.move ⟨1, [.deref]⟩))) 2,
    /- `*_1 = move _2` -/ .assign ⟨1, [.deref]⟩ (.make (.op (.move ⟨2, []⟩))) 3,
    .ret,
    .resume] }

/-- `Option::take`, which is `fn take<T>(self: &mut Option<T>) -> Option<T>` -/
def optionTake : Real := generic [] {
  sig := { lifetimes := 3, bounds := [(0, 1), (2, 1)], inputs := [.ref 1 .mut Option'], output := Option' }
  locals := []
  code := [
    /- `_0 = move *_1` -/ .assign ⟨0, []⟩ (.make (.op (.move ⟨1, [.deref]⟩))) 1,
    /- `*_1 = None` -/ .assign ⟨1, [.deref]⟩ (.make (.left (.op (.const 0)) (.pair T .int))) 2,
    .ret] }

/-- `Option::replace`, which is `fn replace<T>(self: &mut Option<T>, value: T) -> Option<T>` -/
def optionReplace : Real := generic [] {
  sig := { lifetimes := 3, bounds := [(0, 1), (2, 1)], inputs := [.ref 1 .mut Option', T], output := Option' }
  locals := []
  code := [
    /- `_0 = move *_1` -/ .assign ⟨0, []⟩ (.make (.op (.move ⟨1, [.deref]⟩))) 1,
    /- `*_1 = Some(move _2)` -/ .assign ⟨1, [.deref]⟩ (.make (.right .int (.pair (.op (.move ⟨2, []⟩)) (.op (.const 0))))) 2,
    .ret] }

end Library

/-- The functions of the standard library that are written in the core language. -/
def library : List Real := [Library.swap, Library.replace, Library.take, Library.optionTake, Library.optionReplace]

/-- There is no error in a function without borrows, if no lifetimes are related. -/
theorem no_errors_without_borrows {F : Fn} {K : Crate} (valid : F.valid K = true) (loans : Rows.loanInvalidatedAt K F = [])
    (subsets : Rows.subsetBase K F = []) :
    (∀ loan point, ¬ VP.Alpha.BothError (F.facts K) F.directions loan point) ∧
      ∀ a b point, ¬ VP.Spec.SubsetError (F.facts K) a b point := by
  have H : Ranges K F := by
    simp only [Fn.valid, Bool.and_eq_true] at valid
    exact Fn.inRange.ranges valid.1.2
  have unrelated : ∀ {a b p}, ¬ VP.Spec.Subset (F.facts K) a b p := by
    intro a b p h
    induction h with
    | base h =>
      rcases h with h | ⟨h, _⟩
      · rw [has_subset H, subsets] at h; cases h
      · cases (VP.Sanity.tab2_has (by decide) (by simp)).1 h
    | trans _ _ ih => exact ih
    | step _ _ _ _ ih => exact ih
  refine ⟨fun l p h => ?_, fun a b p h => unrelated h.1⟩
  have := (has_invalidated H).1 h.1.1
  rw [loans] at this; cases this

/-- Nor is anything wrong with enums in a function that looks into none, if it does not begin or end the storage of a variable. -/
theorem tests_without_enums {F : Fn} (code : F.code ≠ []) (live : F.alwaysLive.all (fun x => !F.found.free.testBit x) = true)
    (plain : F.code.all (fun i => F.found.allows i && !(i matches .storageLive .. | .storageDead ..)) = true) :
    F.tests (fun _ => some F.found) = true := by
  have ways : F.found.ways = [] := rfl
  have tag : F.found.tag = none := rfl
  simp only [Fn.tests, Bool.and_eq_true, Option.any_some, live, ways, tag, List.all_eq_true]
  refine ⟨⟨by simpa using code, by simp⟩, fun (i, n) hi => ?_⟩
  have hp := List.all_eq_true.1 plain i (List.fst_mem_of_mem_zipIdx hi)
  simp only [Bool.and_eq_true] at hp
  refine ⟨hp.1, fun m _ => ?_⟩
  have none : F.found.branches i = none := by
    cases i <;> simp [Found.branches, tag]
  rw [none]
  have minus : Place.minus [] [] = [] := by simp [Place.minus]
  have := hp.2
  cases i <;> simp_all [Found.skips, Found.leads, Found.forgets]
  split <;> rfl

theorem library_good : ∀ r ∈ library, r.generic.Good r.context := by
  have valid : ∀ r ∈ library, r.generic.fn.valid r.context = true := by decide +kernel
  have clean : ∀ r ∈ library, r.generic.clean (fun f => r.context[f]?.map Fn.sig) = true := by decide +kernel
  have loans : ∀ r ∈ library, Rows.loanInvalidatedAt r.context r.generic.fn = [] := by decide +kernel
  have subsets : ∀ r ∈ library, Rows.subsetBase r.context r.generic.fn = [] := by decide +kernel
  have filled : ∀ r ∈ library, r.generic.fn.filled = true := by decide +kernel
  have tested : ∀ r ∈ library, r.generic.fn.code ≠ [] ∧ r.generic.fn.alwaysLive.all (fun x => !r.generic.fn.found.free.testBit x) = true ∧
      r.generic.fn.code.all (fun i => r.generic.fn.found.allows i && !(i matches .storageLive .. | .storageDead ..)) = true := by
    decide +kernel
  intro r hr
  have none := no_errors_without_borrows (valid r hr) (loans r hr) (subsets r hr)
  exact ⟨valid r hr, clean r hr, none.1, none.2, ⟨fun n => r.generic.fn.solve[n]?.join, filled r hr⟩,
    ⟨_, tests_without_enums (tested r hr).1 (tested r hr).2.1 (tested r hr).2.2⟩⟩

/-- **Programs that use these functions.** The same as `rustc_safe`, but a function of the program can also be an instance of one
of the library. -/
theorem library_safe {K : Crate} (valid : K.valid = true) (main : ∃ F, K[0]? = some F ∧ F.sig.inputs = [])
    (checked : ∀ F ∈ K, ∃ (r : Real) (φ : Filling), (r.passes = true ∨ r ∈ library) ∧ F = φ.fn r.generic ∧
      φ.fits r.generic K r.known = true)
    (inputs : List Int) {m : Machine} (reached : Reaches K (K.start inputs) m) : ∃ next, m.step K = .ok next :=
  good_safe valid main (fun F hF =>
    let ⟨r, φ, known, same, fits⟩ := checked F hF
    ⟨r.generic, r.context, φ, known.elim Real.good (library_good r), same, fits⟩) inputs reached

end Safety
