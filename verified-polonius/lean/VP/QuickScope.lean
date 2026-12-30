/-
# The quick check: scopes, and the theorem

An access that conflicts with a loan where the region of the loan matters is no error if the
location is not in the scope of the loan.

As before, first the loop over the loans is turned into a statement in the words of `Outline.lean`:
`LoanOk`. The last section takes it and the rules, and follows a loan along the control flow. All of
this is in the namespace `Scopes`; the two results are at the end.
-/
import VP.QuickLive

namespace VP.Quick
open VP

variable {c : Outline} {f : Facts}

namespace Scopes
open Regions Flow

/-! ## Loans -/

theorem loansOk_row {b : ByteArray} {t : Tables} {tN tR l n x : UInt64}
    (h : loansOk b t tN tR l n = true) (h1 : l ≤ x) (h2 : x < n) :
    let w := rd2 b (tN + 8 * x)
    let y := rd b (tR + 4 * lo w)
    let r := rd2 b (tN + 8 * x + 4)
    let s := rd2 b (tN + 8 * x + 2)
    let k := rd2 b (tN + 8 * x + 6)
    let v := rd2 b (tR + 4 * lo w + 2)
    let all := y &&& 2 != 0
    ¬ y &&& 1 = 0 ∧ (lo r < hi r → inOrder b t.tI (lo s) (hi s) 0 = true ∧
      noneIn b t (lo s) (hi s) (lo r) (hi r) = true ∧
      (all || inOrder b t.tI (lo v) (hi v) 0) = true ∧
      stays b t all (lo v) (hi v) (lo s) (hi s) (lo k) (hi k) (hi w + 1) (hi w) (hi w) = true ∧
      scopeOk b t all (lo v) (hi v) (lo s) (hi s) (lo k) (hi k) (lo s) = true) := by
  fun_induction loansOk b t tN tR l n <;> grind [→ first_or_rest]

section
variable (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

theorem toNat_tN : (tables c.bytes).tN.toNat = c.start 3 := toNat_rd hb (by decide)
theorem toNat_nN : (tables c.bytes).nN.toNat = c.loans := toNat_rd hb (by decide)

/-- Computes the index of a cell in a row that is `Small`: nothing overflows. -/
local macro "cell_index" : tactic => `(tactic| (
  intro
  simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt,
    UInt64.reduceToNat]
  omega))

theorem rd2_loan {l : UInt64} (h : Small l) : Halves (rd2 c.bytes ((tables c.bytes).tN + 8 * l))
    (c.loanRegion l.toNat) (c.loanAt l.toNat) := rd2_cell hb (toNat_tN hb) (by cell_index)

theorem rd2_scope {l : UInt64} (h : Small l) :
    Halves (rd2 c.bytes ((tables c.bytes).tN + 8 * l + 2)) (c.scopeFrom l.toNat)
      (c.scopeTo l.toNat) := rd2_cell hb (toNat_tN hb) (by cell_index)

theorem rd2_conflicts {l : UInt64} (h : Small l) :
    Halves (rd2 c.bytes ((tables c.bytes).tN + 8 * l + 4)) (c.conflictFrom l.toNat)
      (c.conflictTo l.toNat) := rd2_cell hb (toNat_tN hb) (by cell_index)

theorem rd2_kills {l : UInt64} (h : Small l) :
    Halves (rd2 c.bytes ((tables c.bytes).tN + 8 * l + 6)) (c.killFrom l.toNat)
      (c.killTo l.toNat) := rd2_cell hb (toNat_tN hb) (by cell_index)

end

/-- Loan `l` may go to location `k`: its scope has it, or its region does not matter there. -/
def MayGo (c : Outline) (l k : Nat) : Prop :=
  c.In (c.scopeFrom l) (c.scopeTo l) k ∨ ¬ c.Matters (c.loanRegion l) k

/-- What the check has read of loan `l`. -/
structure Read (c : Outline) (l : Nat) (all : Bool) (lv le sc se kl ke : UInt64) : Prop where
  flag : all = (c.flags (c.loanRegion l)).testBit 1
  span : lv.toNat = c.spanFrom (c.loanRegion l) ∧ le.toNat = c.spanTo (c.loanRegion l)
  scope : sc.toNat = c.scopeFrom l ∧ se.toNat = c.scopeTo l
  kill : kl.toNat = c.killFrom l ∧ ke.toNat = c.killTo l
  order : (all || inOrder c.bytes (tables c.bytes).tI lv le 0) = true

section
variable (hb : c.bytes.usize.toNat = c.bytes.size) (hB0 : c.rows 7 ≠ 0) (hB : Ordered c)
  {l : Nat} {all : Bool} {lv le sc se kl ke : UInt64}
include hb

theorem mayGo (r : Read c l all lv le sc se kl ke) {x : UInt64}
    (h : (!all && !has c.bytes (tables c.bytes).tI x lv le ||
      has c.bytes (tables c.bytes).tI x sc se) = true) : MayGo c l x.toNat := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have ho := r.order
    rw [h.1, Bool.false_or] at ho
    have h' := not_in_of_has hb (small_of_word r.span.2) ho h.2
    rw [r.span.1, r.span.2] at h'
    refine .inr fun hm => hm.elim (fun hm => ?_) h'
    rw [← r.flag, h.1] at hm
    cases hm
  · have h := has_sound hb (small_of_word r.scope.2) h
    rw [r.scope.1, r.scope.2] at h
    exact .inl h

/-- What `loansOk` says about loan `l`: -/
structure LoanOk (c : Outline) (l : Nat) : Prop where
  flag : (c.flags (c.loanRegion l)).testBit 0 = true
  /-- no conflict is in its scope, -/
  outside : ∀ k, c.Listed (c.conflictFrom l) (c.conflictTo l) k →
    ¬ c.In (c.scopeFrom l) (c.scopeTo l) k
  /-- and if there are conflicts, then from where it is made and from its scope it goes only where
  it may, unless it is killed. -/
  closed : c.conflictFrom l < c.conflictTo l → ∀ k k',
    k = c.loanAt l ∨ c.In (c.scopeFrom l) (c.scopeTo l) k → Next c k k' →
    ¬ c.Listed (c.killFrom l) (c.killTo l) k → MayGo c l k'

include hB0 hB

theorem loanOk (h : loansOk c.bytes (tables c.bytes) (tables c.bytes).tN (tables c.bytes).tR 0
    (tables c.bytes).nN = true) (hl : l < c.loans) : LoanOk c l := by
  have hl' : l < 2 ^ 32 := Nat.lt_trans hl (word_lt c _)
  have hx : (UInt64.ofNat l).toNat = l := by simp; omega
  generalize UInt64.ofNat l = x at hx
  have hx' : Small x := by omega
  have hn := toNat_nN hb
  obtain ⟨h1, h2⟩ := loansOk_row (x := x) h (by simp [UInt64.le_iff_toNat_le])
    (UInt64.lt_iff_toNat_lt.2 (by omega))
  have hw := rd2_loan hb hx'
  have hs := rd2_scope hb hx'
  have hr := rd2_conflicts hb hx'
  have hq := rd2_kills hb hx'
  rw [hx] at hw hs hr hq
  have hy := rd_flags hb (small_of_word hw.low)
  have hv := rd2_spans hb (small_of_word hw.low)
  rw [hw.low] at hy hv
  rw [and_bit (j := 0) rfl, hy, Bool.not_eq_false] at h1
  have flag : (rd c.bytes ((tables c.bytes).tR + 4 * lo (rd2 c.bytes ((tables c.bytes).tN +
      8 * x))) &&& 2 != 0) = (c.flags (c.loanRegion l)).testBit 1 := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, and_bit (j := 1) rfl, Bool.not_eq_false, hy]
  refine ⟨h1, fun k ⟨m, m1, m2, m3⟩ hk => ?_, fun hc k k' hk hn hkill => ?_⟩
  · have hc := UInt64.lt_iff_toNat_lt.2 (hr.low.symm ▸ hr.high.symm ▸ Nat.lt_of_le_of_lt m1 m2)
    obtain ⟨o1, h3, -⟩ := h2 hc
    have hm : c.conflictTo l < 2 ^ 32 := word_lt c _
    have hz : (UInt64.ofNat m).toNat = m := by simp; omega
    generalize UInt64.ofNat m = z at hz
    have h4 := noneIn_row (x := z) h3 (UInt64.le_iff_toNat_le.2 (by rw [hr.low]; omega))
      (UInt64.lt_iff_toNat_lt.2 (by rw [hr.high]; omega))
    have h5 := not_in_of_has hb (small_of_word hs.high) o1 h4
    rw [hs.low, hs.high, rd_location hb (by omega), hz, m3] at h5
    exact h5 hk
  · obtain ⟨-, -, o2, h3, h4⟩ := h2 (UInt64.lt_iff_toNat_lt.2 (by rw [hr.low, hr.high]; exact hc))
    have r := Read.mk flag ⟨hv.low, hv.high⟩ ⟨hs.low, hs.high⟩ ⟨hq.low, hq.high⟩ o2
    have go : (∃ x : UInt64, x.toNat = k' ∧ (!_ && !has c.bytes (tables c.bytes).tI x _ _ ||
        has c.bytes (tables c.bytes).tI x _ _) = true) → MayGo c l k' :=
      fun ⟨_, hx, h⟩ => hx ▸ mayGo hb r h
    rw [← hq.low, ← hq.high] at hkill
    have sk := small_of_word hq.high
    rcases hk with rfl | hk
    · have hn1 : (hi (rd2 c.bytes ((tables c.bytes).tN + 8 * x)) + 1).toNat = c.loanAt l + 1 := by
        have := small_of_word hw.high; have := hw.high; rw [UInt64.toNat_add]; simp; omega
      exact (stays_sound hb hB0 hB sk (small_of_word hw.high) (by rw [hn1, hw.high]; exact Nat.le_refl _)
        h3 (Nat.le_of_eq hw.high) (Nat.le_of_eq hw.high.symm) hn hkill).elim
        (fun h => by have := hw.high; omega) go
    · rw [← hs.low, ← hs.high] at hk
      refine (closed_of_scopeOk hb hB0 hB (small_of_word hs.high) sk h4 hk hn hkill).elim
        (fun h => .inl ?_) go
      rwa [hs.low, hs.high] at h

end

/-! ## Rules -/

/-- A loan with a scope was made somewhere. -/
theorem issued_of_scope {l p : Nat} (h : Theory.Scope f l p) :
    ∃ o q, f.loan_issued_at.Has o l q := by
  induction h with
  | issue h => exact ⟨_, _, h⟩
  | step _ _ _ _ ih => exact ih

/-- If a loan only goes where it may, then all points it gets to are in its scope, except the one
where it is made. -/
theorem in_scope (d : c.Describes f) {l : Nat} (hl : l < c.loans)
    (hM : ∀ p, Theory.LoanMaybeLive f l p → c.Matters (c.loanRegion l) (p / 2))
    (hS : ∀ k k', k = c.loanAt l ∨ c.In (c.scopeFrom l) (c.scopeTo l) k → Next c k k' →
      ¬ c.Listed (c.killFrom l) (c.killTo l) k → MayGo c l k') {p : Nat} (h : Theory.Scope f l p) :
    c.In (c.scopeFrom l) (c.scopeTo l) (p / 2) ∨ p = 2 * c.loanAt l + 1 := by
  induction h with
  | issue h => exact .inr (d.loan _ _ _ h).2.2.symm
  | @step p q _ hk he hq ih =>
    refine .inl ?_
    have hq := hM _ hq
    obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, -⟩⟩ := d.flow (by omega) _ _ he
    · -- through a statement
      have e : (2 * k + 1) / 2 = 2 * k / 2 := by omega
      exact e ▸ ih.resolve_right (by omega)
    · -- to another one
      have hk : ¬ c.Listed (c.killFrom l) (c.killTo l) k := fun h => hk (d.kill _ _ hl h)
      have e : (2 * k + 1) / 2 = k := by omega
      have ih := (e ▸ ih).symm.imp_left fun h => show k = c.loanAt l by omega
      obtain ⟨j, rfl, hn⟩ := next_of_edge d (by omega) he
      rw [Nat.mul_div_cancel_left _ (by decide)] at hq ⊢
      exact (hS _ _ ih hn hk).resolve_right fun h => h hq

end Scopes
open Flow Scopes

theorem no_loanError (d : c.Describes f) (hb : c.bytes.usize.toNat = c.bytes.size)
    (hB0 : c.rows 7 ≠ 0)
    (hB : blocksOk c.bytes (tables c.bytes).tB 0 (tables c.bytes).nB
      (rd c.bytes (tables c.bytes).tB) = true)
    (hN : loansOk c.bytes (tables c.bytes) (tables c.bytes).tN (tables c.bytes).tR 0
      (tables c.bytes).nN = true)
    (hM : ∀ l p, (c.flags (c.loanRegion l)).testBit 0 = true → Theory.LoanMaybeLive f l p →
      c.Matters (c.loanRegion l) (p / 2))
    (l p : Nat) : ¬ Spec.LoanError f l p := by
  intro h
  obtain ⟨hi, hlive, hs⟩ := Theory.loanError_filter f h
  obtain ⟨_, _, h0⟩ := issued_of_scope hs
  have hl := (d.loan _ _ _ h0).1
  have ok := loanOk hb hB0 (ordered hb hB0 hB) hN hl
  have hM := fun p => hM l p ok.flag
  obtain ⟨k, rfl, hk⟩ := d.conflict p l hi
  have hm := hM _ hlive
  rw [Nat.mul_div_cancel_left _ (by decide)] at hm
  -- the access is outside of the scope, because the region of the loan matters there
  have ⟨hc, hk⟩ : c.conflictFrom l < c.conflictTo l ∧ ¬ c.In (c.scopeFrom l) (c.scopeTo l) k :=
    match hk with
    | .inl hk => have ⟨_, h1, h2, _⟩ := hk; ⟨Nat.lt_of_le_of_lt h1 h2, ok.outside k hk⟩
    | .inr (.inl h) => absurd hm h
    | .inr (.inr h) => h
  -- but the loan is not
  have h := in_scope d hl hM (ok.closed hc) hs
  rw [Nat.mul_div_cancel_left _ (by decide)] at h
  exact hk (h.resolve_right (by omega))

/-- **What the quick check accepts**: if it says yes to an outline of the function whose official facts are
`f`, then the rules find no illegal access in `f`, and every undeclared relation is one of the
conditions that the outline lists, provided that there may be `conditions` at all. -/
theorem accept_sound {conditions : Bool} (d : c.Describes f) (h : accept c conditions = true) :
    (∀ l p, ¬ Spec.LoanError f l p) ∧
      ∀ a b p, Spec.SubsetError f a b p → conditions = true ∧ c.Condition a b := by
  simp only [accept] at h
  split at h
  case isFalse => cases h
  rename_i hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hE, hU⟩, hG⟩, h⟩ := h
  refine ⟨fun l p he => ?_, fun a b p => condition_of_subsetError d fun j hj => ?_⟩
  · rcases h with h | ⟨⟨⟨hB0, hB⟩, hX⟩, hN⟩
    · -- no loans
      obtain ⟨_, _, h0⟩ := issued_of_scope (Theory.loanError_filter f he).2.2
      have hl := (d.loan _ _ _ h0).1
      rw [← toNat_nN hb, h] at hl
      exact absurd hl (Nat.not_lt_zero l)
    · have hB0 : c.rows 7 ≠ 0 := by
        have h : (rd c.bytes 15).toNat = c.rows 7 := toNat_rd hb (by decide)
        exact fun h' => hB0 (UInt64.toNat_inj.1 (h.trans h'))
      exact no_loanError d hb hB0 hB hN
        (fun l p hl h => matters_of_loanMaybeLive d hb hE hU hB0 hB hX hl h) l p he
  · by_cases hj' : j < 32
    · rw [Nat.div_eq_of_lt hj']
      exact Regions.groupOk_zero (fun _ => Regions.edgeOk hb hE) (fun _ => Regions.universalOk hb hU)
    · have e := Regions.toNat_nU hb
      rcases hG with hn | ⟨hn, hG⟩
      · have := UInt64.le_iff_toNat_le.1 hn
        have : (32 : UInt64).toNat = 32 := rfl
        omega
      · refine Regions.groupOk hb hG (by omega) ?_
        have h1 : (1 : UInt64) ≤ (tables c.bytes).nU := UInt64.le_iff_toNat_le.2 (by
          have : (1 : UInt64).toNat = 1 := rfl
          omega)
        have hn := UInt64.lt_iff_toNat_lt.1 hn
        rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ h1, Regions.toNat_nG hb, e] at hn
        have hn : (c.universals - 1) / 32 < c.groups := (Nat.shiftRight_eq_div_pow _ 5).symm ▸ hn
        omega

/-- So without conditions there are no errors at all. -/
theorem no_errors (d : c.Describes f) (h : accept c = true) :
    (∀ l p, ¬ Spec.LoanError f l p) ∧ ∀ a b p, ¬ Spec.SubsetError f a b p :=
  have h := accept_sound d h
  ⟨h.1, fun a b p he => nomatch (h.2 a b p he).1⟩

end VP.Quick
