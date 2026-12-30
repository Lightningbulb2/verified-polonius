/-
# The quick check: scopes, and the theorem

An access that conflicts with a loan where the region of the loan matters is no error if the
location is not in the scope of the loan.

As in `QuickLive.lean`, first every loop is turned into a statement in the words of `Outline.lean`:
`InOrder` for intervals, `LoanOk` for loans. The last section takes these statements and the rules,
and follows a loan along the control flow. All of this is in the namespace `Scopes`; the two
results are at the end.
-/
import VP.QuickLive

namespace VP.Quick
open VP

variable {c : Outline} {f : Facts}

namespace Scopes
open Regions

/-! ## Intervals in order -/

/-- The intervals `a ≤ _ < b` are in order. -/
structure InOrder (c : Outline) (a b : Nat) : Prop where
  each : ∀ i, a ≤ i → i < b → c.first i ≤ c.last i
  next : ∀ i j, a ≤ i → i < j → j < b → c.last i ≤ c.first j

theorem InOrder.part {a b a' b' : Nat} (h : InOrder c a b) (ha : a ≤ a') (hb : b' ≤ b) :
    InOrder c a' b' :=
  ⟨fun i _ _ => h.each i (by omega) (by omega),
    fun i j _ hij _ => h.next i j (by omega) hij (by omega)⟩

section
variable (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

theorem inOrder_sound {i e z : UInt64} (he : Small e)
    (h : inOrder c.bytes (tables c.bytes).tI i e z = true) :
    InOrder c i.toNat e.toNat ∧ ∀ j, i.toNat ≤ j → j < e.toNat → z.toNat ≤ c.first j := by
  fun_induction inOrder c.bytes (tables c.bytes).tI i e z with
  | case1 i z hi w hw ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih h
    obtain ⟨a, b⟩ := rd2_interval hb (small_of_lt hi he)
    rw [toNat_next hi] at h1 h2 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, w, a, b] at hw h3
    refine ⟨⟨fun j hj hje => ?_, fun j k hj hjk hke => ?_⟩, fun j hj hje => ?_⟩ <;>
      rcases Nat.eq_or_lt_of_le hj with rfl | hj <;> grind
  | case2 => cases h
  | case3 i z hi =>
    rw [UInt64.lt_iff_toNat_lt] at hi
    exact ⟨⟨fun j _ _ => by omega, fun j k _ _ _ => by omega⟩, fun j _ _ => by omega⟩

/-- Then `has` finds every location, -/
theorem has_of_in {k i e : UInt64} (he : Small e) (ho : InOrder c i.toNat e.toNat)
    (h : c.In i.toNat e.toNat k.toNat) : has c.bytes (tables c.bytes).tI k i e = true := by
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := h
  -- interval `x` has the location; in which half is it?
  have middle : ∀ {i e : UInt64}, i < e → Small e → InOrder c i.toNat e.toNat → i.toNat ≤ x →
      x < e.toNat → ∀ m, m = (i + e) >>> 1 → (i.toNat ≤ m.toNat ∧ m.toNat < e.toNat) ∧
        (k < lo (rd2 c.bytes ((tables c.bytes).tI + 2 * m)) → x < m.toNat) ∧
        (¬ k ≤ hi (rd2 c.bytes ((tables c.bytes).tI + 2 * m)) → m.toNat < x) := by
    intro i e hi he ho h1 h2 m hm
    have hi := UInt64.lt_iff_toNat_lt.1 hi
    have hm : m.toNat = (i.toNat + e.toNat) / 2 := by
      simp [hm, UInt64.toNat_shiftRight, UInt64.toNat_add, Nat.shiftRight_eq_div_pow]; omega
    obtain ⟨a, b⟩ := rd2_interval hb (i := m) (by omega)
    have h3 := ho.each m.toNat (by omega) (by omega)
    have h4 := ho.next x m.toNat h1
    have h5 := ho.next m.toNat x (by omega)
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, a, b]
    rcases Nat.lt_trichotomy x m.toNat with h | rfl | h <;> omega
  fun_induction has c.bytes (tables c.bytes).tI k i e with
  | case1 i e hi m w hk hm ih =>
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := middle hi he ho hx1 hx2 m rfl
    exact ih (by omega) (ho.part (Nat.le_refl _) (by omega)) hx1 (h3 hk)
  | case2 i e hi m w hk hm =>
    exact absurd (UInt64.lt_iff_toNat_lt.2 (middle hi he ho hx1 hx2 m rfl).1.2) hm
  | case3 => rfl
  | case4 i e hi m w hk hk' hm ih =>
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := middle hi he ho hx1 hx2 m rfl
    have hn := toNat_next (UInt64.lt_iff_toNat_lt.2 h2)
    exact ih he (ho.part (by omega) (Nat.le_refl _)) (by have := h3 hk'; omega) hx2
  | case5 i e hi m w hk hk' hm =>
    obtain ⟨⟨h1, h2⟩, -⟩ := middle hi he ho hx1 hx2 m rfl
    have hn := toNat_next (UInt64.lt_iff_toNat_lt.2 h2)
    exact absurd ⟨UInt64.lt_iff_toNat_lt.2 (by omega), UInt64.le_iff_toNat_le.2 (by omega)⟩ hm
  | case6 i e hi => exact absurd (UInt64.lt_iff_toNat_lt.2 (by omega)) hi

/-- and where it finds none there is none. -/
theorem not_in_of_has {k i e : UInt64} (he : Small e)
    (ho : inOrder c.bytes (tables c.bytes).tI i e 0 = true)
    (h : has c.bytes (tables c.bytes).tI k i e = false) : ¬ c.In i.toNat e.toNat k.toNat :=
  fun h' => by rw [has_of_in hb he (inOrder_sound hb he ho).1 h'] at h; cases h

end

/-! ## Loops

What each loop checks, said about one of its rows. -/

section
variable {b : ByteArray} {t : Tables} {all : Bool} {lv le sc se kl ke i e x z : UInt64}

/-- Row `x` is the first one, or among the rest. -/
theorem first_or_rest (h1 : i ≤ x) (h2 : x < e) : x = i ∨ (i ≤ i + 1 ∧ i + 1 ≤ x) := by
  have := toNat_next (UInt64.lt_of_le_of_lt h1 h2)
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at *
  omega

theorem noneIn_row (h : noneIn b t sc se i e = true) (h1 : i ≤ x) (h2 : x < e) :
    has b t.tI (rd b (t.tL + x)) sc se = false := by
  fun_induction noneIn b t sc se i e <;> grind [→ first_or_rest]

theorem succsOk_row (h : succsOk b t all lv le sc se i e = true) (h1 : i ≤ x) (h2 : x < e) :
    (has b t.tI (rd b (t.tB + 3 * rd b (t.tS + x))) sc se ||
      !all && !has b t.tI (rd b (t.tB + 3 * rd b (t.tS + x))) lv le) = true := by
  fun_induction succsOk b t all lv le sc se i e <;> grind [→ first_or_rest]

/-- The loop gets as far as the blocks end before or at `z`. -/
theorem endsOk_row {k : UInt64} (h : endsOk b t all lv le sc se kl ke z k = true)
    (hz : ∀ y, k ≤ y → y ≤ x → rd b (t.tB + 3 * y + 3) - 1 ≤ z) (h1 : k ≤ x) (h2 : x < t.nB) :
    (listed b t.tL (rd b (t.tB + 3 * x + 3) - 1) kl ke ||
      succsOk b t all lv le sc se (rd b (t.tB + 3 * x + 2)) (rd b (t.tB + 3 * x + 5))) = true := by
  fun_induction endsOk b t all lv le sc se kl ke z k <;> grind [→ first_or_rest]

theorem scopeOk_row (h : scopeOk b t all lv le sc se kl ke i = true) (h1 : i ≤ x) (h2 : x < se) :
    stays b t all lv le sc se kl ke (lo (rd2 b (t.tI + 2 * x))) (hi (rd2 b (t.tI + 2 * x))) =
      true := by
  fun_induction scopeOk b t all lv le sc se kl ke i <;> grind [→ first_or_rest]

theorem loansOk_row {tN tR l n : UInt64} (h : loansOk b t tN tR l n = true) (h1 : l ≤ x)
    (h2 : x < n) :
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
      stays b t all (lo v) (hi v) (lo s) (hi s) (lo k) (hi k) (hi w) (hi w) = true ∧
      scopeOk b t all (lo v) (hi v) (lo s) (hi s) (lo k) (hi k) (lo s) = true) := by
  fun_induction loansOk b t tN tR l n <;> grind [→ first_or_rest]

end

/-! ## Cells

What the code reads, in the words of `Outline.lean`. -/

section
variable (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

theorem toNat_tN : (tables c.bytes).tN.toNat = c.start 3 := toNat_rd hb (by decide)
theorem toNat_nN : (tables c.bytes).nN.toNat = c.loans := toNat_rd hb (by decide)
theorem toNat_tS : (tables c.bytes).tS.toNat = c.start 9 := toNat_rd hb (by decide)

/-- Computes the index of a cell in a row that is `Small`: nothing overflows. -/
local macro "cell_index" : tactic => `(tactic| (
  intro
  simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt,
    UInt64.reduceToNat]
  omega))

theorem rd_succ {i : UInt64} (h : Small i) :
    (rd c.bytes ((tables c.bytes).tS + i)).toNat = c.succ i.toNat :=
  rd_cell hb (toNat_tS hb) (by cell_index)

theorem rd_succs {k : UInt64} (h : Small k) :
    (rd c.bytes ((tables c.bytes).tB + 3 * k + 2)).toNat = c.succFrom k.toNat ∧
      (rd c.bytes ((tables c.bytes).tB + 3 * k + 5)).toNat = c.succFrom (k.toNat + 1) :=
  ⟨rd_cell hb (toNat_tB hb) (by cell_index), rd_cell hb (toNat_tB hb) (by cell_index)⟩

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

/-! ## Loans -/

/-- Control flows from location `k` to the next one of its block, or from the end of the block to
the start of a successor. -/
inductive Next (c : Outline) (k : Nat) : Nat → Prop
  | inside : (∀ i, i ≤ c.blocks → c.blockStart i ≠ k + 1) → Next c k (k + 1)
  | leave {i e : Nat} : i < c.blocks → c.blockStart (i + 1) = k + 1 → c.succFrom i ≤ e →
      e < c.succFrom (i + 1) → Next c k (c.blockStart (c.succ e))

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
    (h : (has c.bytes (tables c.bytes).tI x sc se ||
      !all && !has c.bytes (tables c.bytes).tI x lv le) = true) : MayGo c l x.toNat := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · have h := has_sound hb (small_of_word r.scope.2) h
    rw [r.scope.1, r.scope.2] at h
    exact .inl h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have ho := r.order
    rw [h.1, Bool.false_or] at ho
    have h' := not_in_of_has hb (small_of_word r.span.2) ho h.2
    rw [r.span.1, r.span.2] at h'
    refine .inr fun hm => hm.elim (fun hm => ?_) h'
    rw [← r.flag, h.1] at hm
    cases hm

include hB0 hB

/-- From a location between `a` and `z` a loan goes to the next one of these, or where it may go. -/
theorem stays_sound (r : Read c l all lv le sc se kl ke) {a z : UInt64} (hz : Small z)
    (h : stays c.bytes (tables c.bytes) all lv le sc se kl ke a z = true) {k k' : Nat}
    (h1 : a.toNat ≤ k) (h2 : k ≤ z.toNat) (hn : Next c k k')
    (hk : ¬ c.Listed (c.killFrom l) (c.killTo l) k) :
    (k' = k + 1 ∧ k' ≤ z.toNat) ∨ MayGo c l k' := by
  have hnB := toNat_nB hb hB0
  have hnB' := small_nB hb hB0
  have kill : ∀ x : UInt64, x.toNat = k →
      ¬ listed c.bytes (tables c.bytes).tL x kl ke = true := fun x hx h => by
    have h := listed_sound hb (small_of_word r.kill.2) h
    rw [r.kill.1, r.kill.2, hx] at h
    exact hk h
  simp only [stays] at h
  obtain ⟨hs, h⟩ := of_not h
  obtain ⟨he, h⟩ := of_not h
  obtain ⟨hj, h⟩ := of_not h
  generalize rd c.bytes ((tables c.bytes).tH + a) = s at hs he
  generalize rd c.bytes ((tables c.bytes).tH + z) = j at hj h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs hj
  cases hn with
  | inside hn =>
    refine (Nat.lt_or_ge k z.toNat).imp (fun h => ⟨rfl, h⟩) fun hkz => ?_
    have hkz : z.toNat = k := Nat.le_antisymm hkz h2
    have hz1 : (z + 1).toNat = k + 1 := by simp [UInt64.toNat_add]; omega
    rw [Bool.or_assoc, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · have hj := UInt64.lt_iff_toNat_lt.1 hj.1.1
      have h := congrArg UInt64.toNat h
      rw [hz1, (rd_stop hb (by omega)).1] at h
      exact absurd h.symm (hn _ (by omega))
    · exact absurd h (kill z hkz)
    · exact hz1 ▸ mayGo hb r h
  | @leave i e hi hik hie hei =>
    refine .inr ?_
    have hx : (UInt64.ofNat i).toNat = i := by simp; omega
    generalize UInt64.ofNat i = x at hx
    have up : ∀ {i j : Nat}, i ≤ j → j ≤ c.blocks → c.blockStart i ≤ c.blockStart j :=
      fun h hj => (Nat.eq_or_lt_of_le h).elim (fun h => h ▸ Nat.le_refl _)
        fun h => Nat.le_of_lt (hB.lt h hj)
    -- the blocks up to this one end where it ends, or before
    have last : ∀ y : UInt64, y.toNat ≤ i → c.blockStart (y.toNat + 1) ≤ k + 1 ∧
        (rd c.bytes ((tables c.bytes).tB + 3 * y + 3) - 1).toNat =
          c.blockStart (y.toNat + 1) - 1 := fun y hy => by
      have h3 := (rd_stop hb (k := y) (by omega)).1
      have h4 := hB y.toNat (by omega)
      refine ⟨hik ▸ up (by omega) (by omega), ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), h3]; rfl
    have hsx : s ≤ x := by
      have h3 := UInt64.lt_iff_toNat_lt.1 hs.1.1
      have h4 := UInt64.le_iff_toNat_le.1 hs.1.2
      rw [rd_start hb (by omega)] at h4
      refine UInt64.le_iff_toNat_le.2 (Nat.le_of_not_lt fun h5 => ?_)
      have := up (i := i + 1) (j := s.toNat) (by omega) (by omega)
      omega
    have h3 := endsOk_row he (fun y _ hy => ?_) hsx (UInt64.lt_iff_toNat_lt.2 (by omega))
    · rcases (Bool.or_eq_true _ _).mp h3 with h3 | h3
      · exact absurd h3 (kill _ (by rw [(last x (by omega)).2, hx, hik]; rfl))
      · have hw : c.succFrom (i + 1) < 2 ^ 32 := word_lt c _
        have he : (UInt64.ofNat e).toNat = e := by simp; omega
        generalize UInt64.ofNat e = y at he
        obtain ⟨h4, h5⟩ := rd_succs hb (k := x) (by omega)
        have h6 := succsOk_row (x := y) h3 (UInt64.le_iff_toNat_le.2 (by rw [h4, hx]; omega))
          (UInt64.lt_iff_toNat_lt.2 (by rw [h5, hx]; omega))
        have h7 := rd_succ hb (i := y) (by omega)
        have h8 := mayGo hb r h6
        rwa [rd_start hb (small_of_word h7), h7, he] at h8
    · obtain ⟨h4, h5⟩ := last y (hx ▸ UInt64.le_iff_toNat_le.1 hy)
      rw [UInt64.le_iff_toNat_le, h5]; omega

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
    rcases hk with rfl | ⟨m, m1, m2, m3, m4⟩
    · exact (stays_sound hb hB0 hB r (small_of_word hw.high) h3 (Nat.le_of_eq hw.high)
        (Nat.le_of_eq hw.high.symm) hn hkill).elim (fun h => by have := hw.high; omega) id
    · have hm : c.scopeTo l < 2 ^ 32 := word_lt c _
      have hz : (UInt64.ofNat m).toNat = m := by simp; omega
      generalize UInt64.ofNat m = z at hz
      have h5 := scopeOk_row (x := z) h4 (UInt64.le_iff_toNat_le.2 (by rw [hs.low]; omega))
        (UInt64.lt_iff_toNat_lt.2 (by rw [hs.high]; omega))
      have hi := rd2_interval hb (i := z) (by omega)
      rw [hz] at hi
      refine (stays_sound hb hB0 hB r (small_of_word hi.high) h5 (hi.low.symm ▸ m3)
        (hi.high.symm ▸ m4) hn hkill).elim (fun h => .inl ⟨m, m1, m2, ?_, ?_⟩) id
      · omega
      · rw [← hi.high]; exact h.2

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
    obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, h⟩⟩ := d.flow (by omega) _ _ he
    · -- through a statement
      have e : (2 * k + 1) / 2 = 2 * k / 2 := by omega
      exact e ▸ ih.resolve_right (by omega)
    · -- to another one
      have hk : ¬ c.Listed (c.killFrom l) (c.killTo l) k := fun h => hk (d.kill _ _ hl h)
      have e : (2 * k + 1) / 2 = k := by omega
      have ih := (e ▸ ih).symm.imp_left fun h => show k = c.loanAt l by omega
      have go : ∀ j, Next c k j → q = 2 * j →
          c.In (c.scopeFrom l) (c.scopeTo l) (q / 2) := by
        rintro j hn rfl
        rw [Nat.mul_div_cancel_left _ (by decide)] at hq ⊢
        exact (hS _ _ ih hn hk).resolve_right fun h => h hq
      rcases h with ⟨h1, h2⟩ | ⟨i, j, hi, -, h2, h1, -, e, h3, h4, rfl⟩
      · exact go _ (.inside h2) h1
      · exact go _ (.leave hi h2 h3 h4) h1

end Scopes
open Scopes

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
  have ok := loanOk hb hB0 (Regions.ordered hb hB0 hB) hN hl
  have hM := fun p => hM l p ok.flag
  -- the access is listed, because the region of the loan matters there
  obtain ⟨k, rfl, hk⟩ := d.conflict p l hi
  have hm := hM _ hlive
  rw [Nat.mul_div_cancel_left _ (by decide)] at hm
  have hk := hk.resolve_right fun h => h hm
  have ⟨i, h1, h2, _⟩ := hk
  -- so it is outside of the scope, but the loan is not
  have h := in_scope d hl hM (ok.closed (Nat.lt_of_le_of_lt h1 h2)) hs
  rw [Nat.mul_div_cancel_left _ (by decide)] at h
  exact ok.outside k hk (h.resolve_right (by omega))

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
