/-
# The quick check: control flow

A set of locations is closed if control flow does not leave it, except in certain places. The scope of a
loan is such a set, and so is the set of locations where a variable may hold a value. `Next` says where
control flow goes, and `closed_of_scopeOk` what the check of such a set (`scopeOk`) finds out.
-/
import VP.QuickRegions

namespace VP.Quick
open VP

variable {c : Outline} {f : Facts}

namespace Flow
open Regions

/-! ## Blocks -/

/-- Blocks start in increasing order. -/
def Ordered (c : Outline) : Prop := ∀ k, k < c.blocks → c.blockStart k < c.blockStart (k + 1)

theorem ordered (hb : c.bytes.usize.toNat = c.bytes.size) (hB0 : c.rows 7 ≠ 0)
    (h : blocksOk c.bytes (tables c.bytes).tB 0 (tables c.bytes).nB
      (rd c.bytes (tables c.bytes).tB) = true) : Ordered c := by
  intro k hk
  refine loop (P := fun k => c.blockStart k < c.blockStart (k + 1))
    (F := fun k => blocksOk c.bytes (tables c.bytes).tB k (tables c.bytes).nB
      (rd c.bytes ((tables c.bytes).tB + 3 * k)) = true)
    (fun k hn h => ?_) (i := 0) (by simpa using h) (by simp) (by rw [toNat_nB hb hB0]; exact hk)
  have sk := small_of_lt hn (small_nB hb hB0)
  unfold blocksOk at h
  simp only [hn, dif_pos] at h
  split at h
  case isFalse => cases h
  rename_i h0
  rw [UInt64.lt_iff_toNat_lt, rd_start hb sk, (rd_stop hb sk).2] at h0
  exact ⟨h0, h⟩

theorem Ordered.lt (hB : Ordered c) {i j : Nat} (h : i < j) (hj : j ≤ c.blocks) :
    c.blockStart i < c.blockStart j := by
  induction h with
  | refl => exact hB _ hj
  | step _ ih => exact Nat.lt_trans (ih (by omega)) (hB _ hj)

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
variable {b : ByteArray} {t : Tables} {all : Bool} {lv le sc se kl ke i e s x z : UInt64}

/-- Row `x` is the first one, or among the rest. -/
theorem first_or_rest (h1 : i ≤ x) (h2 : x < e) : x = i ∨ (i ≤ i + 1 ∧ i + 1 ≤ x) := by
  have := toNat_next (UInt64.lt_of_le_of_lt h1 h2)
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at *
  omega

theorem noneIn_row (h : noneIn b t sc se i e = true) (h1 : i ≤ x) (h2 : x < e) :
    has b t.tI (rd b (t.tL + x)) sc se = false := by
  fun_induction noneIn b t sc se i e <;> grind [→ first_or_rest]

theorem succsOk_row (h : succsOk b t all lv le sc se s z i e = true) (h1 : i ≤ x) (h2 : x < e) :
    let k := rd b (t.tB + 3 * rd b (t.tS + x))
    (s ≤ k ∧ k ≤ z) ∨ (!all && !has b t.tI k lv le || has b t.tI k sc se) = true := by
  fun_induction succsOk b t all lv le sc se s z i e <;> grind [→ first_or_rest]

/-- The loop gets as far as the blocks end before or at `z`. -/
theorem endsOk_row {k : UInt64} (h : endsOk b t all lv le sc se kl ke s z k = true)
    (hz : ∀ y, k ≤ y → y ≤ x → rd b (t.tB + 3 * y + 3) - 1 ≤ z) (h1 : k ≤ x) (h2 : x < t.nB) :
    (listed b t.tL (rd b (t.tB + 3 * x + 3) - 1) kl ke ||
      succsOk b t all lv le sc se s z (rd b (t.tB + 3 * x + 2)) (rd b (t.tB + 3 * x + 5))) = true := by
  fun_induction endsOk b t all lv le sc se kl ke s z k <;> grind [→ first_or_rest]

theorem scopeOk_row (h : scopeOk b t all lv le sc se kl ke i = true) (h1 : i ≤ x) (h2 : x < se) :
    let w := rd2 b (t.tI + 2 * x)
    stays b t all lv le sc se kl ke (lo w) (lo w) (hi w) = true := by
  fun_induction scopeOk b t all lv le sc se kl ke i <;> grind [→ first_or_rest]

end

/-! ## Cells

What the code reads, in the words of `Outline.lean`. -/

section
variable (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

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

end

/-! ## Closed sets -/

/-- Control flows from location `k` to the next one of its block, or from the end of the block to
the start of a successor. -/
inductive Next (c : Outline) (k : Nat) : Nat → Prop
  | inside : (∀ i, i ≤ c.blocks → c.blockStart i ≠ k + 1) → Next c k (k + 1)
  | leave {i e : Nat} : i < c.blocks → c.blockStart (i + 1) = k + 1 → c.succFrom i ≤ e →
      e < c.succFrom (i + 1) → Next c k (c.blockStart (c.succ e))

/-- This is what the facts say as well. -/
theorem next_of_edge (d : c.Describes f) (h0 : 0 < c.loans) {k q : Nat}
    (h : f.cfg_edge.Has (2 * k + 1) q) : ∃ j, q = 2 * j ∧ Next c k j := by
  obtain ⟨k', ⟨h, -⟩ | ⟨h, h'⟩⟩ := d.flow h0 _ _ h
  · omega
  obtain rfl : k = k' := by omega
  rcases h' with ⟨h1, h2⟩ | ⟨i, j, hi, -, h2, h1, -, e, h3, h4, rfl⟩
  · exact ⟨_, h1, .inside h2⟩
  · exact ⟨_, h1, .leave hi h2 h3 h4⟩

section
variable (hb : c.bytes.usize.toNat = c.bytes.size) (hB0 : c.rows 7 ≠ 0) (hB : Ordered c)
  {all : Bool} {lv le sc se kl ke : UInt64}
include hb hB0 hB

/-- From a location between `a` and `z` control goes to one of those from `s` to `z`, or to one of those that
`stays` allows. -/
theorem stays_sound (hk : Small ke) {s a z : UInt64} (hz : Small z) (hs : s.toNat ≤ a.toNat + 1)
    (h : stays c.bytes (tables c.bytes) all lv le sc se kl ke s a z = true) {k k' : Nat}
    (h1 : a.toNat ≤ k) (h2 : k ≤ z.toNat) (hn : Next c k k')
    (hkill : ¬ c.Listed kl.toNat ke.toNat k) :
    (s.toNat ≤ k' ∧ k' ≤ z.toNat) ∨ ∃ x : UInt64, x.toNat = k' ∧
      (!all && !has c.bytes (tables c.bytes).tI x lv le || has c.bytes (tables c.bytes).tI x sc se) =
        true := by
  have hnB := toNat_nB hb hB0
  have hnB' := small_nB hb hB0
  have kill : ∀ x : UInt64, x.toNat = k →
      ¬ listed c.bytes (tables c.bytes).tL x kl ke = true := fun x hx h =>
    hkill (hx ▸ listed_sound hb hk h)
  simp only [stays] at h
  obtain ⟨hr, h⟩ := of_not h
  obtain ⟨he, h⟩ := of_not h
  obtain ⟨hj, h⟩ := of_not h
  generalize rd c.bytes ((tables c.bytes).tH + a) = r at hr he
  generalize rd c.bytes ((tables c.bytes).tH + z) = j at hj h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr hj
  cases hn with
  | inside hn =>
    refine (Nat.lt_or_ge k z.toNat).imp (fun h => ⟨by omega, h⟩) fun hkz => ?_
    have hkz : z.toNat = k := Nat.le_antisymm hkz h2
    have hz1 : (z + 1).toNat = k + 1 := by simp [UInt64.toNat_add]; omega
    rw [Bool.or_assoc, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · have hj := UInt64.lt_iff_toNat_lt.1 hj.1.1
      have h := congrArg UInt64.toNat h
      rw [hz1, (rd_stop hb (by omega)).1] at h
      exact absurd h.symm (hn _ (by omega))
    · exact absurd h (kill z hkz)
    · exact ⟨_, hz1, h⟩
  | @leave i e hi hik hie hei =>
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
    have hrx : r ≤ x := by
      have h3 := UInt64.lt_iff_toNat_lt.1 hr.1.1
      have h4 := UInt64.le_iff_toNat_le.1 hr.1.2
      rw [rd_start hb (by omega)] at h4
      refine UInt64.le_iff_toNat_le.2 (Nat.le_of_not_lt fun h5 => ?_)
      have := up (i := i + 1) (j := r.toNat) (by omega) (by omega)
      omega
    have h3 := endsOk_row he (fun y _ hy => ?_) hrx (UInt64.lt_iff_toNat_lt.2 (by omega))
    · rcases (Bool.or_eq_true _ _).mp h3 with h3 | h3
      · exact absurd h3 (kill _ (by rw [(last x (by omega)).2, hx, hik]; rfl))
      · have hw : c.succFrom (i + 1) < 2 ^ 32 := word_lt c _
        have he : (UInt64.ofNat e).toNat = e := by simp; omega
        generalize UInt64.ofNat e = y at he
        obtain ⟨h4, h5⟩ := rd_succs hb (k := x) (by omega)
        have h6 := succsOk_row (x := y) h3 (UInt64.le_iff_toNat_le.2 (by rw [h4, hx]; omega))
          (UInt64.lt_iff_toNat_lt.2 (by rw [h5, hx]; omega))
        have h7 := rd_succ hb (i := y) (by omega)
        have h8 := rd_start hb (small_of_word h7)
        rw [h7, he] at h8
        refine h6.imp (fun h => ?_) fun h => ⟨_, h8, h⟩
        rwa [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, h8] at h
    · obtain ⟨h4, h5⟩ := last y (hx ▸ UInt64.le_iff_toNat_le.1 hy)
      rw [UInt64.le_iff_toNat_le, h5]; omega

/-- Control does not leave the intervals `sc ≤ _ < se`, except from the locations `kl ≤ _ < ke` or to one of
those that `scopeOk` allows. -/
theorem closed_of_scopeOk (hs : Small se) (hk : Small ke)
    (h : scopeOk c.bytes (tables c.bytes) all lv le sc se kl ke sc = true) {k k' : Nat}
    (h1 : c.In sc.toNat se.toNat k) (hn : Next c k k') (hkill : ¬ c.Listed kl.toNat ke.toNat k) :
    c.In sc.toNat se.toNat k' ∨ ∃ x : UInt64, x.toNat = k' ∧
      (!all && !has c.bytes (tables c.bytes).tI x lv le || has c.bytes (tables c.bytes).tI x sc se) =
        true := by
  obtain ⟨m, m1, m2, m3, m4⟩ := h1
  have hz : (UInt64.ofNat m).toNat = m := by simp; omega
  generalize UInt64.ofNat m = z at hz
  have h5 := scopeOk_row (x := z) h (UInt64.le_iff_toNat_le.2 (by omega))
    (UInt64.lt_iff_toNat_lt.2 (by omega))
  have hi := rd2_interval hb (i := z) (by omega)
  rw [hz] at hi
  refine (stays_sound hb hB0 hB hk (small_of_word hi.high) (Nat.le_succ _) h5 (hi.low.symm ▸ m3)
    (hi.high.symm ▸ m4) hn hkill).imp_left fun h => ⟨m, m1, m2, ?_, ?_⟩
  · rw [← hi.low]; exact h.1
  · rw [← hi.high]; exact h.2

end

end Flow

end VP.Quick
