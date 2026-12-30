/-
# The quick check: regions and liveness

If the constraints, universal regions and holders are in order, then a loan matters nowhere except
where the outline says that its region does; and universal regions have no undeclared relations.

First every loop of the check is turned into a statement about the rows that it has seen, in the
words of `Outline.lean`: `EdgeOk`, `UniversalOk`, `Ordered`, `IntervalOk`, `HolderOk`. The last
section takes these statements and the rules of `Spec.lean`; no loop occurs there. All of this is
in the namespace `Regions`; the two results are at the end.
-/
import VP.QuickRead
import VP.Theory

namespace VP.Quick
open VP

variable {c : Outline} {f : Facts}

namespace Regions

/-! ## Loops -/

theorem toNat_next {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.1 h
  have := n.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

/-- A loop over the rows `i ≤ _ < n` that succeeds (`F`) has seen each of them, and `P` was true. -/
theorem loop {P : Nat → Prop} {F : UInt64 → Prop} {n : UInt64}
    (step : ∀ i, i < n → F i → P i.toNat ∧ F (i + 1)) {i : UInt64} (h : F i) {k : Nat}
    (hi : i.toNat ≤ k) (hk : k < n.toNat) : P k := by
  induction hd : k - i.toNat generalizing i with
  | zero =>
    have e : i.toNat = k := by omega
    exact e ▸ (step i (UInt64.lt_iff_toNat_lt.2 (by omega)) h).1
  | succ d ih =>
    have hn : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have e := toNat_next hn
    exact ih (step i hn h).2 (by omega) (by omega)

theorem small_of_lt {i n : UInt64} (h : i < n) (hn : Small n) : Small i :=
  Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.1 h)) hn

theorem small_of_word {i : UInt64} {n : Nat} (h : i.toNat = c.word n) : Small i := by
  have := word_lt c n; unfold Small; omega

/-- A test that has to succeed before the loop goes on. -/
theorem of_not {a r : Bool} (h : (if (!a) = true then false else r) = true) :
    a = true ∧ r = true := by
  cases a <;> simp_all

/-! ## Bits -/

theorem bit_lo (w : UInt64) {j : Nat} (hj : j < 32) :
    (lo w).toNat.testBit j = w.toNat.testBit j := by
  have : (lo w).toNat = w.toNat % 2 ^ 32 := by
    rw [lo, UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  rw [this, Nat.testBit_mod_two_pow]; simp [hj]

theorem bit_hi (w : UInt64) (j : Nat) : (hi w).toNat.testBit j = w.toNat.testBit (32 + j) := by
  rw [hi, UInt64.toNat_shiftRight, Nat.testBit_shiftRight]; rfl

theorem lt_of_bit_hi {w : UInt64} {j : Nat} (h : (hi w).toNat.testBit j = true) : j < 32 := by
  refine Nat.lt_of_not_le fun hj => ?_
  rw [bit_hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt
    (Nat.pow_le_pow_right (by decide) (by omega)))] at h
  cases h

/-- A test of a single bit -/
theorem and_bit {w m : UInt64} {j : Nat} (hm : m.toNat = 2 ^ j) :
    w &&& m = 0 ↔ w.toNat.testBit j = false := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, hm]
  constructor
  · intro h
    simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using congrArg (Nat.testBit · j) h
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases e : j = i <;> simp_all

/-- and the test that bit 0 is there without bit 1. -/
theorem and_three {w : UInt64} :
    w &&& 3 = 1 ↔ w.toNat.testBit 0 = true ∧ w.toNat.testBit 1 = false := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  have h3 : (3 : UInt64).toNat = 2 ^ 2 - 1 := by decide
  rw [h3, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.testBit_eq_decide_div_mod_eq, UInt64.toNat_one, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

theorem flag_zero {w : UInt64} : w &&& 1 = 0 ↔ (lo w).toNat.testBit 0 = false := by
  rw [bit_lo w (by decide)]; exact and_bit rfl

theorem flag_one {w : UInt64} : w &&& 2 = 0 ↔ (lo w).toNat.testBit 1 = false := by
  rw [bit_lo w (by decide)]; exact and_bit rfl

/-- The test that `y`, as a set of 32 bits, is part of `x` -/
theorem bit_of_and {x y : UInt64} (h : y &&& (x ^^^ 0xffffffff) = 0) {j : Nat} (hj : j < 32)
    (hy : y.toNat.testBit j = true) : x.toNat.testBit j = true := by
  have hm : (0xffffffff : UInt64).toNat.testBit j = true :=
    (Nat.testBit_two_pow_sub_one 32 j).trans (decide_eq_true hj)
  have := congrArg (·.toNat.testBit j) h
  simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_and, Nat.testBit_xor, hm, hy] at this
  simpa using this

/-- and how it is done for the high halves. -/
theorem and_shift (x y : UInt64) : (y &&& (x ^^^ 0xffffffff00000000)) >>> 32 =
    hi y &&& (hi x ^^^ 0xffffffff) := by
  rw [UInt64.shiftRight_and, UInt64.shiftRight_xor]; rfl

/-! ## Cells

What the code reads, in the words of `Outline.lean`. -/

/-- `w` consists of the words `x` (low half) and `y`. -/
structure Halves (w : UInt64) (x y : Nat) : Prop where
  low : (lo w).toNat = x
  high : (hi w).toNat = y

section
variable (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

theorem toNat_tE : (tables c.bytes).tE.toNat = c.start 0 := toNat_rd hb (by decide)
theorem toNat_nE : (tables c.bytes).nE.toNat = c.edges := toNat_rd hb (by decide)
theorem toNat_tR : (tables c.bytes).tR.toNat = c.start 1 := toNat_rd hb (by decide)
theorem toNat_tU : (tables c.bytes).tU.toNat = c.start 2 := toNat_rd hb (by decide)
theorem toNat_nU : (tables c.bytes).nU.toNat = c.universals := toNat_rd hb (by decide)
theorem toNat_tX : (tables c.bytes).tX.toNat = c.start 4 := toNat_rd hb (by decide)
theorem toNat_nX : (tables c.bytes).nX.toNat = c.holders := toNat_rd hb (by decide)
theorem toNat_tI : (tables c.bytes).tI.toNat = c.start 5 := toNat_rd hb (by decide)
theorem toNat_tL : (tables c.bytes).tL.toNat = c.start 6 := toNat_rd hb (by decide)
theorem toNat_tB : (tables c.bytes).tB.toNat = c.start 7 := toNat_rd hb (by decide)
theorem toNat_tP : (tables c.bytes).tP.toNat = c.start 8 := toNat_rd hb (by decide)
theorem toNat_tH : (tables c.bytes).tH.toNat = c.start 10 := toNat_rd hb (by decide)
theorem toNat_tG : (tables c.bytes).tG.toNat = c.start 11 := toNat_rd hb (by decide)
theorem toNat_nG : (tables c.bytes).nG.toNat = c.groups := toNat_rd hb (by decide)

theorem toNat_nB (h : c.rows 7 ≠ 0) : (tables c.bytes).nB.toNat = c.blocks := by
  have e : (rd c.bytes 15).toNat = c.rows 7 := toNat_rd hb (by decide)
  have : (1 : UInt64) ≤ rd c.bytes 15 := by
    rw [UInt64.le_iff_toNat_le, e]; exact Nat.pos_of_ne_zero h
  show (rd c.bytes 15 - 1).toNat = _
  rw [UInt64.toNat_sub_of_le _ _ this, e]; rfl

theorem small_nB (h : c.rows 7 ≠ 0) : Small (tables c.bytes).nB := by
  have := word_lt c (2 * 7 + 1)
  rw [Small, toNat_nB hb h, Outline.blocks, Outline.rows]; omega

/-- Reading column `j` of row `r`; `e` says that `i` is its index, as `cell_index` finds out. -/
theorem rd_cell {i t : UInt64} {n a r j : Nat} (ht : t.toNat = c.start n)
    (e : t.toNat < 2 ^ 32 → i.toNat = t.toNat + (a * r + j) ∧ a * r + j < 2 ^ 39) :
    (rd c.bytes i).toNat = c.cell n a r j := by
  have hw : t.toNat < 2 ^ 32 := ht ▸ word_lt c _
  obtain ⟨e, h⟩ := e hw
  rw [toNat_rd hb (by omega), e, ht, ← Nat.add_assoc]; rfl

/-- The same for two columns at once. -/
theorem rd2_cell {i t : UInt64} {n a r j : Nat} (ht : t.toNat = c.start n)
    (e : t.toNat < 2 ^ 32 → i.toNat = t.toNat + (a * r + j) ∧ a * r + j < 2 ^ 39) :
    Halves (rd2 c.bytes i) (c.cell n a r j) (c.cell n a r (j + 1)) := by
  have hw : t.toNat < 2 ^ 32 := ht ▸ word_lt c _
  obtain ⟨e, h⟩ := e hw
  constructor
  · rw [lo_rd2 hb (by omega), e, ht, ← Nat.add_assoc]; rfl
  · rw [hi_rd2 hb (by omega), e, ht, ← Nat.add_assoc]; rfl

/-- Computes the index of a cell in a row that is `Small`: nothing overflows. -/
local macro "cell_index" : tactic => `(tactic| (
  intro
  simp (disch := omega) only [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt,
    UInt64.reduceToNat]
  omega))

theorem rd2_edge {i : UInt64} (h : Small i) : Halves (rd2 c.bytes ((tables c.bytes).tE + 2 * i))
    (c.edgeFrom i.toNat) (c.edgeTo i.toNat) := rd2_cell hb (toNat_tE hb) (by cell_index)

theorem rd_flags {r : UInt64} (h : Small r) :
    (rd c.bytes ((tables c.bytes).tR + 4 * r)).toNat = c.flags r.toNat :=
  rd_cell hb (toNat_tR hb) (by cell_index)

theorem rd2_region {r : UInt64} (h : Small r) : Halves (rd2 c.bytes ((tables c.bytes).tR + 4 * r))
    (c.flags r.toNat) (c.ends 0 r.toNat) := rd2_cell hb (toNat_tR hb) (by cell_index)

theorem rd2_spans {r : UInt64} (h : Small r) :
    Halves (rd2 c.bytes ((tables c.bytes).tR + 4 * r + 2)) (c.spanFrom r.toNat)
      (c.spanTo r.toNat) := rd2_cell hb (toNat_tR hb) (by cell_index)

theorem rd2_universal {j : UInt64} (h : Small j) :
    Halves (rd2 c.bytes ((tables c.bytes).tU + 2 * j)) (c.universal j.toNat) (c.known 0 j.toNat) :=
  rd2_cell hb (toNat_tU hb) (by cell_index)

theorem rd2_group {g : UInt64} (h : Small g) :
    Halves (rd2 c.bytes ((tables c.bytes).tG + 2 * g)) (c.endsAt g.toNat) (c.knownAt g.toNat) :=
  rd2_cell hb (toNat_tG hb) (by cell_index)

/-- Word `i` of those from word `a` on. -/
theorem rd_from {a i : UInt64} (ha : Small a) (hi : Small i) :
    (rd c.bytes (a + i)).toNat = c.word (a.toNat + i.toNat) := by
  unfold Small at ha hi
  have e : (a + i).toNat = a.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
  rw [toNat_rd hb (by omega), e]

theorem rd2_regions {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 8 * x)) (c.regionFrom x.toNat)
      (c.regionTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_live {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 8 * x + 2)) (c.liveFrom x.toNat)
      (c.liveTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_uses {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 8 * x + 4)) (c.useFrom x.toNat)
      (c.useTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_defs {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 8 * x + 6)) (c.defFrom x.toNat)
      (c.defTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_interval {i : UInt64} (h : Small i) :
    Halves (rd2 c.bytes ((tables c.bytes).tI + 2 * i)) (c.first i.toNat) (c.last i.toNat) :=
  rd2_cell hb (toNat_tI hb) (by cell_index)

theorem rd_location {i : UInt64} (h : Small i) :
    (rd c.bytes ((tables c.bytes).tL + i)).toNat = c.location i.toNat :=
  rd_cell hb (toNat_tL hb) (by cell_index)

theorem rd_start {k : UInt64} (h : Small k) :
    (rd c.bytes ((tables c.bytes).tB + 3 * k)).toNat = c.blockStart k.toNat :=
  rd_cell hb (toNat_tB hb) (by cell_index)

/-- Where the next block starts; the code has two ways to say it. -/
theorem rd_stop {k : UInt64} (h : Small k) :
    (rd c.bytes ((tables c.bytes).tB + 3 * k + 3)).toNat = c.blockStart (k.toNat + 1) ∧
      (rd c.bytes ((tables c.bytes).tB + 3 * (k + 1))).toNat = c.blockStart (k.toNat + 1) :=
  ⟨rd_cell hb (toNat_tB hb) (by cell_index), rd_cell hb (toNat_tB hb) (by cell_index)⟩

theorem rd_preds {k : UInt64} (h : Small k) :
    (rd c.bytes ((tables c.bytes).tB + 3 * k + 1)).toNat = c.predFrom k.toNat ∧
      (rd c.bytes ((tables c.bytes).tB + 3 * k + 4)).toNat = c.predFrom (k.toNat + 1) :=
  ⟨rd_cell hb (toNat_tB hb) (by cell_index), rd_cell hb (toNat_tB hb) (by cell_index)⟩

theorem rd_pred {i : UInt64} (h : Small i) :
    (rd c.bytes ((tables c.bytes).tP + i)).toNat = c.pred i.toNat :=
  rd_cell hb (toNat_tP hb) (by cell_index)

theorem rd_blockOf {k : UInt64} (h : Small k) :
    (rd c.bytes ((tables c.bytes).tH + k)).toNat = c.blockOf k.toNat :=
  rd_cell hb (toNat_tH hb) (by cell_index)

end

/-! ## Constraints -/

/-- What `edgesOk` finds out about a constraint `a` → `b`. -/
structure EdgeOk (c : Outline) (a b : Nat) : Prop where
  ends : ∀ j, (c.ends 0 b).testBit j = true → (c.ends 0 a).testBit j = true
  flag : (c.flags a).testBit 0 = true → (c.flags b).testBit 0 = true
  matters : (c.flags a).testBit 0 = true → ∀ k, c.Matters b k → c.Matters a k

theorem edgeOk (hb : c.bytes.usize.toNat = c.bytes.size)
    (h : edgesOk c.bytes (tables c.bytes).tE (tables c.bytes).tR (tables c.bytes).tI 0
      (tables c.bytes).nE = true) {i : Nat} (hi : i < c.edges) :
    EdgeOk c (c.edgeFrom i) (c.edgeTo i) := by
  refine loop (P := fun i => EdgeOk c (c.edgeFrom i) (c.edgeTo i))
    (F := fun i => edgesOk _ _ _ _ i _ = true) (fun i hn h => ?_) h (by simp)
    (by rw [toNat_nE hb]; exact hi)
  have si := small_of_lt hn (small_of_word (toNat_nE hb))
  unfold edgesOk at h
  simp only [hn, dif_pos, bne_iff_ne, beq_iff_eq, ne_eq, ite_not] at h
  obtain ⟨ea, eb⟩ := rd2_edge hb si
  generalize rd2 c.bytes ((tables c.bytes).tE + 2 * i) = e at *
  have sa := small_of_word ea
  have sb := small_of_word eb
  obtain ⟨xl, xh⟩ := rd2_region hb sa
  obtain ⟨yl, yh⟩ := rd2_region hb sb
  obtain ⟨vl, vh⟩ := rd2_spans hb sa
  obtain ⟨wl, wh⟩ := rd2_spans hb sb
  generalize rd2 c.bytes ((tables c.bytes).tR + 4 * lo e) = x at *
  generalize rd2 c.bytes ((tables c.bytes).tR + 4 * Quick.hi e) = y at *
  generalize rd2 c.bytes ((tables c.bytes).tR + 4 * lo e + 2) = v at *
  generalize rd2 c.bytes ((tables c.bytes).tR + 4 * Quick.hi e + 2) = w at *
  rw [ea] at xl xh vl vh
  rw [eb] at yl yh wl wh
  simp only [and_shift, flag_zero, flag_one, xl, yl] at h
  split at h
  case isFalse => cases h
  rename_i h0
  have he : ∀ j, (c.ends 0 (c.edgeTo i.toNat)).testBit j = true →
      (c.ends 0 (c.edgeFrom i.toNat)).testBit j = true := by
    intro j; rw [← xh, ← yh]; exact fun h => bit_of_and h0 (lt_of_bit_hi h) h
  split at h
  · rename_i h1; exact ⟨⟨he, by simp [h1], by simp [h1]⟩, h⟩
  split at h
  · cases h
  rename_i h2
  have hf : (c.flags (c.edgeFrom i.toNat)).testBit 0 = true →
      (c.flags (c.edgeTo i.toNat)).testBit 0 = true := fun _ => Bool.of_not_eq_false h2
  split at h
  case isFalse h3 => exact ⟨⟨he, hf, fun _ _ _ => .inl (Bool.of_not_eq_false h3)⟩, h⟩
  split at h
  case isFalse => cases h
  rename_i h4
  split at h
  case isFalse => cases h
  rename_i h5
  refine ⟨⟨he, hf, fun _ k hk => .inr ?_⟩, h⟩
  have hk := hk.resolve_left (by simp [h4])
  rw [← vl, ← vh]
  rw [← wl, ← wh] at hk
  rcases Bool.or_eq_true_iff.1 h5 with h5 | h5
  · rw [beq_iff_eq.1 h5]; exact hk
  · exact covers_sound hb (small_of_word vh) (small_of_word wh) h5 hk

/-- The same along any number of constraints. -/
theorem edgeOk_of_reach (d : c.Describes f)
    (hE : ∀ i, i < c.edges → EdgeOk c (c.edgeFrom i) (c.edgeTo i)) {a b : Nat}
    (h : Theory.StaticReach f a b) : EdgeOk c a b := by
  induction h with
  | refl => exact ⟨fun _ h => h, fun h => h, fun _ _ h => h⟩
  | step _ e ih =>
    obtain ⟨p, e⟩ := e
    obtain ⟨i, hi, rfl, rfl⟩ := d.edge _ _ _ e
    have e := hE i hi
    exact ⟨fun j h => ih.ends j (e.ends j h), fun h => e.flag (ih.flag h),
      fun h k hk => ih.matters h k (e.matters (ih.flag h) k hk)⟩

/-! ## Universal regions -/

/-- What `universalsOk` finds out about universal region number `j`. -/
structure UniversalOk (c : Outline) (conditions : Bool) (j : Nat) : Prop where
  own : j < 32 → (c.ends 0 (c.universal j)).testBit j = true
  known : conditions = false →
    ∀ i, (c.ends 0 (c.universal j)).testBit i = true → (c.known 0 j).testBit i = true
  everywhere : (c.flags (c.universal j)).testBit 0 = true →
    (c.flags (c.universal j)).testBit 1 = true

theorem universalOk (hb : c.bytes.usize.toNat = c.bytes.size) {conditions : Bool}
    (h : universalsOk c.bytes (tables c.bytes).tU (tables c.bytes).tR conditions 0
      (tables c.bytes).nU = true)
    {j : Nat} (hj : j < c.universals) : UniversalOk c conditions j := by
  refine loop (P := UniversalOk c conditions) (F := fun j => universalsOk _ _ _ _ j _ = true)
    (fun j hn h => ?_) h (by simp) (by rw [toNat_nU hb]; exact hj)
  have sj := small_of_lt hn (small_of_word (toNat_nU hb))
  unfold universalsOk at h
  simp only [hn, dif_pos, beq_iff_eq] at h
  obtain ⟨ul, uh⟩ := rd2_universal hb sj
  generalize rd2 c.bytes ((tables c.bytes).tU + 2 * j) = u at *
  obtain ⟨xl, xh⟩ := rd2_region hb (small_of_word ul)
  generalize rd2 c.bytes ((tables c.bytes).tR + 4 * lo u) = x at *
  rw [ul] at xl xh
  split at h
  · cases h
  rename_i h0
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  refine ⟨⟨fun hj => ?_, fun hc i => ?_, fun h => ?_⟩, h⟩
  · have e : (32 + j).toNat % 64 = 32 + j.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hj : j < 32 := UInt64.lt_iff_toNat_lt.2 hj
    simp only [hj, decide_true, Bool.true_and, beq_iff_eq] at h0
    rw [and_bit (j := 0) rfl, UInt64.toNat_shiftRight, Nat.testBit_shiftRight, e] at h0
    rw [← xh, bit_hi]; exact Bool.of_not_eq_false h0
  · simp only [hc, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at h1
    rw [← xh, ← uh]; exact fun h => bit_of_and h1 (lt_of_bit_hi h) h
  · rw [and_three, ← bit_lo x (by decide), ← bit_lo x (by decide), xl] at h2
    simpa [h] using h2

/-! ## Groups of universal regions -/

/-- What is found out about group `g`. -/
structure GroupOk (c : Outline) (conditions : Bool) (g : Nat) : Prop where
  edge : ∀ i, i < c.edges → ∀ j, (c.ends g (c.edgeTo i)).testBit j = true →
    (c.ends g (c.edgeFrom i)).testBit j = true
  own : ∀ j, j < c.universals → j / 32 = g → (c.ends g (c.universal j)).testBit (j % 32) = true
  known : conditions = false → ∀ i, i < c.universals →
    ∀ j, (c.ends g (c.universal i)).testBit j = true → (c.known g i).testBit j = true

/-- `edgesOk` and `universalsOk` look at the first group, -/
theorem groupOk_zero {conditions : Bool}
    (hE : ∀ i, i < c.edges → EdgeOk c (c.edgeFrom i) (c.edgeTo i))
    (hU : ∀ j, j < c.universals → UniversalOk c conditions j) : GroupOk c conditions 0 where
  edge i hi := (hE i hi).ends
  own j hj h := by
    have h : j < 32 := by omega
    rw [Nat.mod_eq_of_lt h]; exact (hU j hj).own h
  known hc i hi := (hU i hi).known hc

theorem lt_of_bit_word {n j : Nat} (h : (c.word n).testBit j = true) : j < 32 := by
  refine Nat.lt_of_not_le fun hj => ?_
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_lt c n)
    (Nat.pow_le_pow_right (by decide) hj))] at h
  cases h

/-- and `groupsOk` at the others. -/
theorem groupOk (hb : c.bytes.usize.toNat = c.bytes.size) {conditions : Bool}
    (h : groupsOk c.bytes (tables c.bytes) conditions 1 (tables c.bytes).nG = true)
    {g : Nat} (h1 : 1 ≤ g) (hg : g < c.groups) : GroupOk c conditions g := by
  suffices h : g ≠ 0 → GroupOk c conditions g from h (by omega)
  refine loop (P := fun g => g ≠ 0 → GroupOk c conditions g)
    (F := fun g => groupsOk c.bytes (tables c.bytes) conditions g (tables c.bytes).nG = true)
    (fun g hn h => ?_) (i := 1) h h1 (by rw [toNat_nG hb]; exact hg)
  have sg := small_of_lt hn (small_of_word (toNat_nG hb))
  unfold groupsOk at h
  simp only [hn, dif_pos] at h
  obtain ⟨el, eh⟩ := rd2_group hb sg
  generalize rd2 c.bytes ((tables c.bytes).tG + 2 * g) = w at *
  split at h
  case isFalse => cases h
  rename_i h0
  obtain ⟨hE, hU⟩ := Bool.and_eq_true_iff.1 h0
  refine ⟨fun h0 => ?_, h⟩
  have se := small_of_word el
  have sk := small_of_word eh
  have ends {r : UInt64} {n : Nat} (hr : r.toNat = c.word n) :
      (rd c.bytes (lo w + r)).toNat = c.ends g.toNat r.toNat := by
    rw [rd_from hb se (small_of_word hr), el, Outline.ends, if_neg h0]
  have known {i : UInt64} (hi : Small i) :
      (rd c.bytes (Quick.hi w + i)).toNat = c.known g.toNat i.toNat := by
    rw [rd_from hb sk hi, eh, Outline.known, if_neg h0]
  have bit {r j : Nat} (h : (c.ends g.toNat r).testBit j = true) : j < 32 := by
    rw [Outline.ends, if_neg h0] at h; exact lt_of_bit_word h
  -- what the two loops say about a row
  have hE {i : Nat} (hi : i < c.edges) : ∀ j, (c.ends g.toNat (c.edgeTo i)).testBit j = true →
      (c.ends g.toNat (c.edgeFrom i)).testBit j = true := by
    refine loop (P := fun i => ∀ j, (c.ends g.toNat (c.edgeTo i)).testBit j = true →
        (c.ends g.toNat (c.edgeFrom i)).testBit j = true)
      (F := fun i => groupEdgesOk c.bytes (tables c.bytes).tE (lo w) i (tables c.bytes).nE = true)
      (fun i hn h => ?_) hE (Nat.zero_le _)
      (by rw [toNat_nE hb]; exact hi)
    unfold groupEdgesOk at h
    simp only [hn, dif_pos, bne_iff_ne, ne_eq, ite_not] at h
    obtain ⟨ea, eb⟩ := rd2_edge hb (small_of_lt hn (small_of_word (toNat_nE hb)))
    split at h
    case isFalse => cases h
    rename_i h1
    refine ⟨fun j => ?_, h⟩
    rw [← ea, ← eb, ← ends ea, ← ends eb]
    exact fun h => bit_of_and h1 (by rw [ends eb] at h; exact bit h) h
  have hU {i : Nat} (hi : i < c.universals) :
      (i / 32 = g.toNat → (c.ends g.toNat (c.universal i)).testBit (i % 32) = true) ∧
      (conditions = false → ∀ j, (c.ends g.toNat (c.universal i)).testBit j = true →
        (c.known g.toNat i).testBit j = true) := by
    refine loop (P := fun i =>
        (i / 32 = g.toNat → (c.ends g.toNat (c.universal i)).testBit (i % 32) = true) ∧
        (conditions = false → ∀ j, (c.ends g.toNat (c.universal i)).testBit j = true →
          (c.known g.toNat i).testBit j = true))
      (F := fun i => groupUniversalsOk c.bytes (tables c.bytes).tU (lo w) (Quick.hi w) g conditions i
        (tables c.bytes).nU = true) (fun i hn h => ?_) hU (Nat.zero_le _)
      (by rw [toNat_nU hb]; exact hi)
    have si := small_of_lt hn (small_of_word (toNat_nU hb))
    unfold groupUniversalsOk at h
    simp only [hn, dif_pos] at h
    obtain ⟨ul, -⟩ := rd2_universal hb si
    have hx := ends ul
    rw [ul] at hx
    generalize rd c.bytes (lo w + lo (rd2 c.bytes ((tables c.bytes).tU + 2 * i))) = x at *
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    refine ⟨⟨fun hg => ?_, fun hc j hj => ?_⟩, h⟩
    · have e : (i >>> 5 == g) = true := by
        rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight]
        exact (Nat.shiftRight_eq_div_pow _ 5).trans hg
      have e' : (i &&& 31).toNat % 64 = i.toNat % 32 := by
        rw [UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]; omega
      simp only [e, Bool.true_and, beq_iff_eq] at h1
      rw [and_bit (j := 0) rfl, UInt64.toNat_shiftRight, Nat.testBit_shiftRight, e'] at h1
      rw [← hx]; exact Bool.of_not_eq_false h1
    · simp only [hc, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at h2
      rw [← known si]
      exact bit_of_and h2 (bit hj) (hx ▸ hj)
  exact ⟨fun i hi => hE hi, fun j hj => (hU hj).1, fun hc i hi => (hU hi).2 hc⟩

/-- Along any number of constraints. -/
theorem GroupOk.reach {conditions : Bool} {g : Nat} (ok : GroupOk c conditions g)
    (d : c.Describes f) {a b : Nat} (h : Theory.StaticReach f a b) {j : Nat} :
    (c.ends g b).testBit j = true → (c.ends g a).testBit j = true := by
  induction h with
  | refl => exact id
  | step _ e ih =>
    obtain ⟨p, e⟩ := e
    obtain ⟨i, hi, rfl, rfl⟩ := d.edge _ _ _ e
    exact fun h => ih (ok.edge i hi j h)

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

/-! ## Liveness -/

/-- Location `k` is one where holder `x` is live, or one that defines it. -/
def Passes (c : Outline) (x k : Nat) : Prop :=
  c.In (c.liveFrom x) (c.liveTo x) k ∨ c.Listed (c.defFrom x) (c.defTo x) k

/-- Every predecessor of block `j` ends at such a location. -/
def Enters (c : Outline) (x j : Nat) : Prop :=
  ∀ e k, c.predFrom j ≤ e → e < c.predFrom (j + 1) → c.blockStart (c.pred e + 1) = k + 1 →
    Passes c x k

/-- What `liveOk` finds out about interval `i` where holder `x` is live: control flow gets into it
only from such locations, be it to its first location or to a block that starts in it. -/
structure IntervalOk (c : Outline) (x i : Nat) : Prop where
  first : ∀ k, c.first i = k + 1 → (∀ j, j ≤ c.blocks → c.blockStart j ≠ k + 1) → Passes c x k
  block : ∀ j, j < c.blocks → c.first i ≤ c.blockStart j → c.blockStart j ≤ c.last i →
    Enters c x j

/-- The arguments of the loops for holder `x`: where it is live, and its definitions. -/
structure Given (c : Outline) (x : Nat) (lv le dv de : UInt64) : Prop where
  lv : lv.toNat = c.liveFrom x
  le : le.toNat = c.liveTo x
  dv : dv.toNat = c.defFrom x
  de : de.toNat = c.defTo x

section
variable {x : Nat} {lv le dv de : UInt64} (hb : c.bytes.usize.toNat = c.bytes.size)
  (g : Given c x lv le dv de)
include hb g

theorem predsOk_enters {j : UInt64} (sj : Small j)
    (h : predsOk c.bytes (tables c.bytes) lv le dv de
      (rd c.bytes ((tables c.bytes).tB + 3 * j + 1))
      (rd c.bytes ((tables c.bytes).tB + 3 * j + 4)) = true) : Enters c x j.toNat := by
  obtain ⟨ei, ee⟩ := rd_preds hb sj
  generalize rd c.bytes ((tables c.bytes).tB + 3 * j + 1) = i at *
  generalize rd c.bytes ((tables c.bytes).tB + 3 * j + 4) = e at *
  intro n k h₁ h₂
  revert k
  refine loop (P := fun n => ∀ k, c.blockStart (c.pred n + 1) = k + 1 → Passes c x k)
    (F := fun i => predsOk _ _ _ _ _ _ i _ = true) (fun i hn h => ?_) h (by rw [ei]; exact h₁)
    (by rw [ee]; exact h₂)
  have si := small_of_lt hn (small_of_word ee)
  unfold predsOk at h
  simp only [hn, dif_pos] at h
  have ep := rd_pred hb si
  generalize rd c.bytes ((tables c.bytes).tP + i) = p at *
  have eq := (rd_stop hb (small_of_word ep)).2
  generalize rd c.bytes ((tables c.bytes).tB + 3 * (p + 1)) = q at *
  split at h
  case isFalse => cases h
  rename_i h0
  refine ⟨fun k hk => ?_, h⟩
  rw [ep, hk] at eq
  have ek : (q - 1).toNat = k := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, eq]; simp), eq]; simp
  rcases Bool.or_eq_true_iff.1 h0 with h0 | h0
  · have := has_sound hb (small_of_word g.le) h0
    rw [g.lv, g.le, ek] at this; exact .inl this
  · have := listed_sound hb (small_of_word g.de) h0
    rw [g.dv, g.de, ek] at this; exact .inr this

theorem startsOk_enters (hB0 : c.rows 7 ≠ 0) (hB : Ordered c) {z k : UInt64}
    (h : startsOk c.bytes (tables c.bytes) lv le dv de z k = true) {j : Nat}
    (h₁ : k.toNat ≤ j) (h₂ : j < c.blocks) (hz : c.blockStart j ≤ z.toNat) : Enters c x j := by
  revert hz
  refine loop (P := fun j => c.blockStart j ≤ z.toNat → Enters c x j) (n := (tables c.bytes).nB)
    (F := fun k => startsOk _ _ _ _ _ _ _ k = true ∨ z.toNat < c.blockStart k.toNat)
    (fun k hn h => ?_) (.inl h) h₁ (by rw [toNat_nB hb hB0]; exact h₂)
  have sk := small_of_lt hn (small_nB hb hB0)
  have hs := hB k.toNat (by rw [← toNat_nB hb hB0]; exact UInt64.lt_iff_toNat_lt.1 hn)
  -- once a block starts after `z`, all the others do
  have past : z.toNat < c.blockStart k.toNat →
      (c.blockStart k.toNat ≤ z.toNat → Enters c x k.toNat) ∧
        (startsOk c.bytes (tables c.bytes) lv le dv de z (k + 1) = true ∨
          z.toNat < c.blockStart (k + 1).toNat) :=
    fun hz => ⟨fun h => by omega, .inr (by rw [toNat_next hn]; omega)⟩
  rcases h with h | h
  case inr => exact past h
  unfold startsOk at h
  simp only [hn, dif_pos, UInt64.le_iff_toNat_le, rd_start hb sk] at h
  split at h
  case isFalse hz => exact past (Nat.lt_of_not_le hz)
  split at h
  case isFalse => cases h
  rename_i h0
  exact ⟨fun _ => predsOk_enters hb g sk h0, .inl h⟩

theorem intervalOk (hB0 : c.rows 7 ≠ 0) (hB : Ordered c)
    (h : liveOk c.bytes (tables c.bytes) lv le dv de lv = true) {i : Nat}
    (h₁ : c.liveFrom x ≤ i) (h₂ : i < c.liveTo x) : IntervalOk c x i := by
  refine loop (P := IntervalOk c x) (F := fun i => liveOk _ _ _ _ _ _ i = true)
    (fun i hn h => ?_) h (by rw [g.lv]; exact h₁) (by rw [g.le]; exact h₂)
  have si := small_of_lt hn (small_of_word g.le)
  unfold liveOk at h
  simp only [hn, dif_pos] at h
  obtain ⟨ea, ez⟩ := rd2_interval hb si
  generalize rd2 c.bytes ((tables c.bytes).tI + 2 * i) = w at *
  have sk := small_of_word (rd_blockOf hb (small_of_word ea))
  generalize rd c.bytes ((tables c.bytes).tH + lo w) = k at *
  have es := rd_start hb sk
  generalize rd c.bytes ((tables c.bytes).tB + 3 * k) = s at *
  obtain ⟨h1, h⟩ := of_not h
  obtain ⟨h2, h⟩ := of_not h
  obtain ⟨h3, h⟩ := of_not h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨hk, hs⟩, -⟩ := h1
  have ek := toNat_next hk
  rw [UInt64.lt_iff_toNat_lt, toNat_nB hb hB0] at hk
  rw [UInt64.le_iff_toNat_le, es, ea] at hs
  refine ⟨⟨fun m hm hj => ?_, fun j hj hf hl => ?_⟩, h⟩
  · have hne : ¬ (s == lo w) = true := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, es, ea, hm]; exact hj _ (Nat.le_of_lt hk)
    rw [if_neg hne] at h2
    have em : (lo w - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ea, hm]; simp), ea, hm]; simp
    have := listed_sound hb (small_of_word g.de) h2
    rw [g.dv, g.de, em] at this; exact .inr this
  · rcases Nat.lt_trichotomy j k.toNat with hjk | rfl | hjk
    · have := hB.lt hjk (Nat.le_of_lt hk); omega
    · have he : (s == lo w) = true := by rw [beq_iff_eq, ← UInt64.toNat_inj, es, ea]; omega
      rw [if_pos he] at h2
      exact predsOk_enters hb g sk h2
    · exact startsOk_enters hb g hB0 hB h3 (by omega) hj (by rw [ez]; exact hl)

end

/-! ## Holders -/

/-- A loan may get to region `r`, and it does not matter everywhere. -/
def Limited (c : Outline) (r : Nat) : Prop :=
  (c.flags r).testBit 0 = true ∧ (c.flags r).testBit 1 = false

theorem regionsOk_ne_zero {b : ByteArray} {tR tI lv le r e need : UInt64} (h : need ≠ 0) :
    regionsOk b tR tI lv le r e need ≠ 0 := by
  fun_induction regionsOk b tR tI lv le r e need <;> simp_all

/-- What `holdersOk` finds out about holder `x` if its region `r` is limited. -/
structure HolderOk (c : Outline) (x r : Nat) : Prop where
  spans : ∀ k, c.In (c.liveFrom x) (c.liveTo x) k → c.In (c.spanFrom r) (c.spanTo r) k
  used : c.useFrom x ≠ 0
  uses : ∀ k, c.Listed (c.useFrom x) (c.useTo x) k → c.In (c.liveFrom x) (c.liveTo x) k
  live : ∀ i, c.liveFrom x ≤ i → i < c.liveTo x → IntervalOk c x i

section
variable (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

theorem allIn_uses {lv le i e : UInt64} (sl : Small le) (se : Small e)
    (h : allIn c.bytes (tables c.bytes) lv le i e = true) {k : Nat} :
    c.Listed i.toNat e.toNat k → c.In lv.toNat le.toNat k := by
  rintro ⟨n, h₁, h₂, rfl⟩
  refine loop (P := fun n => c.In lv.toNat le.toNat (c.location n))
    (F := fun i => allIn _ _ _ _ i _ = true) (fun i hn h => ?_) h h₁ h₂
  unfold allIn at h
  simp only [hn, dif_pos] at h
  split at h
  case isFalse => cases h
  rename_i h0
  have := has_sound hb sl h0
  rw [rd_location hb (small_of_lt hn se)] at this
  exact ⟨this, h⟩

/-- `regionsOk` answers 0 only if no region is limited, -/
theorem regionsOk_zero {lv le r e : UInt64} (se : Small e)
    (h : regionsOk c.bytes (tables c.bytes).tR (tables c.bytes).tI lv le r e 0 = 0) {i : Nat}
    (h₁ : r.toNat ≤ i) (h₂ : i < e.toNat) : ¬ Limited c i := by
  refine loop (P := fun i => ¬ Limited c i) (F := fun r => regionsOk _ _ _ _ _ r _ 0 = 0)
    (fun r hn h => ?_) h h₁ h₂
  unfold regionsOk at h
  simp only [hn, dif_pos, beq_iff_eq, and_three, rd_flags hb (small_of_lt hn se)] at h
  split at h
  · split at h
    · exact absurd h (regionsOk_ne_zero (by decide))
    · cases h
  · rename_i h0; exact ⟨h0, h⟩

/-- and it answers 2 if a limited one does not matter in all of the intervals `lv ≤ _ < le`. -/
theorem regionsOk_two {lv le r e need : UInt64} (sl : Small le) (se : Small e)
    (h : regionsOk c.bytes (tables c.bytes).tR (tables c.bytes).tI lv le r e need ≠ 2) {i : Nat}
    (h₁ : r.toNat ≤ i) (h₂ : i < e.toNat) (hi : Limited c i) {k : Nat}
    (hk : c.In lv.toNat le.toNat k) : c.In (c.spanFrom i) (c.spanTo i) k := by
  revert hi
  refine loop (P := fun i => Limited c i → c.In (c.spanFrom i) (c.spanTo i) k)
    (F := fun r => ∃ need, regionsOk _ _ _ _ _ r _ need ≠ 2) (fun r hn h => ?_) ⟨_, h⟩ h₁ h₂
  have sr := small_of_lt hn se
  obtain ⟨need, h⟩ := h
  unfold regionsOk at h
  simp only [hn, dif_pos, beq_iff_eq, and_three, rd_flags hb sr] at h
  split at h
  case isFalse h0 => exact ⟨fun h => absurd h h0, _, h⟩
  split at h
  case isFalse => exact absurd rfl h
  rename_i h1
  obtain ⟨vl, vh⟩ := rd2_spans hb sr
  have := covers_sound hb (small_of_word vh) sl h1 hk
  rw [vl, vh] at this
  exact ⟨fun _ => this, _, h⟩

theorem holderOk (hB0 : c.rows 7 ≠ 0) (hB : Ordered c)
    (h : holdersOk c.bytes (tables c.bytes) (tables c.bytes).tX (tables c.bytes).tR 0
      (tables c.bytes).nX = true) {x r : Nat} (hx : x < c.holders) (h₁ : c.regionFrom x ≤ r)
    (h₂ : r < c.regionTo x) (hr : Limited c r) : HolderOk c x r := by
  revert r
  refine loop (P := fun x => ∀ {r}, c.regionFrom x ≤ r → r < c.regionTo x → Limited c r →
      HolderOk c x r) (F := fun x => holdersOk _ _ _ _ x _ = true) (i := 0) (fun x hn h => ?_) h
    (by simp) (by rw [toNat_nX hb]; exact hx)
  have sx := small_of_lt hn (small_of_word (toNat_nX hb))
  unfold holdersOk at h
  simp only [hn, dif_pos] at h
  obtain ⟨rl, rh⟩ := rd2_regions hb sx
  obtain ⟨ll, lh⟩ := rd2_live hb sx
  obtain ⟨ul, uh⟩ := rd2_uses hb sx
  obtain ⟨dl, dh⟩ := rd2_defs hb sx
  generalize rd2 c.bytes ((tables c.bytes).tX + 8 * x) = r at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 8 * x + 2) = l at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 8 * x + 4) = u at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 8 * x + 6) = d at *
  have sr := small_of_word rh
  have sl := small_of_word lh
  split at h
  · rename_i h0
    refine ⟨fun h₁ h₂ hr => absurd hr ?_, h⟩
    exact regionsOk_zero hb sr (beq_iff_eq.1 h0) (by rw [rl]; exact h₁) (by rw [rh]; exact h₂)
  split at h
  · cases h
  rename_i h2
  split at h
  case isFalse => cases h
  rename_i h3
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
  obtain ⟨⟨hu, ha⟩, hv⟩ := h3
  refine ⟨fun {i} h₁ h₂ hi => ⟨fun k hk => ?_, ?_, fun k hk => ?_, fun i => ?_⟩, h⟩
  · rw [← ll, ← lh] at hk
    exact regionsOk_two hb sl sr (fun e => h2 (beq_iff_eq.2 e)) (by rw [rl]; exact h₁)
      (by rw [rh]; exact h₂) hi hk
  · rw [← ul]; exact fun e => hu (UInt64.toNat_inj.1 e)
  · rw [← ul, ← uh] at hk
    rw [← ll, ← lh]; exact allIn_uses hb sl (small_of_word uh) ha hk
  · exact intervalOk hb ⟨ll, lh, dl, dh⟩ hB0 hB hv

end

/-! ## The rules -/

/-- Backwards along the control flow, a holder stays live up to its definitions. -/
theorem live_step (d : c.Describes f) (h0 : 0 < c.loans) {x : Nat}
    (hx : ∀ i, c.liveFrom x ≤ i → i < c.liveTo x → IntervalOk c x i) {p q : Nat}
    (he : f.cfg_edge.Has p q) (hd : ∀ k, p = 2 * k + 1 → ¬ c.Listed (c.defFrom x) (c.defTo x) k)
    (hq : c.In (c.liveFrom x) (c.liveTo x) (q / 2)) :
    c.In (c.liveFrom x) (c.liveTo x) (p / 2) := by
  obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, h⟩⟩ := d.flow h0 p q he
  · rwa [show (2 * k + 1) / 2 = 2 * k / 2 by omega] at hq
  rw [show (2 * k + 1) / 2 = k by omega]
  suffices h : Passes c x k from h.resolve_right (hd k rfl)
  rcases h with ⟨rfl, hs⟩ | ⟨i, j, hi, hj, hk, rfl, ⟨e, h₁, h₂, rfl⟩, -⟩
  · rw [show 2 * (k + 1) / 2 = k + 1 by omega] at hq
    obtain ⟨n, hn, hn', hf, hl⟩ := hq
    rcases Nat.lt_or_ge k (c.first n) with hf' | hf'
    · exact (hx n hn hn').first k (by omega) hs
    · exact .inl ⟨n, hn, hn', hf', by omega⟩
  · rw [show 2 * c.blockStart j / 2 = c.blockStart j by omega] at hq
    obtain ⟨n, hn, hn', hf, hl⟩ := hq
    exact (hx n hn hn').block j hj hf hl e k h₁ h₂ hk

/-- Where a holder of region `r` is live, `r` matters if a loan may get there. Being live is given
as a search: backwards from the uses, without entering a definition. -/
theorem matters_of_live (d : c.Describes f) (h0 : 0 < c.loans) {x r : Nat}
    {uses defines : Nat → Prop} (hx : c.Holds x r uses defines)
    (ok : Limited c r → HolderOk c x r) (hr : (c.flags r).testBit 0 = true) {p : Nat}
    (h : Reach uses (fun q p => f.cfg_edge.Has p q) (fun _ => True) (fun p => ¬ defines p) p) :
    c.Matters r (p / 2) := by
  cases ha : (c.flags r).testBit 1 with
  | true => exact .inl ha
  | false =>
    have ok := ok ⟨hr, ha⟩
    refine .inr (ok.spans _ ?_)
    induction h with
    | seed h => exact ok.uses _ (hx.uses ok.used _ h)
    | step _ _ he hd ih =>
      exact live_step d h0 ok.live he (fun k hk hl => hd (hk ▸ hx.defines k hl)) ih

end Regions
open Regions

theorem matters_of_loanMaybeLive (d : c.Describes f) (hb : c.bytes.usize.toNat = c.bytes.size)
    (hE : edgesOk c.bytes (tables c.bytes).tE (tables c.bytes).tR (tables c.bytes).tI 0
      (tables c.bytes).nE = true)
    {conditions : Bool}
    (hU : universalsOk c.bytes (tables c.bytes).tU (tables c.bytes).tR conditions 0
      (tables c.bytes).nU = true)
    (hB0 : c.rows 7 ≠ 0)
    (hB : blocksOk c.bytes (tables c.bytes).tB 0 (tables c.bytes).nB
      (rd c.bytes (tables c.bytes).tB) = true)
    (hX : holdersOk c.bytes (tables c.bytes) (tables c.bytes).tX (tables c.bytes).tR 0
      (tables c.bytes).nX = true)
    {l p : Nat} (hl : (c.flags (c.loanRegion l)).testBit 0 = true)
    (h : Theory.LoanMaybeLive f l p) : c.Matters (c.loanRegion l) (p / 2) := by
  obtain ⟨o, ⟨_, _, hi, hr⟩, ho⟩ := h
  obtain ⟨hn, rfl, -⟩ := d.loan _ _ _ hi
  have h0 : 0 < c.loans := Nat.zero_lt_of_lt hn
  have e := edgeOk_of_reach d (fun _ => edgeOk hb hE) hr
  have ok {x : Nat} {uses defines : Nat → Prop} (hx : c.Holds x o uses defines) :=
    holderOk hb hB0 (ordered hb hB0 hB) hX hx.holder hx.lower hx.upper
  refine e.matters hl _ ?_
  rcases ho with ⟨v, hv, ho⟩ | ⟨v, hv, ho⟩ | ⟨ho, -⟩
  · obtain ⟨x, hx⟩ := d.drop h0 v o ho
    exact matters_of_live d h0 hx (ok hx) (e.flag hl) (Theory.reach_mono (fun _ h => h.1)
      (fun _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃.1⟩) ((Theory.varDropLive_iff_reach f).1 hv))
  · obtain ⟨x, hx⟩ := d.use h0 v o ho
    exact matters_of_live d h0 hx (ok hx) (e.flag hl) ((Theory.varLive_iff_reach f).1 hv)
  · obtain ⟨j, hj, rfl⟩ := d.universal o ho
    exact .inl ((universalOk hb hU hj).everywhere (e.flag hl))

/-- Every undeclared relation is one of the conditions, if there may be any. -/
theorem condition_of_subsetError {conditions : Bool} (d : c.Describes f)
    (ok : ∀ j, j < c.universals → GroupOk c conditions (j / 32)) {a b p : Nat}
    (h : Spec.SubsetError f a b p) : conditions = true ∧ c.Condition a b := by
  obtain ⟨ha, hb, hne, hk, hr⟩ := Theory.subsetError_filter f h
  obtain ⟨i, hi, rfl⟩ := d.universal a ha
  obtain ⟨j, hj, rfl⟩ := d.universal b hb
  have ho : c.Outlives (c.universal i) j := (ok j hj).reach d hr ((ok j hj).own j hj rfl)
  have hn : ¬ c.Known i j := fun h => (d.known i j hi hj h).elim hne hk
  exact ⟨Bool.of_not_eq_false fun hc => hn ((ok j hj).known hc i hi _ ho),
    i, j, hi, hj, rfl, rfl, ho, hn⟩

end VP.Quick
