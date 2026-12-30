/-
# The quick check: regions

What the check finds out about constraints and universal regions. Here and in the files after this
one, every loop of the check is first turned into a statement about the rows that it has seen, in the
words of `Outline.lean`: here these are `EdgeOk`, `UniversalOk` and `GroupOk`. The rules of `Spec.lean`
come last, and no loop occurs there.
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
    Halves (rd2 c.bytes ((tables c.bytes).tX + 14 * x)) (c.regionFrom x.toNat)
      (c.regionTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_live {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 14 * x + 2)) (c.liveFrom x.toNat)
      (c.liveTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_uses {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 14 * x + 4)) (c.useFrom x.toNat)
      (c.useTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_defs {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 14 * x + 6)) (c.defFrom x.toNat)
      (c.defTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_full {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 14 * x + 8)) (c.fullFrom x.toNat)
      (c.fullTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_fills {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 14 * x + 10)) (c.fillFrom x.toNat)
      (c.fillTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

theorem rd2_moves {x : UInt64} (h : Small x) :
    Halves (rd2 c.bytes ((tables c.bytes).tX + 14 * x + 12)) (c.moveFrom x.toNat)
      (c.moveTo x.toNat) := rd2_cell hb (toNat_tX hb) (by cell_index)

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

end Regions
open Regions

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
