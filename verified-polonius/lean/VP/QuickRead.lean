/-
# The quick check: what reading and searching give
-/
import VP.Quick

namespace VP.Quick
open VP

/-- Numbers that occur as rows, starts and locations. Sums of a few of them do not overflow. -/
abbrev Small (i : UInt64) : Prop := i.toNat ≤ 2 ^ 33

/-- What is read is below `2 ^ 32`. -/
theorem word_lt (c : Outline) (i : Nat) : c.word i < 2 ^ 32 := by
  unfold Outline.word; split
  · exact u32At_lt ..
  · decide

/-- The next row. -/
private theorem toNat_next {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.1 h; have := n.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (show i.toNat + 1 < _ by omega)

/-- The row in the middle. -/
private theorem toNat_mid {i e : UInt64} (h : i < e) (he : Small e) :
    ((i + e) >>> 1).toNat = (i.toNat + e.toNat) / 2 := by
  have := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_shiftRight, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow _ 1

section
variable {c : Outline} (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

/-! ## Words -/

/-- `get32` is `load32`, now that a machine index is known to reach every byte. -/
private theorem toNat_get32 {u : USize} (r : Space c.bytes u 4) :
    (get32 c.bytes u r).toNat = u32At c.bytes u.toNat :=
  toNat_load32 ⟨hb ▸ c.bytes.usize.toNat_lt_size, r.le⟩

@[inherit_doc toNat_get32]
private theorem toNat_get64 {u : USize} (r : Space c.bytes u 8) :
    (get64 c.bytes u r).toNat = u32At c.bytes u.toNat + 2 ^ 32 * u32At c.bytes (u.toNat + 4) :=
  toNat_load64 ⟨hb ▸ c.bytes.usize.toNat_lt_size, r.le⟩

/-- `rd` reads word `i`, however large `i` is. -/
private theorem word_rd (i : UInt64) : (rd c.bytes i).toNat = c.word i.toNat := by
  unfold rd Outline.word
  split
  case isTrue h =>
    have h := word_le h
    rw [UInt32.toNat_toUInt64, toNat_get32 hb, toNat_byte (b := c.bytes) (by omega),
      if_pos (by omega)]
  case isFalse h =>
    rw [UInt64.lt_iff_toNat_lt, toNat_words] at h
    rw [if_neg (by omega)]; rfl

/-- `rd` reads word `i`. -/
theorem toNat_rd {i : UInt64} (hi : i.toNat < 2 ^ 40) : (rd c.bytes i).toNat = c.word i.toNat := by
  have _ := hi -- not needed any more, since `rd` compares 64 bits
  exact word_rd hb i

/-- `rd2` reads two words. -/
private theorem toNat_rd2 {i : UInt64} (hi : i.toNat < 2 ^ 40) :
    (rd2 c.bytes i).toNat = c.word i.toNat + 2 ^ 32 * c.word (i.toNat + 1) := by
  unfold rd2
  split
  case isTrue h =>
    have h := words_le h
    rw [toNat_get64 hb, toNat_byte (b := c.bytes) (by omega), Outline.word, Outline.word,
      if_pos (by omega), if_pos (by omega), Nat.mul_add]
  case isFalse =>
    have h0 := word_lt c i.toNat; have h1 := word_lt c (i.toNat + 1)
    have e : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (show i.toNat + 1 < _ by omega)
    have e32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, word_rd hb, word_rd hb, e, e32, Nat.or_comm,
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt h0,
      Nat.shiftLeft_eq]
    omega

/-- The first one is the low half, -/
theorem lo_rd2 {i : UInt64} (hi : i.toNat < 2 ^ 40) :
    (lo (rd2 c.bytes i)).toNat = c.word i.toNat := by
  have := word_lt c i.toNat
  rw [lo, UInt64.toNat_and, toNat_rd2 hb hi]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (by omega)

/-- and the second one the high half. -/
theorem hi_rd2 {i : UInt64} (h : i.toNat < 2 ^ 40) :
    (hi (rd2 c.bytes i)).toNat = c.word (i.toNat + 1) := by
  have := word_lt c i.toNat
  rw [hi, UInt64.toNat_shiftRight, toNat_rd2 hb h]
  exact (Nat.shiftRight_eq_div_pow _ 32).trans (by omega)

/-! ## Rows -/

/-- An interval, as the searches read it. -/
private theorem interval {i : UInt64} (hi : Small i) :
    (lo (rd2 c.bytes ((tables c.bytes).tI + 2 * i))).toNat = c.first i.toNat ∧
    (Quick.hi (rd2 c.bytes ((tables c.bytes).tI + 2 * i))).toNat = c.last i.toNat := by
  have ht : (tables c.bytes).tI.toNat = c.start 5 := word_rd hb 10
  have hs : c.start 5 < 2 ^ 32 := word_lt ..
  have e : ((tables c.bytes).tI + 2 * i).toNat = c.start 5 + 2 * i.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, ht]
    exact (Nat.add_mod_mod ..).trans (Nat.mod_eq_of_lt (show _ + 2 * i.toNat < _ by omega))
  rw [lo_rd2 hb (by omega), hi_rd2 hb (by omega), e]
  exact ⟨rfl, rfl⟩

/-- An entry of a list of locations. -/
private theorem entry {i : UInt64} (hi : Small i) :
    (rd c.bytes ((tables c.bytes).tL + i)).toNat = c.location i.toNat := by
  have ht : (tables c.bytes).tL.toNat = c.start 6 := word_rd hb 12
  have hs : c.start 6 < 2 ^ 32 := word_lt ..
  have e : ((tables c.bytes).tL + i).toNat = c.start 6 + 1 * i.toNat := by
    rw [UInt64.toNat_add, ht, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [word_rd hb, e]; rfl

/-! ## Searches -/

/-- What `has` finds is there. (It finds everything only if the intervals are in order.) -/
theorem has_sound {k i e : UInt64} (he : Small e)
    (h : has c.bytes (tables c.bytes).tI k i e = true) : c.In i.toNat e.toNat k.toNat := by
  fun_induction has c.bytes (tables c.bytes).tI k i e with
  | case1 i e _ m w _ hm ih =>
    have hm := UInt64.lt_iff_toNat_lt.1 hm
    obtain ⟨x, h1, h2, h3⟩ := ih (by omega) h
    exact ⟨x, h1, by omega, h3⟩
  | case3 i e hi m w hk hk' =>
    have hm : m.toNat = _ := toNat_mid hi he
    have hi := UInt64.lt_iff_toNat_lt.1 hi
    obtain ⟨a, b⟩ := interval hb (i := m) (by omega)
    rw [UInt64.lt_iff_toNat_lt, a] at hk
    rw [UInt64.le_iff_toNat_le, b] at hk'
    exact ⟨m.toNat, by omega, by omega, by omega, hk'⟩
  | case4 i e _ m w _ _ hm ih =>
    have hm := UInt64.lt_iff_toNat_lt.1 hm.1
    obtain ⟨x, h1, h2⟩ := ih he h
    exact ⟨x, by omega, h2⟩
  | case2 | case5 | case6 => cases h

/-- If `covers` says yes, then every location of the second intervals is in one of the first. -/
theorem covers_sound {i e j f : UInt64} (he : Small e) (hf : Small f)
    (h : covers c.bytes (tables c.bytes).tI i e j f = true) {k : Nat} :
    c.In j.toNat f.toNat k → c.In i.toNat e.toNat k := by
  fun_induction covers c.bytes (tables c.bytes).tI i e j f with
  | case1 i j hj hi v w hv ih =>
    rw [toNat_next hj, toNat_next hi] at ih
    have hi := UInt64.lt_iff_toNat_lt.1 hi; have hj := UInt64.lt_iff_toNat_lt.1 hj
    obtain ⟨a, b⟩ := interval hb (i := i) (by omega)
    obtain ⟨a', b'⟩ := interval hb (i := j) (by omega)
    have hv : rd2 _ _ = rd2 _ _ := eq_of_beq hv
    rw [← hv] at a' b'
    intro ⟨x, h1, h2, h3, h4⟩
    by_cases hx : x = j.toNat
    · subst hx; exact ⟨i.toNat, Nat.le_refl _, hi, by omega, by omega⟩
    · obtain ⟨y, h5, h6⟩ := ih h ⟨x, by omega, h2, h3, h4⟩
      exact ⟨y, by omega, h6⟩
  | case2 i j hj hi v w _ hv ih =>
    rw [toNat_next hj] at ih
    have hi := UInt64.lt_iff_toNat_lt.1 hi; have hj := UInt64.lt_iff_toNat_lt.1 hj
    obtain ⟨a, b⟩ := interval hb (i := i) (by omega)
    obtain ⟨a', b'⟩ := interval hb (i := j) (by omega)
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, a, b, a', b'] at hv
    intro ⟨x, h1, h2, h3, h4⟩
    by_cases hx : x = j.toNat
    · subst hx; exact ⟨i.toNat, Nat.le_refl _, hi, by omega, by omega⟩
    · exact ih h ⟨x, by omega, h2, h3, h4⟩
  | case3 i j _ hi v w _ _ ih =>
    rw [toNat_next hi] at ih
    intro h'
    obtain ⟨x, h1, h2⟩ := ih h h'
    exact ⟨x, by omega, h2⟩
  | case4 => cases h
  | case5 i j hj =>
    rw [UInt64.lt_iff_toNat_lt] at hj
    intro ⟨x, h1, h2, _⟩; omega

/-- What `listed` finds is there. -/
theorem listed_sound {k i e : UInt64} (he : Small e)
    (h : listed c.bytes (tables c.bytes).tL k i e = true) : c.Listed i.toNat e.toNat k.toNat := by
  fun_induction listed c.bytes (tables c.bytes).tL k i e with
  | case1 i e _ m x _ hm ih =>
    have hm := UInt64.lt_iff_toNat_lt.1 hm
    obtain ⟨y, h1, h2, h3⟩ := ih (by omega) h
    exact ⟨y, h1, by omega, h3⟩
  | case3 i e hi m x _ hk =>
    have hm : m.toNat = _ := toNat_mid hi he
    have hi := UInt64.lt_iff_toNat_lt.1 hi
    exact ⟨m.toNat, by omega, by omega, by rw [← entry hb (by omega), eq_of_beq hk]⟩
  | case4 i e _ m x _ _ hm ih =>
    have hm := UInt64.lt_iff_toNat_lt.1 hm.1
    obtain ⟨y, h1, h2⟩ := ih he h
    exact ⟨y, by omega, h2⟩
  | case2 | case5 | case6 => cases h

end

end VP.Quick
