/-
# The quick check: liveness

If the constraints, universal regions and holders are in order, then a loan matters nowhere except
where the outline says that its region does.

As before, first every loop is turned into a statement in the words of `Outline.lean`: `IntervalOk`,
`FullOk` and `HolderOk`. The last section takes these statements and the rules. All of this is in the
namespace `Lives`; the result is at the end.
-/
import VP.QuickFlow

namespace VP.Quick
open VP

variable {c : Outline} {f : Facts}

namespace Lives
open Regions Flow

/-! ## Liveness -/

/-- Holder `x` holds nothing after location `k`: nothing was there before, or it is moved out. -/
def Empty (c : Outline) (x k : Nat) : Prop :=
  c.fillFrom x ≠ 0 ∧
    (¬ c.In (c.fullFrom x) (c.fullTo x) k ∨ c.Listed (c.moveFrom x) (c.moveTo x) k)

/-- Location `k` is one where holder `x` is live, or after which it may start to be. -/
def Passes (c : Outline) (x k : Nat) : Prop :=
  c.In (c.liveFrom x) (c.liveTo x) k ∨ c.Listed (c.defFrom x) (c.defTo x) k ∨ Empty c x k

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

/-- The loops get what the outline says about holder `x`. -/
structure Given (c : Outline) (x : Nat) (h : Life) : Prop where
  lv : h.lv.toNat = c.liveFrom x
  le : h.le.toNat = c.liveTo x
  dv : h.dv.toNat = c.defFrom x
  de : h.de.toNat = c.defTo x
  some : h.some = true → c.fillFrom x ≠ 0
  fu : h.fu.toNat = c.fullFrom x
  fe : h.fe.toNat = c.fullTo x
  mv : h.mv.toNat = c.moveFrom x
  me : h.me.toNat = c.moveTo x
  order : h.some = true → inOrder c.bytes (tables c.bytes).tI h.fu h.fe 0 = true

section
variable {x : Nat} {l : Life} (hb : c.bytes.usize.toNat = c.bytes.size) (g : Given c x l)
include hb g

/-- Where `has` does not find a value there is none. -/
theorem not_full {k : UInt64}
    (h : (l.some && !has c.bytes (tables c.bytes).tI k l.fu l.fe) = true) :
    c.fillFrom x ≠ 0 ∧ ¬ c.In (c.fullFrom x) (c.fullTo x) k.toNat := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have := not_in_of_has hb (small_of_word g.fe) (g.order h.1) h.2
  rw [g.fu, g.fe] at this
  exact ⟨g.some h.1, this⟩

theorem starts_sound {k : UInt64} (h : starts c.bytes (tables c.bytes) l k = true) :
    c.Listed (c.defFrom x) (c.defTo x) k.toNat ∨ Empty c x k.toNat := by
  rw [starts, Bool.or_eq_true, Bool.and_or_distrib_left, Bool.or_eq_true] at h
  rcases h with h | h | h
  · have := listed_sound hb (small_of_word g.de) h
    rw [g.dv, g.de] at this; exact .inl this
  · have := not_full hb g h
    exact .inr ⟨this.1, .inl this.2⟩
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have := listed_sound hb (small_of_word g.me) h2
    rw [g.mv, g.me] at this; exact .inr ⟨g.some h1, .inr this⟩

theorem predsOk_enters {j : UInt64} (sj : Small j)
    (h : predsOk c.bytes (tables c.bytes) l
      (rd c.bytes ((tables c.bytes).tB + 3 * j + 1))
      (rd c.bytes ((tables c.bytes).tB + 3 * j + 4)) = true) : Enters c x j.toNat := by
  obtain ⟨ei, ee⟩ := rd_preds hb sj
  generalize rd c.bytes ((tables c.bytes).tB + 3 * j + 1) = i at *
  generalize rd c.bytes ((tables c.bytes).tB + 3 * j + 4) = e at *
  intro n k h₁ h₂
  revert k
  refine loop (P := fun n => ∀ k, c.blockStart (c.pred n + 1) = k + 1 → Passes c x k)
    (F := fun i => predsOk _ _ _ i _ = true) (fun i hn h => ?_) h (by rw [ei]; exact h₁)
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
  · exact .inr (ek ▸ starts_sound hb g h0)

theorem startsOk_enters (hB0 : c.rows 7 ≠ 0) (hB : Ordered c) {z k : UInt64}
    (h : startsOk c.bytes (tables c.bytes) l z k = true) {j : Nat}
    (h₁ : k.toNat ≤ j) (h₂ : j < c.blocks) (hz : c.blockStart j ≤ z.toNat) : Enters c x j := by
  revert hz
  refine loop (P := fun j => c.blockStart j ≤ z.toNat → Enters c x j) (n := (tables c.bytes).nB)
    (F := fun k => startsOk _ _ _ _ k = true ∨ z.toNat < c.blockStart k.toNat)
    (fun k hn h => ?_) (.inl h) h₁ (by rw [toNat_nB hb hB0]; exact h₂)
  have sk := small_of_lt hn (small_nB hb hB0)
  have hs := hB k.toNat (by rw [← toNat_nB hb hB0]; exact UInt64.lt_iff_toNat_lt.1 hn)
  -- once a block starts after `z`, all the others do
  have past : z.toNat < c.blockStart k.toNat →
      (c.blockStart k.toNat ≤ z.toNat → Enters c x k.toNat) ∧
        (startsOk c.bytes (tables c.bytes) l z (k + 1) = true ∨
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
    (h : liveOk c.bytes (tables c.bytes) l l.lv = true) {i : Nat}
    (h₁ : c.liveFrom x ≤ i) (h₂ : i < c.liveTo x) : IntervalOk c x i := by
  refine loop (P := IntervalOk c x) (F := fun i => liveOk _ _ _ i = true)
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
    exact .inr (em ▸ starts_sound hb g h2)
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

/-- What `fullOk` finds out about holder `x`: it gets a value only where it may hold one, and after that it
holds one until it is moved out. -/
structure FullOk (c : Outline) (x : Nat) : Prop where
  fills : ∀ k, c.Listed (c.fillFrom x) (c.fillTo x) k → c.In (c.fullFrom x) (c.fullTo x) k
  closed : ∀ k k', c.In (c.fullFrom x) (c.fullTo x) k → Next c k k' →
    ¬ c.Listed (c.moveFrom x) (c.moveTo x) k → c.In (c.fullFrom x) (c.fullTo x) k'

/-- What `holdersOk` finds out about holder `x` if its region `r` is limited. -/
structure HolderOk (c : Outline) (x r : Nat) : Prop where
  spans : ∀ k, c.In (c.liveFrom x) (c.liveTo x) k → c.In (c.spanFrom r) (c.spanTo r) k
  used : c.useFrom x ≠ 0
  uses : ∀ k, c.Listed (c.useFrom x) (c.useTo x) k → c.In (c.liveFrom x) (c.liveTo x) k ∨
    (c.fillFrom x ≠ 0 ∧ ¬ c.In (c.fullFrom x) (c.fullTo x) k)
  live : ∀ i, c.liveFrom x ≤ i → i < c.liveTo x → IntervalOk c x i
  full : c.fillFrom x ≠ 0 → FullOk c x

section
variable (hb : c.bytes.usize.toNat = c.bytes.size)
include hb

theorem allIn_sound {lv le i e : UInt64} (sl : Small le) (se : Small e)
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

theorem usesOk_sound {x : Nat} {l : Life} (g : Given c x l) {i e : UInt64} (se : Small e)
    (h : usesOk c.bytes (tables c.bytes) l i e = true) {k : Nat} :
    c.Listed i.toNat e.toNat k → c.In (c.liveFrom x) (c.liveTo x) k ∨
      (c.fillFrom x ≠ 0 ∧ ¬ c.In (c.fullFrom x) (c.fullTo x) k) := by
  rintro ⟨n, h₁, h₂, rfl⟩
  refine loop (P := fun n => c.In (c.liveFrom x) (c.liveTo x) (c.location n) ∨
      (c.fillFrom x ≠ 0 ∧ ¬ c.In (c.fullFrom x) (c.fullTo x) (c.location n)))
    (F := fun i => usesOk _ _ _ i _ = true) (fun i hn h => ?_) h h₁ h₂
  unfold usesOk at h
  simp only [hn, dif_pos] at h
  split at h
  case isFalse => cases h
  rename_i h0
  have := (Bool.or_eq_true_iff.1 h0).imp (has_sound hb (small_of_word g.le)) (not_full hb g)
  rw [g.lv, g.le, rd_location hb (small_of_lt hn se)] at this
  exact ⟨this, h⟩

theorem fullOk_sound (hB0 : c.rows 7 ≠ 0) (hB : Ordered c) {x : Nat} {l : Life} (g : Given c x l)
    {i e : UInt64} (hi : i.toNat = c.fillFrom x) (he : e.toNat = c.fillTo x)
    (h : fullOk c.bytes (tables c.bytes) l i e = true) : FullOk c x := by
  simp only [fullOk, Bool.and_eq_true] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  have se := small_of_word g.fe
  refine ⟨fun k hk => ?_, fun k k' hk hn hm => ?_⟩
  · rw [← hi, ← he] at hk
    rw [← g.fu, ← g.fe]; exact allIn_sound hb se (small_of_word he) h1 hk
  · rw [← g.fu, ← g.fe] at hk ⊢
    rw [← g.mv, ← g.me] at hm
    refine (closed_of_scopeOk hb hB0 hB se (small_of_word g.me) h2 hk hn hm).elim id ?_
    rintro ⟨x, rfl, hx⟩
    rw [Bool.not_true, Bool.false_and, Bool.false_or] at hx
    exact has_sound hb se hx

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
  obtain ⟨sl', sh'⟩ := rd2_full hb sx
  obtain ⟨fl, fh⟩ := rd2_fills hb sx
  obtain ⟨ml, mh⟩ := rd2_moves hb sx
  generalize rd2 c.bytes ((tables c.bytes).tX + 14 * x) = r at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 14 * x + 2) = l at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 14 * x + 4) = u at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 14 * x + 6) = d at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 14 * x + 8) = s at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 14 * x + 10) = i at *
  generalize rd2 c.bytes ((tables c.bytes).tX + 14 * x + 12) = m at *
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
  simp only [Bool.and_eq_true] at h3
  obtain ⟨⟨⟨hu, hf⟩, ha⟩, hv⟩ := h3
  have hn : (lo i != 0) = true ↔ c.fillFrom x.toNat ≠ 0 := by
    rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, fl]; rfl
  have g : Given c x.toNat
      { lv := lo l, le := Quick.hi l, dv := lo d, de := Quick.hi d
        some := lo i != 0, fu := lo s, fe := Quick.hi s, mv := lo m, me := Quick.hi m } :=
    { lv := ll, le := lh, dv := dl, de := dh, some := hn.1, fu := sl', fe := sh', mv := ml, me := mh
      order := fun h => by
        have h : (lo i != 0) = true := h
        simp only [h, Bool.not_true, Bool.false_or, fullOk, Bool.and_eq_true] at hf; exact hf.1.1 }
  refine ⟨fun {i} h₁ h₂ hi => ⟨fun k hk => ?_, ?_, fun k hk => ?_, fun i => ?_, fun h => ?_⟩, h⟩
  · rw [← ll, ← lh] at hk
    exact regionsOk_two hb sl sr (fun e => h2 (beq_iff_eq.2 e)) (by rw [rl]; exact h₁)
      (by rw [rh]; exact h₂) hi hk
  · rw [← ul]; exact fun e => bne_iff_ne.1 hu (UInt64.toNat_inj.1 e)
  · rw [← ul, ← uh] at hk
    exact usesOk_sound hb g (small_of_word uh) ha hk
  · exact intervalOk hb g hB0 hB hv
  · rw [hn.2 h, Bool.not_true, Bool.false_or] at hf
    exact fullOk_sound hb hB0 hB g fl fh hf

end

/-! ## The rules -/

/-- Holder `x` may hold a value after point `p`, if the outline says anything about that. -/
def MayHold (c : Outline) (x p : Nat) : Prop := c.fillFrom x ≠ 0 →
  c.In (c.fullFrom x) (c.fullTo x) (p / 2) ∧
    ∀ k, p = 2 * k + 1 → ¬ c.Listed (c.moveFrom x) (c.moveTo x) k

/-- Then it may hold one at the next point. -/
theorem MayHold.next (d : c.Describes f) (h0 : 0 < c.loans) {x p q : Nat}
    (ok : c.fillFrom x ≠ 0 → FullOk c x) (h : MayHold c x p) (he : f.cfg_edge.Has p q)
    (hf : c.fillFrom x ≠ 0) : c.In (c.fullFrom x) (c.fullTo x) (q / 2) := by
  obtain ⟨h1, h2⟩ := h hf
  obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, -⟩⟩ := d.flow h0 p q he
  · rwa [show (2 * k + 1) / 2 = 2 * k / 2 by omega]
  · obtain ⟨j, rfl, hn⟩ := next_of_edge d h0 he
    rw [show (2 * k + 1) / 2 = k by omega] at h1
    rw [Nat.mul_div_cancel_left _ (by decide)]
    exact (ok hf).closed k j h1 hn (h2 k rfl)

/-- What the rules say about the parts of a variable, the outline says about its holder. -/
theorem mayHold_of_init (d : c.Describes f) (h0 : 0 < c.loans) {x v m p : Nat}
    (ok : c.fillFrom x ≠ 0 → FullOk c x) (hx : c.Fills f x v) (hm : Spec.PathBeginsWithVar f m v)
    (h : Spec.PathMaybeInitializedOnExit f m p) : MayHold c x p := by
  induction h with
  | base h =>
    exact fun hf => ⟨(ok hf).fills _ (hx.fills hf _ _ hm h),
      fun k hk hl => (hx.moves k hl _ hm).2 (hk ▸ h)⟩
  | step _ he hn ih =>
    exact fun hf => ⟨ih.next d h0 ok he hf, fun k hk hl => hn (hk ▸ (hx.moves k hl _ hm).1)⟩

/-- Backwards along the control flow, a holder stays live up to its definitions, or to where it holds
nothing. -/
theorem live_step (d : c.Describes f) (h0 : 0 < c.loans) {x : Nat}
    (hx : ∀ i, c.liveFrom x ≤ i → i < c.liveTo x → IntervalOk c x i) {p q : Nat}
    (he : f.cfg_edge.Has p q) (hd : ∀ k, p = 2 * k + 1 → ¬ c.Listed (c.defFrom x) (c.defTo x) k)
    (hf : MayHold c x p) (hq : c.In (c.liveFrom x) (c.liveTo x) (q / 2)) :
    c.In (c.liveFrom x) (c.liveTo x) (p / 2) := by
  obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, h⟩⟩ := d.flow h0 p q he
  · rwa [show (2 * k + 1) / 2 = 2 * k / 2 by omega] at hq
  rw [show (2 * k + 1) / 2 = k by omega]
  suffices h : Passes c x k by
    refine h.resolve_right fun h => h.elim (hd k rfl) fun ⟨h1, h2⟩ => ?_
    have hf := hf h1
    rw [show (2 * k + 1) / 2 = k by omega] at hf
    exact h2.elim (fun h => h hf.1) (hf.2 k rfl)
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
as a search: backwards from the uses where it may hold something, without entering a definition or a point
after which it holds nothing. -/
theorem matters_of_live (d : c.Describes f) (h0 : 0 < c.loans) {x r : Nat}
    {uses defines : Nat → Prop} (hx : c.Holds x r uses defines)
    (ok : Limited c r → HolderOk c x r) (hr : (c.flags r).testBit 0 = true) {p : Nat}
    (h : Limited c r → Reach
      (fun p => uses p ∧ (c.fillFrom x ≠ 0 → c.In (c.fullFrom x) (c.fullTo x) (p / 2)))
      (fun q p => f.cfg_edge.Has p q) (fun _ => True) (fun p => ¬ defines p ∧ MayHold c x p) p) :
    c.Matters r (p / 2) := by
  cases ha : (c.flags r).testBit 1 with
  | true => exact .inl ha
  | false =>
    have ok := ok ⟨hr, ha⟩
    refine .inr (ok.spans _ ?_)
    replace h := h ⟨hr, ha⟩
    induction h with
    | seed h => exact (ok.uses _ (hx.uses ok.used _ h.1)).resolve_right fun h' => h'.2 (h.2 h'.1)
    | step _ _ he hd ih =>
      exact live_step d h0 ok.live he (fun k hk hl => hd.1 (hk ▸ hx.defines k hl)) hd.2 ih

end Lives
open Regions Flow Lives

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
  · obtain ⟨x, hx, hm⟩ := d.drop h0 v o ho
    refine matters_of_live d h0 hx (ok hx) (e.flag hl) fun hr => ?_
    have full := (ok hx hr).full
    refine Theory.reach_mono (fun p h => ⟨h.1, ?_⟩) (fun p q h₁ h₂ h₃ => ⟨h₁, h₂, h₃.1, ?_⟩)
      ((Theory.varDropLive_iff_reach f).1 hv)
    · obtain ⟨q, ⟨m, hi, hv⟩, he⟩ := h.2
      exact (mayHold_of_init d h0 full hm hv hi).next d h0 full he
    · obtain ⟨m, hi, hv⟩ := h₃.2
      exact mayHold_of_init d h0 full hm hv hi
  · obtain ⟨x, hx, hm⟩ := d.use h0 v o ho
    exact matters_of_live d h0 hx (ok hx) (e.flag hl) fun _ => Theory.reach_mono
      (fun _ h => ⟨h, fun h => absurd hm h⟩) (fun _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃, fun h => absurd hm h⟩)
      ((Theory.varLive_iff_reach f).1 hv)
  · obtain ⟨j, hj, rfl⟩ := d.universal o ho
    exact .inl ((universalOk hb hU hj).everywhere (e.flag hl))

end VP.Quick
