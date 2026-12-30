/-
# Words of 63 bits

Sets of up to 63 items are kept in one `Nat` below `2 ^ 63`, which Lean stores unboxed.
Everything here is also correct for larger numbers, only slower.
-/
import VP.Prim

namespace VP

/-! ## Code -/

/-- Items per word. -/
abbrev W : Nat := 63

/-- `pow2[j] = 2 ^ j` for `j < 63`. -/
def pow2 : Array Nat := Array.ofFn (n := 63) fun i => 2 ^ i.val

/-- The bits of `v` that are not in `m`. -/
@[inline] def andNot (v m : Nat) : Nat := v ^^^ (v &&& m)

/-- `a[i] |= v` -/
@[inline] def orAt (a : Array Nat) (i v : Nat) : Array Nat :=
  if h : i < a.size then a.set i (a[i] ||| v) else a

/-- Is bit `j` of `w` set? `Nat.testBit`, compiled inline. -/
@[inline] def bitAt (w j : Nat) : Bool := 1 &&& (w >>> j) != 0

theorem shift_lt {w : Nat} (h : w ≠ 0) : w >>> 1 < w := by
  rw [Nat.shiftRight_eq_div_pow]; omega

/-- `step` once for every `i + j` with bit `j` of `w` set, in increasing order. -/
@[specialize] def foldBits {σ : Type} (step : σ → Nat → σ) (i w : Nat) (s : σ) : σ :=
  if _h : w = 0 then s
  else foldBits step (i + 1) (w >>> 1) (if w &&& 1 = 1 then step s i else s)
termination_by w
decreasing_by exact shift_lt ‹_›

/-- The union of `t[j]` over the bits `j` of `w`. -/
def remap (t : Array Nat) (w : Nat) : Nat := foldBits (fun acc j => acc ||| rd t j) 0 w 0

/-- `a[q] |= remap t x[q]` for `q ≥ p`; `last`, `acc` cache the previous word and its image. -/
def orImage (t x : Array Nat) (p last acc : Nat) (a : Array Nat) : Array Nat :=
  if h : p < x.size then
    let w := x[p]
    if w = last then
      if acc = 0 then orImage t x (p + 1) last acc a
      else orImage t x (p + 1) last acc (orAt a p acc)
    else
      let acc := remap t w
      orImage t x (p + 1) w acc (orAt a p acc)
  else a
termination_by x.size - p

/-- Indices of the nonzero entries of `a`, from `i` on. -/
def support (a : Array Nat) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < a.size then
    if a[i] = 0 then support a (i + 1) out else support a (i + 1) (out.push i)
  else out
termination_by a.size - i

/-- `a[items[lo + j]] |= 2 ^ j` for `lo + j < hi`. -/
def unitBits (items : Array Nat) (lo hi j : Nat) (a : Array Nat) : Array Nat :=
  if lo + j < hi then unitBits items lo hi (j + 1) (orAt a (rd items (lo + j)) (rd pow2 j)) else a
termination_by hi - (lo + j)

/-- `t[items[lo]], t[items[lo + 1]], ..` up to `hi`. -/
def pick (t items : Array Nat) (i hi : Nat) (out : Array Nat) : Array Nat :=
  if i < hi then pick t items (i + 1) hi (out.push (rd t (rd items i))) else out
termination_by hi - i

/-- `ix[items[i]] = i + 1` -/
def number (items : Array Nat) (i : Nat) (ix : Array Nat) : Array Nat :=
  if h : i < items.size then number items (i + 1) (wr ix items[i] (i + 1)) else ix
termination_by items.size - i

/-! ## Contracts -/

/-- Entry `j` of `pow2` is the word whose only bit is `j`. -/
theorem testBit_pow2 (j b : Nat) : (rd pow2 j).testBit b = true ↔ j < W ∧ b = j := by
  by_cases h : j < W
  · rw [rd_eq_getElem (by simpa [pow2] using h)]
    simp [pow2, Nat.testBit_two_pow, h, eq_comm]
  · rw [rd_of_ge (by simpa [pow2] using h)]; simp [h]

/-- `andNot v m` has the bits of `v` that `m` has not. -/
theorem testBit_andNot (v m b : Nat) :
    (andNot v m).testBit b = (v.testBit b && !m.testBit b) := by
  simp only [andNot, Nat.testBit_xor, Nat.testBit_and]
  cases v.testBit b <;> cases m.testBit b <;> rfl

/-- `bitAt` is `Nat.testBit`. -/
theorem bitAt_eq (w j : Nat) : bitAt w j = w.testBit j := rfl

/-- `orAt` is a read followed by a write. -/
theorem orAt_eq_wr (a : Array Nat) (i v : Nat) : orAt a i v = wr a i (rd a i ||| v) := by
  unfold orAt; split
  · next h => rw [rd_eq_getElem h, wr_eq_set h]
  · next h => rw [wr_of_ge (Nat.not_lt.1 h)]

/-- `orAt` keeps the size. -/
theorem size_orAt (a : Array Nat) (i v : Nat) : (orAt a i v).size = a.size := by
  rw [orAt_eq_wr, size_wr]

/-- What `orAt` leaves at every index. -/
theorem rd_orAt (a : Array Nat) (i v j : Nat) :
    rd (orAt a i v) j = if i = j ∧ i < a.size then rd a j ||| v else rd a j := by
  rw [orAt_eq_wr, rd_wr]; grind

/-- Rows are laid out without overlap. -/
theorem row_inj {r p a p' a' : Nat} (ha : a < r) (ha' : a' < r) :
    p * r + a = p' * r + a' ↔ p = p' ∧ a = a' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  have e : a = a' := by rw [← Nat.mul_add_mod_of_lt ha, h, Nat.mul_add_mod_of_lt ha']
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt ha) (by omega), e⟩

theorem row_lt {n r p a : Nat} (hp : p < n) (ha : a < r) : p * r + a < n * r := by
  have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hp)
  grind

/-! ### Folds over the rows of a relation -/

/-- A fold that skips the rows with `no c` is a fold over the other rows. -/
theorem foldl_skip {α σ : Type} (l : List α) (no : α → Prop) [DecidablePred no]
    (step : σ → α → σ) (s : σ) :
    l.foldl (fun s c => if no c then s else step s c) s =
      (l.filter fun c => ¬ no c).foldl step s := by
  rw [List.foldl_filter]; congr; funext s c; by_cases h : no c <;> simp [h]

/-- A fold keeps the size of an array if every step does. -/
theorem size_foldl {α : Type} (l : List α) {step : Array Nat → α → Array Nat}
    (h : ∀ a c, (step a c).size = a.size) (a : Array Nat) : (l.foldl step a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, ih, h]

/-- The fold of `testBit_foldl_orAt` keeps the size. -/
theorem size_foldl_orAt {α : Type} (l : List α) (ix val : α → Nat) (a : Array Nat) :
    (l.foldl (fun a c => orAt a (ix c) (val c)) a).size = a.size :=
  size_foldl l (fun a c => size_orAt a (ix c) (val c)) a

/-- Or-ing something into a table for every row of a relation. -/
theorem testBit_foldl_orAt {α : Type} (l : List α) (ix val : α → Nat) (a : Array Nat) (i b : Nat) :
    (rd (l.foldl (fun a c => orAt a (ix c) (val c)) a) i).testBit b = true ↔
      (rd a i).testBit b = true ∨
        i < a.size ∧ ∃ c, c ∈ l ∧ ix c = i ∧ (val c).testBit b = true := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => rw [List.foldl_cons, ih, rd_orAt, size_orAt]; grind

/-- The same with a test: rows with `no c` are skipped. -/
theorem testBit_foldl_orAt_if {α : Type} (l : List α) (no : α → Prop) [DecidablePred no]
    (ix val : α → Nat) (a : Array Nat) (i b : Nat) :
    (rd (l.foldl (fun a c => if no c then a else orAt a (ix c) (val c)) a) i).testBit b = true ↔
      (rd a i).testBit b = true ∨
        i < a.size ∧ ∃ c, c ∈ l ∧ ¬ no c ∧ ix c = i ∧ (val c).testBit b = true := by
  simp [foldl_skip, testBit_foldl_orAt, and_assoc]

/-- The union of something over all rows of a relation. -/
theorem testBit_foldl_or {α : Type} (l : List α) (val : α → Nat) (acc b : Nat) :
    (l.foldl (fun acc c => acc ||| val c) acc).testBit b = true ↔
      acc.testBit b = true ∨ ∃ c, c ∈ l ∧ (val c).testBit b = true := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp [ih, or_assoc]

/-- The fold of `rd_foldl_mark` keeps the size. -/
theorem size_foldl_mark {α : Type} (l : List α) (no : α → Prop) [DecidablePred no] (ix : α → Nat)
    (a : Array Nat) : (l.foldl (fun a c => if no c then a else wr a (ix c) 1) a).size = a.size :=
  size_foldl l (fun a c => by split <;> simp [size_wr]) a

/-- Marking an entry for every row that does not satisfy `no`. -/
theorem rd_foldl_mark {α : Type} (l : List α) (no : α → Prop) [DecidablePred no] (ix : α → Nat)
    (a : Array Nat) (i : Nat) :
    rd (l.foldl (fun a c => if no c then a else wr a (ix c) 1) a) i ≠ 0 ↔
      rd a i ≠ 0 ∨ i < a.size ∧ ∃ c, c ∈ l ∧ ¬ no c ∧ ix c = i := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => rw [List.foldl_cons, ih]; grind [rd_wr, size_wr]

/-- Collecting something for every row that does not satisfy `no`. -/
theorem mem_foldl_push {α β : Type} (l : List α) (no : α → Prop) [DecidablePred no] (g : α → β)
    (out : Array β) (x : β) :
    x ∈ l.foldl (fun out c => if no c then out else out.push (g c)) out ↔
      x ∈ out ∨ ∃ c, c ∈ l ∧ ¬ no c ∧ g c = x := by
  simp [foldl_skip, List.foldl_push_eq_append, and_assoc]

/-! ### Loops over the bits of a word -/

/-- A word is zero iff it has no bits. -/
theorem eq_zero_iff_bits {w : Nat} : w = 0 ↔ ∀ b, w.testBit b = false :=
  ⟨fun h b => by simp [h], fun h => Nat.eq_of_testBit_eq (by simpa using h)⟩

/-- A word is not zero iff it has a bit. -/
theorem ne_zero_iff_bit {w : Nat} : w ≠ 0 ↔ ∃ b, w.testBit b = true := by
  simp [eq_zero_iff_bits]

/-- The numbers `foldBits` visits. Specification only. -/
def bitsFrom (i w : Nat) : List Nat := foldBits (fun l x => l ++ [x]) i w []

/-- `foldBits` is a fold over the list `bitsFrom`. -/
theorem foldBits_eq {σ : Type} (step : σ → Nat → σ) (i w : Nat) (s : σ) :
    foldBits step i w s = (bitsFrom i w).foldl step s := by
  suffices h : ∀ l, foldBits step i w (l.foldl step s) =
      (foldBits (fun l x => l ++ [x]) i w l).foldl step s from h []
  intro l
  fun_induction foldBits (fun l x => l ++ [x]) i w l with
  | case1 => simp [foldBits]
  | case2 i w l h ih =>
    simp only [dite_eq_ite] at ih
    rw [foldBits, dif_neg h, ← ih]; split <;> simp

theorem bitsFrom_zero (i : Nat) : bitsFrom i 0 = [] := by simp [bitsFrom, foldBits]

/-- `bitsFrom` one bit at a time, the lowest first. -/
theorem bitsFrom_of_ne {w : Nat} (h : w ≠ 0) (i : Nat) :
    bitsFrom i w = (if w &&& 1 = 1 then [i] else []) ++ bitsFrom (i + 1) (w >>> 1) := by
  rw [bitsFrom, foldBits, dif_neg h, foldBits_eq]; split <;> simp [← List.flatMap_def]

/-- `foldBits` visits `i + j` for every bit `j`. -/
theorem mem_bitsFrom {i w x : Nat} : x ∈ bitsFrom i w ↔ ∃ j, x = i + j ∧ w.testBit j = true := by
  induction w using Nat.strongRecOn generalizing i with
  | ind w ih =>
    by_cases h : w = 0
    · simp [h, bitsFrom_zero]
    · rw [← Nat.or_exists_add_one, bitsFrom_of_ne h, List.mem_append, ih _ (shift_lt h)]
      simp only [Nat.testBit_shiftRight, Nat.testBit_zero, Nat.and_one_is_mod]
      grind

/-- `remap t w` is the union of `t[j]` over the bits `j` of `w`. -/
theorem testBit_remap (t : Array Nat) (w b : Nat) :
    (remap t w).testBit b = true ↔ ∃ j, w.testBit j = true ∧ (rd t j).testBit b = true := by
  simp [remap, foldBits_eq, testBit_foldl_or, mem_bitsFrom]

theorem remap_zero (t : Array Nat) : remap t 0 = 0 := by simp [remap, foldBits]

/-! ### Loops over arrays -/

/-- `orImage` keeps the size. -/
theorem size_orImage (t x a : Array Nat) : (orImage t x 0 0 0 a).size = a.size := by
  suffices h : ∀ p last acc, (orImage t x p last acc a).size = a.size from h 0 0 0
  intro p last acc
  fun_induction orImage t x p last acc a <;> simp_all [size_orAt]

/-- `orImage` adds to `a[p]` the image of `x[p]` under `t`. -/
theorem testBit_orImage (t x a : Array Nat) (p b : Nat) :
    (rd (orImage t x 0 0 0 a) p).testBit b = true ↔ (rd a p).testBit b = true ∨
      p < a.size ∧ ∃ j, (rd x p).testBit j = true ∧ (rd t j).testBit b = true := by
  have key : ∀ p0 last acc, acc = remap t last → rd (orImage t x p0 last acc a) p =
      if p0 ≤ p ∧ p < a.size then rd a p ||| remap t (rd x p) else rd a p := by
    intro p0 last acc h
    fun_induction orImage t x p0 last acc a <;>
      grind [rd_orAt, size_orAt, rd_eq_getElem, rd_of_ge, remap_zero]
  rw [key 0 0 0 (remap_zero t).symm, ← testBit_remap]
  grind

/-- `support` appends the indices of the nonzero entries from `i` on, in increasing order. -/
theorem toList_support (a : Array Nat) (i : Nat) (out : Array Nat) : (support a i out).toList =
    out.toList ++ (List.range' i (a.size - i)).filter (rd a · ≠ 0) := by
  fun_induction support a i out with
  | case1 i out h h0 ih | case2 i out h h0 ih =>
    rw [ih, show a.size - i = a.size - (i + 1) + 1 by omega, List.range'_succ]
    simp [rd_eq_getElem h, h0]
  | case3 i out h => simp [show a.size - i = 0 by omega]

/-- `support` lists the indices of the nonzero entries. -/
theorem mem_support {a : Array Nat} {i : Nat} : i ∈ support a 0 #[] ↔ rd a i ≠ 0 := by
  have h : rd a i ≠ 0 → i < a.size := fun h => Nat.not_le.1 fun hi => h (rd_of_ge hi)
  simpa [← Array.mem_toList_iff, toList_support] using h

/-- `support` lists every index once. -/
theorem nodup_support (a : Array Nat) : (support a 0 #[]).toList.Nodup := by
  rw [toList_support]
  exact List.Pairwise.filter _ List.nodup_range'

/-- `unitBits` keeps the size. -/
theorem size_unitBits (items : Array Nat) (lo hi : Nat) (a : Array Nat) :
    (unitBits items lo hi 0 a).size = a.size := by
  suffices h : ∀ j, (unitBits items lo hi j a).size = a.size from h 0
  intro j
  fun_induction unitBits items lo hi j a <;> simp_all [size_orAt]

/-- Bit `j` marks the item `items[lo + j]`. -/
theorem testBit_unitBits (items : Array Nat) (lo hi : Nat) (a : Array Nat) (o j : Nat) :
    (rd (unitBits items lo hi 0 a) o).testBit j = true ↔ (rd a o).testBit j = true ∨
      (j < W ∧ lo + j < hi ∧ rd items (lo + j) = o ∧ o < a.size) := by
  suffices h : ∀ j0, (rd (unitBits items lo hi j0 a) o).testBit j = true ↔
      (rd a o).testBit j = true ∨
        (j0 ≤ j ∧ j < W ∧ lo + j < hi ∧ rd items (lo + j) = o ∧ o < a.size) by simp [h]
  intro j0
  fun_induction unitBits items lo hi j0 a with
  | case1 j0 a h ih => rw [ih, rd_orAt, size_orAt]; grind [testBit_pow2]
  | case2 => grind

/-- Entry `j` of `pick` is the value of the item `items[lo + j]`. -/
theorem rd_pick (t items : Array Nat) (lo hi j : Nat) :
    rd (pick t items lo hi #[]) j = if lo + j < hi then rd t (rd items (lo + j)) else 0 := by
  suffices h : ∀ out, rd (pick t items lo hi out) j = if j < out.size then rd out j else
      if lo + (j - out.size) < hi then rd t (rd items (lo + (j - out.size))) else 0 by simp [h]
  intro out
  fun_induction pick t items lo hi out <;> grind [rd_push, rd_of_ge]

/-- In a list without repetitions an entry has one position only. -/
theorem rd_inj {a : Array Nat} (hd : a.toList.Nodup) {i j : Nat} (hi : i < a.size)
    (hj : j < a.size) (h : rd a i = rd a j) : i = j := by
  have key := List.pairwise_iff_getElem.1 hd
  rw [rd_eq_getElem hi, rd_eq_getElem hj] at h
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hi hj hij)
  · exact hij
  · exact absurd h.symm (key j i hj hi hij)

/-- `number` inverts a list without repetitions: entry `o` is one more than the position of `o`,
or 0 if `o` is not listed. -/
theorem rd_number {items : Array Nat} {n : Nat} (hd : items.toList.Nodup)
    (hn : ∀ o, o ∈ items → o < n) (o i : Nat) :
    rd (number items 0 (Array.replicate n 0)) o = i + 1 ↔ i < items.size ∧ rd items i = o := by
  -- from position `k` on, an item listed there wins over the old entry
  suffices h : ∀ k ix, (∀ o, o ∈ items → o < ix.size) → (rd (number items k ix) o = i + 1 ↔
      k ≤ i ∧ i < items.size ∧ rd items i = o ∨
        rd ix o = i + 1 ∧ ∀ j, k ≤ j → j < items.size → rd items j ≠ o) by
    rw [h 0 _ (by simpa using hn)]; simp [rd_replicate]
  intro k ix hn
  fun_induction number items k ix with
  | case1 k ix h ih =>
    rw [ih (by simpa [size_wr] using hn)]
    have := @rd_inj _ hd k
    grind [rd_wr, rd_eq_getElem]
  | case2 k ix h => grind

end VP
