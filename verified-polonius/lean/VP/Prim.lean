/-
# Primitives shared by every stage

Total array access, row lists threaded through a relation (`Index`, `Adj`), marking, and the
reachability relation `Reach` in which every fixpoint of the checker is stated.
Executable definitions here are written for speed: tail recursion over flat `Array Nat`,
everything updated in place, no closures at run time (`@[specialize]`), no tuples allocated
inside loops.
-/
import VP.Spec

namespace VP

/-! ## Total array access -/

/-- Read, with 0 outside the array. -/
@[inline] def rd (a : Array Nat) (i : Nat) : Nat := a.getD i 0

/-- In-place write; does nothing outside the array. -/
@[inline] def wr (a : Array Nat) (i v : Nat) : Array Nat := a.setIfInBounds i v

theorem rd_eq_getElem {a : Array Nat} {i : Nat} (h : i < a.size) : rd a i = a[i] := by
  simp [rd, h]

theorem rd_of_ge {a : Array Nat} {i : Nat} (h : a.size ≤ i) : rd a i = 0 := by
  simp [rd, Array.getD, Nat.not_lt.2 h]

theorem wr_eq_set {a : Array Nat} {i : Nat} (h : i < a.size) (v : Nat) : wr a i v = a.set i v := by
  simp [wr, Array.setIfInBounds, h]

theorem wr_of_ge {a : Array Nat} {i : Nat} (h : a.size ≤ i) (v : Nat) : wr a i v = a := by
  simp [wr, Array.setIfInBounds, Nat.not_lt.2 h]

theorem size_wr (a : Array Nat) (i v : Nat) : (wr a i v).size = a.size := by
  simp [wr]

theorem rd_wr (a : Array Nat) (i j v : Nat) :
    rd (wr a i v) j = if i = j ∧ i < a.size then v else rd a j := by
  simp only [rd, wr, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  grind

theorem rd_push (a : Array Nat) (v i : Nat) :
    rd (a.push v) i = if i = a.size then v else rd a i := by
  simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  grind

theorem rd_replicate (n v i : Nat) : rd (Array.replicate n v) i = if i < n then v else 0 := by
  simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  grind

theorem rd_map {a : Array Nat} {i : Nat} (h : i < a.size) (g : Nat → Nat) :
    rd (a.map g) i = g (rd a i) := by
  simp [rd, h]

theorem mem_iff_rd {a : Array Nat} {v : Nat} : v ∈ a ↔ ∃ i, i < a.size ∧ rd a i = v := by
  rw [Array.mem_iff_getElem]
  exact exists_congr fun i =>
    ⟨fun ⟨h, e⟩ => ⟨h, (rd_eq_getElem h).trans e⟩,
      fun ⟨h, e⟩ => ⟨h, (rd_eq_getElem h).symm.trans e⟩⟩

/-- If a chain of readers gives up, the first one does or the rest does. -/
theorem bind_none {α β : Type} {o : Option α} {g : α → Option β} (h : o.bind g = none) :
    o = none ∨ ∃ a, g a = none := by
  cases o with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a, h⟩

/-! ## Row lists

`Index.build n m ks` threads rows `0 .. m-1` of the key column `ks` onto one list per key
`k < n`. `head[k]` is one more than the last row with key `k` (0 = no row) and `next[i]`
is one more than the previous row with the same key as row `i`. -/

structure Index where
  head : Array Nat
  next : Array Nat
deriving Inhabited

def Index.thread (m : Nat) (ks : Array Nat) (i : Nat) (head next : Array Nat) : Index :=
  if _h : i < m then
    let k := rd ks i
    let prev := rd head k
    Index.thread m ks (i + 1) (wr head k (i + 1)) (next.push prev)
  else { head, next }
termination_by m - i

/-- The same loop for sizes that fit a machine word, with `next` allocated in advance. The
two size facts are erased at run time; they replace the bounds checks on `ks` and `next`. -/
def Index.threadFast (m : USize) (ks : Array Nat) (i : USize) (head next : Array Nat)
    (hks : m.toNat ≤ ks.size) (hnx : m.toNat ≤ next.size) : Index :=
  if h : i < m then
    have hi : i.toNat < m.toNat := USize.lt_iff_toNat_lt.1 h
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have := m.toNat_lt_two_pow_numBits
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    let k := ks.uget i (Nat.lt_of_lt_of_le hi hks)
    let i' := i + 1
    if hk : k < head.size then
      let prev := head[k]
      Index.threadFast m ks i' (head.set k i'.toNat)
        (next.uset i prev (Nat.lt_of_lt_of_le hi hnx)) hks (by simpa using hnx)
    else Index.threadFast m ks i' head next hks hnx
  else { head, next }
termination_by m.toNat - i.toNat
decreasing_by all_goals (show m.toNat - (i + 1).toNat < _; omega)

def Index.build (n m : Nat) (ks : Array Nat) : Index :=
  if h : m ≤ ks.size ∧ m ≤ 4294967295 then
    have hm : m.toUSize.toNat = m := USize.toNat_ofNat_of_lt_32 (by omega)
    Index.threadFast m.toUSize ks 0 (Array.replicate n 0) (Array.replicate m 0)
      (by omega) (by rw [Array.size_replicate]; omega)
  else Index.thread m ks 0 (Array.replicate n 0) (Array.emptyWithCapacity m)

/-- Rows on the list starting at cursor `e` (a row number plus one, 0 = end). -/
def Index.rowsFrom (next : Array Nat) (e : Nat) : List Nat :=
  if _h : e = 0 then [] else
    let e' := rd next (e - 1)
    (e - 1) :: (if _h' : e' < e then Index.rowsFrom next e' else [])
termination_by e

/-- The rows with key `k`. Specification only; the code uses `fold`. -/
def Index.rows (g : Index) (k : Nat) : List Nat := Index.rowsFrom g.next (rd g.head k)

@[specialize] def Index.foldFrom {σ : Type} (next : Array Nat) (step : σ → Nat → σ)
    (e : Nat) (s : σ) : σ :=
  if _h : e = 0 then s else
    let i := e - 1
    let e' := rd next i
    let s := step s i
    if _h' : e' < e then Index.foldFrom next step e' s else s
termination_by e

/-- Fold over the rows with key `k`. -/
@[inline] def Index.fold {σ : Type} (g : Index) (k : Nat) (step : σ → Nat → σ) (s : σ) : σ :=
  Index.foldFrom g.next step (rd g.head k) s

/-- An index together with the value column it points into: adjacency lists. -/
structure Adj extends Index where
  val : Array Nat
deriving Inhabited

/-- Adjacency lists of `ks[i] -> vs[i]` for keys below `n`. -/
def Adj.build (n : Nat) (ks vs : Array Nat) : Adj :=
  { Index.build n (min ks.size vs.size) ks with val := vs }

/-- The values stored under key `k`. Specification only. -/
def Adj.list (g : Adj) (k : Nat) : List Nat := (g.toIndex.rows k).map (rd g.val ·)

/-! ### What a builder must establish

`Threaded key n m head next` is the invariant of any loop that threads rows one at a time:
rows `0 .. m-1` are done and row `i` has key `key i`. Start with `Threaded.empty`, add a row
with `push` or `write`, and finish with `rows`, `mem_rows` or `mem_list`. -/

/-- Cursor (row number plus one) of the last row before `m` with key `k`; 0 if there is none. -/
def lastRow (key : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => if key m = k then m + 1 else lastRow key k m

/-- The rows before `m` with key `k`, last one first. -/
def rowsBelow (key : Nat → Nat) (k : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => if key m = k then m :: rowsBelow key k m else rowsBelow key k m

/-- `head` and `next` are correct for rows `0 .. m-1` with keys `key i`, for keys below `n`.
Rows whose key is `n` or more are on no list, and their `next` entry does not matter. -/
structure Threaded (key : Nat → Nat) (n m : Nat) (head next : Array Nat) : Prop where
  size : head.size = n
  head : ∀ k, k < n → rd head k = lastRow key k m
  next : ∀ i, i < m → key i < n → rd next i = lastRow key (key i) i

theorem lastRow_le (key : Nat → Nat) (k m : Nat) : lastRow key k m ≤ m := by
  induction m with
  | zero => simp [lastRow]
  | succ m ih => simp only [lastRow]; split <;> omega

theorem mem_rowsBelow {key : Nat → Nat} {k m i : Nat} :
    i ∈ rowsBelow key k m ↔ i < m ∧ key i = k := by
  induction m with
  | zero => simp [rowsBelow]
  | succ m ih => simp only [rowsBelow]; grind

theorem Threaded.empty (key : Nat → Nat) (n : Nat) (next : Array Nat) :
    Threaded key n 0 (Array.replicate n 0) next where
  size := by simp
  head k _ := by simp [rd_replicate, lastRow]
  next i hi := by omega

/-- Add row `m`, however the previous cursor gets into `next'[m]`. -/
theorem Threaded.step {key : Nat → Nat} {n m : Nat} {head next next' : Array Nat}
    (h : Threaded key n m head next)
    (hm : key m < n → rd next' m = rd head (key m))
    (hlt : ∀ i, i < m → rd next' i = rd next i) :
    Threaded key n (m + 1) (wr head (key m) (m + 1)) next' where
  size := by simp [size_wr, h.size]
  head k hk := by
    simp only [rd_wr, h.size, lastRow]
    by_cases hkm : key m = k <;> simp [hkm, hk, h.head]
  next i hi hk := by
    by_cases him : i = m
    · subst him; rw [hm hk, h.head _ hk]
    · rw [hlt i (by omega), h.next i (by omega) hk]

/-- Add row `m`, growing `next` with `push`. -/
theorem Threaded.push {key : Nat → Nat} {n m : Nat} {head next : Array Nat}
    (h : Threaded key n m head next) (hs : next.size = m) :
    Threaded key n (m + 1) (wr head (key m) (m + 1)) (next.push (rd head (key m))) :=
  h.step (fun _ => by simp [rd_push, hs]) fun i hi => by simp [rd_push, hs]; omega

/-- Add row `m`, writing into a `next` array allocated in advance. -/
theorem Threaded.write {key : Nat → Nat} {n m : Nat} {head next : Array Nat}
    (h : Threaded key n m head next) (hs : m < next.size) :
    Threaded key n (m + 1) (wr head (key m) (m + 1)) (wr next m (rd head (key m))) :=
  h.step (fun _ => by simp [rd_wr, hs]) fun i hi => by simp [rd_wr]; omega

theorem Index.rowsFrom_zero (next : Array Nat) : Index.rowsFrom next 0 = [] := by
  rw [Index.rowsFrom]; simp

theorem Index.rowsFrom_of_pos (next : Array Nat) {e : Nat} (h : e ≠ 0) :
    Index.rowsFrom next e =
      (e - 1) :: (if rd next (e - 1) < e then Index.rowsFrom next (rd next (e - 1)) else []) := by
  rw [Index.rowsFrom]; simp [h]

theorem Threaded.rowsFrom {key : Nat → Nat} {n m : Nat} {head next : Array Nat}
    (h : Threaded key n m head next) {k : Nat} (hk : k < n) :
    ∀ j, j ≤ m → Index.rowsFrom next (lastRow key k j) = rowsBelow key k j := by
  intro j
  induction j with
  | zero => intro _; simp [lastRow, rowsBelow, Index.rowsFrom_zero]
  | succ j ih =>
    intro hj
    simp only [lastRow, rowsBelow]
    split
    · next hkj =>
      have hn : rd next j = lastRow key k j := by rw [h.next j (by omega) (by omega), hkj]
      have := lastRow_le key k j
      rw [Index.rowsFrom_of_pos _ (by omega)]
      simp only [Nat.add_sub_cancel, hn, ih (by omega)]
      rw [if_pos (by omega)]
    · exact ih (by omega)

/-- **What a threaded index lists**: under `k < n` the rows with key `k`, last one first. -/
theorem Threaded.rows {key : Nat → Nat} {n m : Nat} {g : Index}
    (h : Threaded key n m g.head g.next) (k : Nat) :
    g.rows k = if k < n then rowsBelow key k m else [] := by
  unfold Index.rows
  split
  · next hk => rw [h.head k hk, h.rowsFrom hk m (Nat.le_refl m)]
  · next hk => rw [rd_of_ge (by rw [h.size]; omega), Index.rowsFrom_zero]

theorem Threaded.mem_rows {key : Nat → Nat} {n m : Nat} {g : Index}
    (h : Threaded key n m g.head g.next) {k i : Nat} :
    i ∈ g.rows k ↔ k < n ∧ i < m ∧ key i = k := by
  rw [h.rows]; split <;> simp [mem_rowsBelow, *]

theorem Adj.mem_list {g : Adj} {k v : Nat} :
    v ∈ g.list k ↔ ∃ i, i ∈ g.toIndex.rows k ∧ rd g.val i = v := by
  simp [Adj.list]

/-- The same for adjacency lists: row `i` contributes the edge `key i -> val[i]`. -/
theorem Threaded.mem_list {key : Nat → Nat} {n m : Nat} {g : Adj}
    (h : Threaded key n m g.head g.next) {k v : Nat} :
    v ∈ g.list k ↔ k < n ∧ ∃ i, i < m ∧ key i = k ∧ rd g.val i = v := by
  rw [Adj.mem_list]
  constructor
  · rintro ⟨i, hi, hv⟩
    have := h.mem_rows.1 hi
    exact ⟨this.1, i, this.2.1, this.2.2, hv⟩
  · rintro ⟨hk, i, hi, hki, hv⟩
    exact ⟨i, h.mem_rows.2 ⟨hk, hi, hki⟩, hv⟩

theorem Index.thread_threaded {n m i : Nat} {ks head next : Array Nat}
    (h : Threaded (rd ks) n i head next) (hs : next.size = i) (hle : i ≤ m) :
    Threaded (rd ks) n m (Index.thread m ks i head next).head
      (Index.thread m ks i head next).next := by
  fun_induction Index.thread m ks i head next with
  | case1 i head next hi k prev ih => exact ih (h.push hs) (by simp [hs]) hi
  | case2 i head next hi => exact (show i = m by omega) ▸ h

theorem Index.threadFast_threaded {n : Nat} {m i : USize} {ks head next : Array Nat}
    {hks : m.toNat ≤ ks.size} {hnx : m.toNat ≤ next.size}
    (h : Threaded (rd ks) n i.toNat head next) (hle : i.toNat ≤ m.toNat) :
    Threaded (rd ks) n m.toNat (Index.threadFast m ks i head next hks hnx).head
      (Index.threadFast m ks i head next hks hnx).next := by
  fun_induction Index.threadFast m ks i head next hks hnx with
  | case1 =>
    rename_i i head next hnx _ hi hi1 k i' hk prev ih
    have hi1 : i'.toNat = i.toNat + 1 := hi1
    have hin := Nat.lt_of_lt_of_le hi hnx
    have hkey : rd ks i.toNat = k := rd_eq_getElem _
    have := h.write hin
    rw [hkey, ← hi1, rd_eq_getElem hk, wr_eq_set hk, wr_eq_set hin] at this
    exact ih this (by omega)
  | case2 =>
    -- a key out of range: the row goes on no list
    rename_i i head next hnx _ hi hi1 k i' hk ih
    have hi1 : i'.toNat = i.toNat + 1 := hi1
    have hkey : rd ks i.toNat = k := rd_eq_getElem _
    have := h.step (next' := next) (fun hlt => absurd (h.size ▸ hkey ▸ hlt) hk) fun _ _ => rfl
    rw [hkey, wr_of_ge (Nat.not_lt.1 hk), ← hi1] at this
    exact ih this (by omega)
  | case3 =>
    rename_i i head next hnx hlt
    have : i.toNat = m.toNat := by
      have := mt USize.lt_iff_toNat_lt.2 hlt
      omega
    exact this ▸ h

theorem Index.build_threaded (n m : Nat) (ks : Array Nat) :
    Threaded (rd ks) n m (Index.build n m ks).head (Index.build n m ks).next := by
  unfold Index.build
  split
  · next h =>
    have hm : m.toUSize.toNat = m := USize.toNat_ofNat_of_lt_32 (by omega)
    have := Index.threadFast_threaded (m := m.toUSize) (i := 0) (ks := ks)
      (hks := by omega) (hnx := by rw [Array.size_replicate]; omega)
      (Threaded.empty (rd ks) n (Array.replicate m 0)) (by simp)
    simpa only [hm] using this
  · exact Index.thread_threaded (.empty _ _ _) (by simp) (Nat.zero_le _)

/-! ## Tags -/

/-- Write `tag` at every value listed under key `k`. -/
@[inline] def Adj.mark (g : Adj) (k tag : Nat) (a : Array Nat) : Array Nat :=
  g.toIndex.fold k (fun a i => wr a (rd g.val i) tag) a

/-! ## Reachability -/

/-- Least set containing the seeds and closed under allowed edges. -/
inductive Reach (seed : Nat → Prop) (adj : Nat → Nat → Prop) (expand enter : Nat → Prop) :
    Nat → Prop
  | seed {x} : seed x → Reach seed adj expand enter x
  | step {x y} : Reach seed adj expand enter x → expand x → adj x y → enter y →
      Reach seed adj expand enter y

/-! ## Facts about row lists and tags -/

theorem Index.mem_rows_build (n m : Nat) (ks : Array Nat) (k i : Nat) :
    i ∈ (Index.build n m ks).rows k ↔ k < n ∧ i < m ∧ rd ks i = k :=
  (Index.build_threaded n m ks).mem_rows

theorem Index.foldFrom_eq {σ : Type} (next : Array Nat) (step : σ → Nat → σ) (e : Nat) (s : σ) :
    Index.foldFrom next step e s = (Index.rowsFrom next e).foldl step s := by
  fun_induction Index.foldFrom next step e s with
  | case1 => simp [Index.rowsFrom_zero]
  | case2 e s h i e' s' h' ih => rw [Index.rowsFrom_of_pos _ h, if_pos h', List.foldl_cons, ih]
  | case3 e s h i e' s' h' => rw [Index.rowsFrom_of_pos _ h, if_neg h']; rfl

theorem Index.fold_eq {σ : Type} (g : Index) (k : Nat) (step : σ → Nat → σ) (s : σ) :
    g.fold k step s = (g.rows k).foldl step s :=
  Index.foldFrom_eq ..

theorem Adj.mem_list_build (n : Nat) (ks vs : Array Nat) (k v : Nat) :
    v ∈ (Adj.build n ks vs).list k ↔ k < n ∧ ∃ i : Nat, ks[i]? = some k ∧ vs[i]? = some v := by
  have h : Threaded (rd ks) n (min ks.size vs.size) (Adj.build n ks vs).head
      (Adj.build n ks vs).next := Index.build_threaded ..
  rw [h.mem_list, show (Adj.build n ks vs).val = vs from rfl]
  refine and_congr_right fun _ => exists_congr fun i => ?_
  constructor
  · rintro ⟨hi, hk, hv⟩
    rw [rd_eq_getElem (by omega)] at hk hv
    exact ⟨Array.getElem?_eq_some_iff.2 ⟨_, hk⟩, Array.getElem?_eq_some_iff.2 ⟨_, hv⟩⟩
  · rintro ⟨hk, hv⟩
    obtain ⟨hi, hk⟩ := Array.getElem?_eq_some_iff.1 hk
    obtain ⟨hj, hv⟩ := Array.getElem?_eq_some_iff.1 hv
    exact ⟨by omega, by rw [rd_eq_getElem hi, hk], by rw [rd_eq_getElem hj, hv]⟩

theorem Adj.mark_eq (g : Adj) (k tag : Nat) (a : Array Nat) :
    g.mark k tag a = (g.list k).foldl (fun a v => wr a v tag) a := by
  simp [Adj.mark, Adj.list, Index.fold_eq, List.foldl_map]

theorem Adj.size_mark (g : Adj) (k tag : Nat) (a : Array Nat) :
    (g.mark k tag a).size = a.size := by
  rw [Adj.mark_eq]
  induction g.list k generalizing a with
  | nil => rfl
  | cons v l ih => simp [ih, size_wr]

/-- What `mark` leaves at every index. -/
theorem Adj.rd_mark_eq (g : Adj) (k tag : Nat) (a : Array Nat) (y : Nat) :
    rd (g.mark k tag a) y = if y ∈ g.list k ∧ y < a.size then tag else rd a y := by
  rw [Adj.mark_eq]
  induction g.list k generalizing a with
  | nil => simp
  | cons v l ih => simp only [List.foldl_cons, ih, rd_wr, size_wr, List.mem_cons]; grind

end VP
