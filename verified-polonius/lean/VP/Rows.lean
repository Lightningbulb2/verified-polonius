/-
# Reading raw tables

The only code that touches the bytes of the input. Every reader checks the ids it meets: it
returns `none` exactly when it found one out of range.
-/
import VP.Word

namespace VP

/-! ## Row by row

What the readers below compute, said plainly. This is also what runs for a table too large for a
machine index: there is no such table, but nothing in Lean says so, and the final theorem should
not have to mention it. -/

/-- The rows in order. -/
def Rel1.toList (r : Rel1) : List Nat := (List.range r.rows).map fun i => u32At r.bytes (4 * i)
@[inherit_doc Rel1.toList] def Rel2.toList (r : Rel2) : List (Nat × Nat) :=
  (List.range r.rows).map fun i => (u32At r.bytes (8 * i), u32At r.bytes (8 * i + 4))
@[inherit_doc Rel1.toList] def Rel3.toList (r : Rel3) : List (Nat × Nat × Nat) :=
  (List.range r.rows).map fun i =>
    (u32At r.bytes (12 * i), u32At r.bytes (12 * i + 4), u32At r.bytes (12 * i + 8))

/-- Fold over the rows in order; `none` if a row is not in `[0, n)`. -/
def Rel1.each? {σ : Type} (r : Rel1) (n : Nat) (step : σ → Nat → σ) (s : σ) : Option σ :=
  r.toList.foldlM (fun s x => if x < n then some (step s x) else none) s
@[inherit_doc Rel1.each?] def Rel2.each? {σ : Type} (r : Rel2) (n m : Nat)
    (step : σ → Nat → Nat → σ) (s : σ) : Option σ :=
  r.toList.foldlM (fun s c => if c.1 < n ∧ c.2 < m then some (step s c.1 c.2) else none) s
@[inherit_doc Rel1.each?] def Rel3.each? {σ : Type} (r : Rel3) (n m k : Nat)
    (step : σ → Nat → Nat → Nat → σ) (s : σ) : Option σ :=
  r.toList.foldlM (fun s c => if c.1 < n ∧ c.2.1 < m ∧ c.2.2 < k then some (step s c.1 c.2.1 c.2.2)
    else none) s

/-- Can a machine index reach every byte? Always true in practice. -/
abbrev Fits (b : ByteArray) : Prop := b.usize.toNat = b.size

/-! ## Reading without bounds checks

The loops below walk over the bytes with a machine index `u`. That the bytes they ask for are
there is proved, not tested; the proofs travel with the loops and do not exist at run time. -/

/-- The `w` bytes from byte `u` on are there. -/
structure Room (b : ByteArray) (u : USize) (w : Nat) : Prop where
  small : b.size < USize.size
  le : u.toNat + w ≤ b.size

/-- A loop over rows of `w` bytes is at byte `u`, with whole rows from there to `stop`. -/
structure AtRow (b : ByteArray) (w : Nat) (stop u : USize) : Prop where
  small : b.size < USize.size
  stop_le : stop.toNat ≤ b.size
  le : u.toNat ≤ stop.toNat
  dvd : w ∣ stop.toNat - u.toNat

section
variable {b : ByteArray} {w k c d : Nat} {stop u v : USize}

/-- An offset inside the bytes that are there: the sum does not wrap around. -/
theorem Room.toNat_add (r : Room b u w) (hk : k ≤ w) (hv : v.toNat = k) :
    (u + v).toNat = u.toNat + k := by
  have := r.small; have := r.le
  rw [USize.toNat_add, hv]
  exact Nat.mod_eq_of_lt (show u.toNat + k < USize.size by omega)

/-- The same for a literal, such as the offset of a column. -/
theorem Room.toNat_lit (r : Room b u w) (hk : k ≤ w) : (u + OfNat.ofNat k).toNat = u.toNat + k :=
  r.toNat_add hk (USize.toNat_ofNat_of_lt (by have := r.small; have := r.le; omega))

/-- The bound that `uget` asks for. -/
theorem Room.lt (r : Room b u 1) : u.toNat < b.size := r.le

/-- The first `c` bytes. -/
theorem Room.first (r : Room b u (d + c)) : Room b u c := ⟨r.small, by have := r.le; omega⟩

/-- The `c` bytes at offset `k`. -/
theorem Room.col (r : Room b u (d + (k + c))) : Room b (u + OfNat.ofNat k) c :=
  ⟨r.small, by have := r.le; rw [r.toNat_lit (by omega)]; omega⟩

/-- Before `stop` there is a whole row. -/
theorem AtRow.row_le (p : AtRow b w stop u) (h : u < stop) : u.toNat + w ≤ stop.toNat := by
  have h := USize.lt_iff_toNat_lt.1 h
  have := Nat.le_of_dvd (by omega) p.dvd
  omega

/-- The row at `u` can be read. -/
theorem AtRow.room (p : AtRow b w stop u) (h : u < stop) : Room b u w :=
  ⟨p.small, Nat.le_trans (p.row_le h) p.stop_le⟩

/-- `k` rows further. -/
theorem AtRow.move (p : AtRow b w stop u) (e : v.toNat = u.toNat + w * k)
    (h : v.toNat ≤ stop.toNat) : AtRow b w stop v where
  small := p.small
  stop_le := p.stop_le
  le := h
  dvd := by rw [e, ← Nat.sub_sub]; exact Nat.dvd_sub p.dvd (Nat.dvd_mul_right w k)

/-- The next row does not wrap around. -/
theorem AtRow.toNat_next (p : AtRow b w stop u) (h : u < stop) :
    (u + OfNat.ofNat w).toNat = u.toNat + w :=
  (p.room h).toNat_lit (Nat.le_refl w)

/-- One row further. -/
theorem AtRow.next (p : AtRow b w stop u) (h : u < stop) : AtRow b w stop (u + OfNat.ofNat w) :=
  p.move (k := 1) (by rw [p.toNat_next h, Nat.mul_one]) (p.toNat_next h ▸ p.row_le h)

/-- Why the loops end. -/
theorem AtRow.less (p : AtRow b w stop u) (h : u < stop) :
    stop.toNat - (u + OfNat.ofNat w).toNat < stop.toNat - u.toNat := by
  have h' := USize.lt_iff_toNat_lt.1 h
  have := Nat.pos_of_dvd_of_pos p.dvd (by omega)
  rw [p.toNat_next h]; omega

/-- Where the loops start. -/
theorem AtRow.start (h : Fits b) (e : stop.toNat = b.size / w * w) : AtRow b w stop 0 where
  small := by rw [← h]; exact USize.toNat_lt_size _
  stop_le := by rw [e]; exact Nat.div_mul_le_self ..
  le := by simp
  dvd := by simp [e, Nat.dvd_mul_left]

/-- Where they stop. -/
theorem toNat_stop (h : Fits b) (hw : w < 2 ^ 32) :
    (b.usize / OfNat.ofNat w * OfNat.ofNat w).toNat = b.size / w * w := by
  have e : (OfNat.ofNat w : USize).toNat = w := USize.toNat_ofNat_of_lt_32 hw
  rw [USize.toNat_mul, USize.toNat_div, h, e]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) ?_)
  rw [← h]; exact USize.toNat_lt_size _

/-- The same for rows of `2 ^ k` bytes. -/
theorem toNat_stop_shift (h : Fits b) (hk : k < 32) :
    ((b.usize >>> OfNat.ofNat k) <<< OfNat.ofNat k).toNat = b.size / 2 ^ k * 2 ^ k := by
  have e : (OfNat.ofNat k : USize).toNat = k := USize.toNat_ofNat_of_lt_32 (by omega)
  have hk : k % System.Platform.numBits = k :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk System.Platform.le_numBits)
  rw [USize.toNat_shiftLeft, USize.toNat_shiftRight, h, e, hk, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) ?_)
  rw [← h]; exact USize.toNat_lt_size _
end

/-! ## Machine code -/

/-- The `u32` at byte `u`. Where the four reads stay together, the C compiler makes them one. -/
@[inline] def load32 (b : ByteArray) (u : USize) (r : Room b u 4) : UInt32 :=
  (b.uget u r.first.lt).toUInt32 + (b.uget (u + 1) r.col.lt).toUInt32 <<< 8 +
  (b.uget (u + 2) r.col.lt).toUInt32 <<< 16 + (b.uget (u + 3) r.col.lt).toUInt32 <<< 24

/-- The two `u32`s at byte `u`, the first in the low half; likewise one load. -/
@[inline] def load64 (b : ByteArray) (u : USize) (r : Room b u 8) : UInt64 :=
  (b.uget u r.first.lt).toUInt64 + (b.uget (u + 1) r.col.lt).toUInt64 <<< 8 +
  (b.uget (u + 2) r.col.lt).toUInt64 <<< 16 + (b.uget (u + 3) r.col.lt).toUInt64 <<< 24 +
  (b.uget (u + 4) r.col.lt).toUInt64 <<< 32 + (b.uget (u + 5) r.col.lt).toUInt64 <<< 40 +
  (b.uget (u + 6) r.col.lt).toUInt64 <<< 48 + (b.uget (u + 7) r.col.lt).toUInt64 <<< 56

/-- The loop of `fold?`: the rows from byte `u` on. -/
@[specialize] def Rel2.go {σ : Type} (n m : Nat) (step : σ → Nat → Nat → σ) (b : ByteArray)
    (stop u : USize) (s : σ) (p : AtRow b 8 stop u) : Option σ :=
  if h : u < stop then
    have r := p.room h
    let x := (load32 b u r.first).toNat
    let y := (load32 b (u + 4) r.col).toNat
    if x < n then
      if y < m then Rel2.go n m step b stop (u + 8) (step s x y) (p.next h) else none
    else none
  else some s
termination_by stop.toNat - u.toNat
decreasing_by exact p.less h

/-- Fold over the rows in order; `none` if a row is not in `[0, n) × [0, m)`. -/
@[inline] def Rel2.fold? {σ : Type} (r : Rel2) (n m : Nat) (step : σ → Nat → Nat → σ) (s : σ) :
    Option σ :=
  if h : Fits r.bytes then
    Rel2.go n m step r.bytes ((r.bytes.usize >>> 3) <<< 3) 0 s
      (.start h (toNat_stop_shift h (by decide)))
  else r.each? n m step s

@[specialize, inherit_doc Rel2.go] def Rel3.go {σ : Type} (n m k : Nat)
    (step : σ → Nat → Nat → Nat → σ) (b : ByteArray) (stop u : USize) (s : σ)
    (p : AtRow b 12 stop u) : Option σ :=
  if h : u < stop then
    have r := p.room h
    let x := (load32 b u r.first).toNat
    let y := (load32 b (u + 4) r.col).toNat
    let z := (load32 b (u + 8) r.col).toNat
    if x < n then
      if y < m then
        if z < k then Rel3.go n m k step b stop (u + 12) (step s x y z) (p.next h) else none
      else none
    else none
  else some s
termination_by stop.toNat - u.toNat
decreasing_by exact p.less h

/-- Fold over the rows in order; `none` if a row is not in `[0, n) × [0, m) × [0, k)`. -/
@[inline] def Rel3.fold? {σ : Type} (r : Rel3) (n m k : Nat) (step : σ → Nat → Nat → Nat → σ)
    (s : σ) : Option σ :=
  if h : Fits r.bytes then
    Rel3.go n m k step r.bytes (r.bytes.usize / 12 * 12) 0 s (.start h (toNat_stop h (by decide)))
  else r.each? n m k step s

/-- The loop of `column?`: the rows from byte `u` on. -/
def Rel1.go (n : Nat) (b : ByteArray) (stop u : USize) (s : Array Nat) (p : AtRow b 4 stop u) :
    Option (Array Nat) :=
  if h : u < stop then
    let x := (load32 b u (p.room h)).toNat
    if x < n then Rel1.go n b stop (u + 4) (s.push x) (p.next h) else none
  else some s
termination_by stop.toNat - u.toNat
decreasing_by exact p.less h

/-- The rows in order; `none` if one is not below `n`. -/
def Rel1.column? (r : Rel1) (n : Nat) : Option (Array Nat) :=
  if h : Fits r.bytes then
    Rel1.go n r.bytes ((r.bytes.usize >>> 2) <<< 2) 0 (Array.emptyWithCapacity (r.bytes.size / 4))
      (.start h (toNat_stop_shift h (by decide)))
  else r.each? n (fun a x => a.push x) #[]

/-- Is there no row? -/
@[inline] def Rel1.isEmpty (r : Rel1) : Bool := r.bytes.size < 4
/-- Is there no row? -/
@[inline] def Rel2.isEmpty (r : Rel2) : Bool := r.bytes.size < 8
/-- Is there no row? -/
@[inline] def Rel3.isEmpty (r : Rel3) : Bool := r.bytes.size < 12

/-- `a[y] |= t[x]` for every row `(x, y)`. -/
def Rel2.scatter? (r : Rel2) (n m : Nat) (t a : Array Nat) : Option (Array Nat) :=
  r.fold? n m (fun a x y => orAt a y (rd t x)) a

/-- `a[x] |= t[y]` for every row `(x, y)`. -/
def Rel2.gather? (r : Rel2) (n m : Nat) (t a : Array Nat) : Option (Array Nat) :=
  r.fold? n m (fun a x y => orAt a x (rd t y)) a

/-- A list of edges `src[i] -> dst[i]`. -/
structure Edges where
  src : Array Nat
  dst : Array Nat
deriving Inhabited

/-- The loop of `edges?`: the rows from byte `u` on. Like `fold?` with `Edges.push`, but without
building a pair in every turn. -/
def Rel2.edgesGo (n m : Nat) (b : ByteArray) (stop u : USize) (src dst : Array Nat)
    (p : AtRow b 8 stop u) : Option Edges :=
  if h : u < stop then
    have r := p.room h
    let x := (load32 b u r.first).toNat
    let y := (load32 b (u + 4) r.col).toNat
    if x < n then
      if y < m then Rel2.edgesGo n m b stop (u + 8) (src.push x) (dst.push y) (p.next h) else none
    else none
  else some { src, dst }
termination_by stop.toNat - u.toNat
decreasing_by exact p.less h

/-- One more edge. -/
def Edges.push (g : Edges) (x y : Nat) : Edges := { src := g.src.push x, dst := g.dst.push y }

/-- The rows as edges; `none` if a row is not in `[0, n) × [0, m)`. -/
def Rel2.edges? (r : Rel2) (n m : Nat) : Option Edges :=
  if h : Fits r.bytes then
    let k := r.bytes.size / 8
    Rel2.edgesGo n m r.bytes ((r.bytes.usize >>> 3) <<< 3) 0 (Array.emptyWithCapacity k)
      (Array.emptyWithCapacity k) (.start h (toNat_stop_shift h (by decide)))
  else r.each? n m Edges.push { src := #[], dst := #[] }

/-! ## Rows as lists

`rowsTo` is what a loop has yet to read: it starts as the whole table and loses rows in front. -/

/-- The rows of `w` bytes from byte `u` to byte `stop`; `row` reads the row at a byte.
Specification only. -/
def rowsTo {α : Type} (w : Nat) (row : Nat → α) (stop u : Nat) : List α :=
  (List.range' u ((stop - u) / w) w).map row

/-- The list begins with the row at byte `u`. -/
theorem rowsTo_cons {α : Type} {w : Nat} {row : Nat → α} {stop u : Nat} (hw : 0 < w)
    (h : u + w ≤ stop) : rowsTo w row stop u = row u :: rowsTo w row stop (u + w) := by
  rw [rowsTo, Nat.div_eq_sub_div hw (by omega), List.range'_succ, Nat.sub_sub]; rfl

/-- The row at byte `u`. Specification only. -/
def Rel2.row (b : ByteArray) (u : Nat) : Nat × Nat := (u32At b u, u32At b (u + 4))
@[inherit_doc Rel2.row] def Rel3.row (b : ByteArray) (u : Nat) : Nat × Nat × Nat :=
  (u32At b u, u32At b (u + 4), u32At b (u + 8))

section
variable {b : ByteArray} {u : USize}

/-- `uget` is `byteAt`. -/
theorem toNat_uget (h : u.toNat < b.size) : (b.uget u h).toNat = byteAt b u.toNat := by
  have h' : u.toNat < b.data.size := h
  rw [byteAt, Array.getD, dif_pos h']; rfl

/-- A byte is below 256. -/
theorem byteAt_lt (b : ByteArray) (i : Nat) : byteAt b i < 256 := UInt8.toNat_lt _

/-- An id is below `2 ^ 32`. -/
theorem u32At_lt (b : ByteArray) (i : Nat) : u32At b i < 2 ^ 32 := by
  have := byteAt_lt b i; have := byteAt_lt b (i + 1); have := byteAt_lt b (i + 2)
  have := byteAt_lt b (i + 3)
  unfold u32At; omega

/-- `load32` is `u32At`. -/
theorem toNat_load32 (r : Room b u 4) : (load32 b u r).toNat = u32At b u.toNat := by
  have h := byteAt_lt b
  have := h u.toNat; have := h (u.toNat + 1); have := h (u.toNat + 2); have := h (u.toNat + 3)
  have a1 : (u + 1).toNat = _ := r.toNat_lit (by decide)
  have a2 : (u + 2).toNat = _ := r.toNat_lit (by decide)
  have a3 : (u + 3).toNat = _ := r.toNat_lit (by decide)
  simp only [load32, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, toNat_uget,
    a1, a2, a3, u32At]
  simp [Nat.shiftLeft_eq]
  omega

/-- `load64` is two `u32At`. -/
theorem toNat_load64 (r : Room b u 8) :
    (load64 b u r).toNat = u32At b u.toNat + 2 ^ 32 * u32At b (u.toNat + 4) := by
  have h := byteAt_lt b
  have := h u.toNat; have := h (u.toNat + 1); have := h (u.toNat + 2); have := h (u.toNat + 3)
  have := h (u.toNat + 4); have := h (u.toNat + 5); have := h (u.toNat + 6)
  have := h (u.toNat + 7)
  have a1 : (u + 1).toNat = _ := r.toNat_lit (by decide)
  have a2 : (u + 2).toNat = _ := r.toNat_lit (by decide)
  have a3 : (u + 3).toNat = _ := r.toNat_lit (by decide)
  have a4 : (u + 4).toNat = _ := r.toNat_lit (by decide)
  have a5 : (u + 5).toNat = _ := r.toNat_lit (by decide)
  have a6 : (u + 6).toNat = _ := r.toNat_lit (by decide)
  have a7 : (u + 7).toNat = _ := r.toNat_lit (by decide)
  simp only [load64, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, toNat_uget,
    a1, a2, a3, a4, a5, a6, a7, u32At]
  simp [Nat.shiftLeft_eq, Nat.add_assoc]
  omega

/-- A row as the loops load it. -/
theorem Rel2.row_eq (r : Room b u 8) :
    Rel2.row b u.toNat = ((load32 b u r.first).toNat, (load32 b (u + 4) r.col).toNat) := by
  rw [toNat_load32, toNat_load32, r.toNat_lit (by decide)]; rfl

@[inherit_doc Rel2.row_eq]
theorem Rel3.row_eq (r : Room b u 12) :
    Rel3.row b u.toNat = ((load32 b u r.first).toNat, (load32 b (u + 4) r.col).toNat,
      (load32 b (u + 8) r.col).toNat) := by
  rw [toNat_load32, toNat_load32, toNat_load32, r.toNat_lit (by decide), r.toNat_lit (by decide)]
  rfl

/-- The first two columns of a row as `load64` returns them. -/
abbrev pair (x y : UInt32) : UInt64 := x.toUInt64 ||| (y.toUInt64 <<< 32)

/-- One comparison settles both origins. -/
theorem row_of_load64 {r : Room b u 8} {x y : UInt32} (e : (load64 b u r == pair x y) = true) :
    Rel3.row b u.toNat = (x.toNat, y.toNat, u32At b (u.toNat + 8)) := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  have h0 := u32At_lt b u.toNat; have h4 := u32At_lt b (u.toNat + 4)
  have hw : (pair x y).toNat = x.toNat + 2 ^ 32 * y.toNat := by
    have := Nat.shiftLeft_add_eq_or_of_lt hx y.toNat
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
    rw [Nat.mod_eq_of_lt, Nat.or_comm] <;> simp [Nat.shiftLeft_eq] at this ⊢ <;> omega
  have e := congrArg UInt64.toNat (eq_of_beq e)
  rw [toNat_load64, hw] at e
  rw [Rel3.row, show u32At b u.toNat = x.toNat by omega,
    show u32At b (u.toNat + 4) = y.toNat by omega]
end

/-! ## `subset_base` -/

/-- The rows from byte `u` to byte `v` are `(x, y, z)` for `z` in `zs`, in this order. -/
structure Run (b : ByteArray) (stop : Nat) (x y : UInt32) (zs : List Nat) (u v : Nat) : Prop where
  len : v = u + 12 * zs.length
  le : v ≤ stop
  rows : rowsTo 12 (Rel3.row b) stop u =
    zs.map (fun z => (x.toNat, y.toNat, z)) ++ rowsTo 12 (Rel3.row b) stop v

section
variable {b : ByteArray} {stop4 stop u v : USize} {x y : UInt32} {zs : List Nat}

/-- No rows. -/
theorem Run.nil {stop u : Nat} (h : u ≤ stop) : Run b stop x y [] u u := ⟨rfl, h, rfl⟩

/-- One more row in front. -/
theorem Run.cons {stop u v z : Nat} (h : u + 12 ≤ stop) (e : Rel3.row b u = (x.toNat, y.toNat, z))
    (k : Run b stop x y zs (u + 12) v) : Run b stop x y (z :: zs) u v where
  len := by rw [k.len, List.length_cons]; omega
  le := k.le
  rows := by rw [rowsTo_cons (by decide) h, k.rows, e]; rfl

/-- After a run a loop may go on. -/
theorem AtRow.after (p : AtRow b 12 stop u) (k : Run b stop.toNat x y zs u.toNat v.toNat) :
    AtRow b 12 stop v :=
  p.move k.len k.le

/-- Why the loops below end. -/
theorem Run.less (k : Run b stop.toNat x y zs u.toNat v.toNat) (h : u < stop)
    (hz : 0 < zs.length) : stop.toNat - v.toNat < stop.toNat - u.toNat := by
  have := k.len; have := USize.lt_iff_toNat_lt.1 h
  omega

/-- The first row from `u` on whose origins are not `w`, or `stop`. -/
def skip1 (b : ByteArray) (w : UInt64) (u stop : USize) (p : AtRow b 12 stop u) : USize :=
  if h : u < stop then
    if load64 b u (p.room h).first == w then skip1 b w (u + 12) stop (p.next h) else u
  else u
termination_by stop.toNat - u.toNat
decreasing_by exact p.less h

/-- `skip1` skips a run. -/
theorem skip1_run (p : AtRow b 12 stop u) :
    ∃ zs, Run b stop.toNat x y zs u.toNat (skip1 b (pair x y) u stop p).toNat := by
  fun_induction skip1 with
  | case1 u p h e ih =>
    obtain ⟨zs, k⟩ := ih
    rw [p.toNat_next h] at k
    exact ⟨_, k.cons (p.row_le h) (row_of_load64 e)⟩
  | case2 u p => exact ⟨[], .nil p.le⟩
  | case3 u p => exact ⟨[], .nil p.le⟩

/-- Below `stop - 36` there are four rows to read. -/
theorem AtRow.four (p : AtRow b 12 stop u) (h4 : stop4.toNat = stop.toNat - 36) (h : u < stop4) :
    u.toNat + 48 ≤ stop.toNat := by
  have := p.le; have := p.dvd; have := USize.lt_iff_toNat_lt.1 h
  omega

/-- `skip1`, four rows at a time. -/
def skip4 (b : ByteArray) (w : UInt64) (u stop4 stop : USize) (p : AtRow b 12 stop u)
    (h4 : stop4.toNat = stop.toNat - 36) : USize :=
  if h : u < stop4 then
    have r : Room b u 48 := ⟨p.small, Nat.le_trans (p.four h4 h) p.stop_le⟩
    if load64 b u r.first == w then
      if load64 b (u + 12) r.col == w then
        if load64 b (u + 24) r.col == w then
          if load64 b (u + 36) r.col == w then
            have e : (u + 48).toNat = u.toNat + 12 * 4 := r.toNat_lit (by decide)
            skip4 b w (u + 48) stop4 stop (p.move e (e ▸ p.four h4 h)) h4
          else u + 36
        else u + 24
      else u + 12
    else u
  else skip1 b w u stop p
termination_by stop.toNat - u.toNat
decreasing_by rw [e]; have := p.four h4 h; omega

/-- `skip4` skips a run. -/
theorem skip4_run (p : AtRow b 12 stop u) (h4 : stop4.toNat = stop.toNat - 36) :
    ∃ zs, Run b stop.toNat x y zs u.toNat (skip4 b (pair x y) u stop4 stop p h4).toNat := by
  have row {k : Nat} {u : USize} (r : Room b u 48) {r' : Room b (u + OfNat.ofNat k) 8} (hk : k ≤ 48)
      (e : (load64 b (u + OfNat.ofNat k) r' == pair x y) = true) := r.toNat_lit hk ▸ row_of_load64 e
  fun_induction skip4 with
  | case1 u p h r e0 e1 e2 e3 e ih =>
    obtain ⟨zs, k⟩ := ih
    have := p.four h4 h
    rw [e] at k
    exact ⟨_, .cons (by omega) (row_of_load64 e0) <| .cons (by omega) (row r (by decide) e1) <|
      .cons (by omega) (row r (by decide) e2) <| .cons (by omega) (row r (by decide) e3) k⟩
  | case2 u p h r e0 e1 e2 e3 =>
    have := p.four h4 h
    rw [r.toNat_lit (k := 36) (by decide)]
    exact ⟨_, .cons (by omega) (row_of_load64 e0) <| .cons (by omega) (row r (by decide) e1) <|
      .cons (by omega) (row r (by decide) e2) <| .nil (by omega)⟩
  | case3 u p h r e0 e1 e2 =>
    have := p.four h4 h
    rw [r.toNat_lit (k := 24) (by decide)]
    exact ⟨_, .cons (by omega) (row_of_load64 e0) <| .cons (by omega) (row r (by decide) e1) <|
      .nil (by omega)⟩
  | case4 u p h r e0 e1 =>
    have := p.four h4 h
    rw [r.toNat_lit (k := 12) (by decide)]
    exact ⟨_, .cons (by omega) (row_of_load64 e0) <| .nil (by omega)⟩
  | case5 u p h r e0 => exact ⟨_, .nil p.le⟩
  | case6 u p h => exact skip1_run p

/-- The row at `u` and what `staticGo` skips after it. The first turn of `skip4` is written out
there, because most runs have a single row. -/
theorem skip_run {z : Nat} (p : AtRow b 12 stop u) (h : u < stop)
    (e : Rel3.row b u.toNat = (x.toNat, y.toNat, z)) (h4 : stop4.toNat = stop.toNat - 36) :
    ∃ z zs, Run b stop.toNat x y (z :: zs) u.toNat (if h' : u + 12 < stop then
      (if load64 b (u + 12) ((p.next h).room h').first == pair x y then
        skip4 b (pair x y) (u + 12 + 12) stop4 stop ((p.next h).next h') h4 else u + 12)
      else u + 12).toNat := by
  suffices k : ∃ zs, Run b stop.toNat x y zs (u + 12).toNat _ from
    k.elim fun zs k => ⟨z, zs, .cons (p.row_le h) e (p.toNat_next h ▸ k)⟩
  have p := p.next h
  split
  · next h' =>
    split
    · next e =>
      obtain ⟨zs, k⟩ := skip4_run (p.next h') h4
      rw [p.toNat_next h'] at k
      exact ⟨_, k.cons (p.row_le h') (row_of_load64 e)⟩
    · exact ⟨[], .nil p.le⟩
  · exact ⟨[], .nil p.le⟩

/-- Where `skip4` has to stop, computed without going below 0. -/
theorem AtRow.toNat_stop4 (p : AtRow b 12 stop 0) :
    (if stop < 48 then 0 else stop - 36 : USize).toNat = stop.toNat - 36 := by
  have := p.dvd
  split
  · next h => have := USize.lt_iff_toNat_lt.1 h; simp at *; omega
  · next h =>
    have := mt USize.lt_iff_toNat_lt.2 h
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 _)] <;> simp at *; omega
end

/-- The loop of `static?`: the rows from byte `u` on. -/
def staticGo (n : Nat) (b : ByteArray) (stop4 stop u : USize) (src dst : Array Nat)
    (p : AtRow b 12 stop u) (h4 : stop4.toNat = stop.toNat - 36) : Option Edges :=
  if h : u < stop then
    have r := p.room h
    let x := load32 b u r.first
    let y := load32 b (u + 4) r.col
    if x.toNat < n then
      if y.toNat < n then
        let w := x.toUInt64 ||| (y.toUInt64 <<< 32)
        let u' := u + 12
        have p' := p.next h
        let u' := if h : u' < stop then (if load64 b u' (p'.room h).first == w then
          skip4 b w (u' + 12) stop4 stop (p'.next h) h4 else u') else u'
        have k : ∃ z zs, Run b stop.toNat x y (z :: zs) u.toNat u'.toNat :=
          skip_run p h (Rel3.row_eq r) h4
        have q : AtRow b 12 stop u' := let ⟨_, _, k⟩ := k; p.after k
        if x == y then staticGo n b stop4 stop u' src dst q h4
        else staticGo n b stop4 stop u' (src.push x.toNat) (dst.push y.toNat) q h4
      else none
    else none
  else some { src, dst }
termination_by stop.toNat - u.toNat
decreasing_by all_goals exact let ⟨_, _, k⟩ := k; k.less h (Nat.succ_pos _)

/-- Adds to `g` the edges `a -> b`, `a ≠ b`, of the rows `(a, b, _)`; runs of equal pairs give one
edge. `none` if an origin is not below `n`. Points are not looked at. -/
def Rel3.static? (r : Rel3) (n : Nat) (g : Edges) : Option Edges :=
  if h : Fits r.bytes then
    let stop := r.bytes.usize / 12 * 12
    let stop4 := if stop < 48 then 0 else stop - 36
    have p : AtRow r.bytes 12 stop 0 := .start h (toNat_stop h (by decide))
    staticGo n r.bytes stop4 stop 0 g.src g.dst p p.toNat_stop4
  else r.each? n n (2 ^ 32) (fun g x y _ => if x = y then g else g.push x y) g

/-! ## `subset_base` for the exact stage -/

/-- Do rows `u, u + 12, ..` say `(x, y, i), (x, y, i + 1), .. (x, y, n - 1)`? -/
def fullRun (b : ByteArray) (w : UInt64) (n : Nat) (stop u : USize) (i : Nat)
    (p : AtRow b 12 stop u) : Bool :=
  if i < n then
    if h : u < stop then
      have r := p.room h
      if load64 b u r.first == w then
        if (load32 b (u + 8) r.col).toNat = i then
          fullRun b w n stop (u + 12) (i + 1) (p.next h) else false
      else false
    else false
  else true
termination_by n - i

section
variable {b : ByteArray} {n : Nat} {stop u : USize} {x y : UInt32}

/-- If `fullRun` says yes, a run through the points `i, .., n - 1` starts at byte `u`. -/
theorem fullRun_run {i : Nat} {p : AtRow b 12 stop u}
    (h : fullRun b (pair x y) n stop u i p = true) :
    ∃ v, Run b stop.toNat x y (List.range' i (n - i)) u.toNat v := by
  fun_induction fullRun with
  | case1 u p hu r e hi ih =>
    obtain ⟨v, k⟩ := ih h
    have hz : (load32 b (u + 8) r.col).toNat = u32At b (u.toNat + 8) := by
      rw [toNat_load32, r.toNat_lit (by decide)]
    rw [p.toNat_next hu] at k
    rw [hz] at k hi ⊢
    rw [show n - u32At b (u.toNat + 8) = n - (u32At b (u.toNat + 8) + 1) + 1 by omega,
      List.range'_succ]
    exact ⟨v, k.cons (p.row_le hu) (row_of_load64 e)⟩
  | case2 | case3 | case4 => cases h
  | case5 u i p hi =>
    rw [Nat.sub_eq_zero_of_le (Nat.not_lt.1 hi)]
    exact ⟨_, .nil p.le⟩

/-- A row `(x, y, 0)` and a full run from point 1: rows for all points, and `u + 12 * n` is the
byte after them. -/
theorem AtRow.full {z : Nat} (p : AtRow b 12 stop u) (h : u < stop)
    (e : Rel3.row b u.toNat = (x.toNat, y.toNat, z)) (hz : z = 0) (hn : 0 < n)
    (hf : fullRun b (pair x y) n stop (u + 12) 1 (p.next h) = true) :
    Run b stop.toNat x y (List.range n) u.toNat (u + 12 * n.toUSize).toNat := by
  obtain ⟨v, k⟩ := fullRun_run hf
  rw [p.toNat_next h] at k
  have k := k.cons (p.row_le h) e
  rw [hz, ← List.range'_succ (step := 1), Nat.sub_add_cancel hn, ← List.range_eq_range'] at k
  have hv := k.len; have := k.le; have := p.stop_le; have := p.small
  rw [List.length_range] at hv
  have r : Room b u (12 * n) := ⟨p.small, by omega⟩
  have h12 : (12 * n.toUSize).toNat = 12 * n := by
    rw [USize.toNat_mul, show n.toUSize.toNat = n from USize.toNat_ofNat_of_lt' (by omega)]
    simpa using Nat.mod_eq_of_lt (show 12 * n < USize.size by omega)
  rwa [r.toNat_add (Nat.le_refl _) h12, ← hv]
end

/-- `subset_base` cut down to the origins `o` with `kx[o] ≠ 0`, renamed to `kx[o] - 1`:
edges present at every point, and the other rows. -/
structure Base where
  all : Edges
  src : Array Nat
  dst : Array Nat
  at_ : Array Nat

/-- The loop of `base?`: the rows from byte `u` on. `ps -> pd` are the edges present at every point,
`rs -> rt` those at point `rp`. -/
def baseGo (nO n : Nat) (kx : Array Nat) (b : ByteArray) (stop u : USize)
    (ps pd rs rt rp : Array Nat) (p : AtRow b 12 stop u) : Option Base :=
  if h : u < stop then
    have r := p.room h
    let x := load32 b u r.first
    let y := load32 b (u + 4) r.col
    let z := (load32 b (u + 8) r.col).toNat
    if hr : x.toNat < nO && y.toNat < nO && z < n then
      let i := rd kx x.toNat
      let j := rd kx y.toNat
      if i = 0 || j = 0 || i = j then baseGo nO n kx b stop (u + 12) ps pd rs rt rp (p.next h)
      else if hf : z = 0 && fullRun b (x.toUInt64 ||| (y.toUInt64 <<< 32)) n stop (u + 12) 1
          (p.next h) then
        have hn : 0 < n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; omega
        have k : Run b stop.toNat x y (List.range n) u.toNat (u + 12 * n.toUSize).toNat := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
          exact p.full h (Rel3.row_eq r) hf.1 hn hf.2
        baseGo nO n kx b stop (u + 12 * n.toUSize) (ps.push (i - 1)) (pd.push (j - 1)) rs rt rp
          (p.after k)
      else baseGo nO n kx b stop (u + 12) ps pd (rs.push (i - 1)) (rt.push (j - 1)) (rp.push z)
        (p.next h)
    else none
  else some { all := { src := ps, dst := pd }, src := rs, dst := rt, at_ := rp }
termination_by stop.toNat - u.toNat
decreasing_by
  · exact p.less h
  · exact k.less h (by simpa using hn)
  · exact p.less h

/-- The rows of `subset_base`, points included, restricted to the origins numbered by `kx`; `all`
lists edges present at every point that are known already. -/
def Rel3.base? (r : Rel3) (nO n : Nat) (kx : Array Nat) (all : Edges) : Option Base :=
  if h : Fits r.bytes then
    baseGo nO n kx r.bytes (r.bytes.usize / 12 * 12) 0 all.src all.dst #[] #[] #[]
      (.start h (toNat_stop h (by decide)))
  else r.each? nO nO n (fun B x y z =>
    if rd kx x = 0 ∨ rd kx y = 0 ∨ rd kx x = rd kx y then B
    else { B with
      src := B.src.push (rd kx x - 1), dst := B.dst.push (rd kx y - 1), at_ := B.at_.push z })
    { all, src := #[], dst := #[], at_ := #[] }

/-! ## Contracts -/

/-- `toList` lists the rows of the table. -/
theorem Rel1.mem_toList {r : Rel1} {x : Nat} : x ∈ r.toList ↔ r.Has x := by
  simp [Rel1.toList, Rel1.Has]
@[inherit_doc Rel1.mem_toList]
theorem Rel2.mem_toList {r : Rel2} {x y : Nat} : (x, y) ∈ r.toList ↔ r.Has x y := by
  simp [Rel2.toList, Rel2.Has]
@[inherit_doc Rel1.mem_toList]
theorem Rel3.mem_toList {r : Rel3} {x y z : Nat} : (x, y, z) ∈ r.toList ↔ r.Has x y z := by
  simp [Rel3.toList, Rel3.Has]

/-- `isEmpty` says that there is no row. -/
theorem Rel1.isEmpty_iff {r : Rel1} : r.isEmpty = true ↔ ∀ x, ¬ r.Has x := by
  simp only [Rel1.isEmpty, decide_eq_true_eq, Rel1.Has, Rel1.rows]
  exact ⟨fun h _ ⟨i, hi, _⟩ => by omega, fun h => Nat.lt_of_not_le fun _ => h _ ⟨0, by omega, rfl⟩⟩
@[inherit_doc Rel1.isEmpty_iff]
theorem Rel2.isEmpty_iff {r : Rel2} : r.isEmpty = true ↔ ∀ x y, ¬ r.Has x y := by
  simp only [Rel2.isEmpty, decide_eq_true_eq, Rel2.Has, Rel2.rows]
  exact ⟨fun h _ _ ⟨i, hi, _⟩ => by omega,
    fun h => Nat.lt_of_not_le fun _ => h _ _ ⟨0, by omega, rfl, rfl⟩⟩
@[inherit_doc Rel1.isEmpty_iff]
theorem Rel3.isEmpty_iff {r : Rel3} : r.isEmpty = true ↔ ∀ x y z, ¬ r.Has x y z := by
  simp only [Rel3.isEmpty, decide_eq_true_eq, Rel3.Has, Rel3.rows]
  exact ⟨fun h _ _ _ ⟨i, hi, _⟩ => by omega,
    fun h => Nat.lt_of_not_le fun _ => h _ _ _ ⟨0, by omega, rfl, rfl, rfl⟩⟩

/-! ### Loops and lists

First the plain readers: each is the fold `each?` over the list of rows. -/

/-- What a reader may answer for the rows `l`: `none` if one of them is not `ok`, otherwise some
`v` with `P v`. -/
inductive Answer {α β : Type} (ok : α → Prop) (l : List α) (P : β → Prop) : Option β → Prop
  | none {c : α} (hc : c ∈ l) (h : ¬ ok c) : Answer ok l P none
  | some {v : β} (hv : P v) (h : ∀ c, c ∈ l → ok c) : Answer ok l P (some v)

/-- An answer for `l` is one for `l₁ ++ l` if the rows `l₁` are `ok` and accounted for. -/
theorem Answer.append {α β : Type} {ok : α → Prop} {l₁ l : List α} {P P' : β → Prop}
    {o : Option β} (h₁ : ∀ c, c ∈ l₁ → ok c) (hP : ∀ v, P v → P' v) :
    Answer ok l P o → Answer ok (l₁ ++ l) P' o
  | .none hc h => .none (List.mem_append_right _ hc) h
  | .some hv h => .some (hP _ hv) fun c hc => (List.mem_append.1 hc).elim (h₁ c) (h c)

/-- What a fold answers that stops at the first row that is not `ok`. -/
theorem answer_of_fold {α σ : Type} {ok : α → Prop} [DecidablePred ok] {f : σ → α → σ}
    {l : List α} {s : σ} {o : Option σ}
    (h : l.foldlM (fun s c => if ok c then some (f s c) else none) s = o) :
    Answer ok l (· = l.foldl f s) o := by
  subst h
  induction l generalizing s with
  | nil => exact .some rfl (by simp)
  | cons c l ih =>
    rw [List.foldlM_cons]
    split
    · next h => exact ih.append (l₁ := [c]) (by simpa using h) fun _ h => h
    · next h => exact .none List.mem_cons_self h

section
variable {α : Type} {b : ByteArray} {w : Nat} {row : Nat → α} {stop u : USize}

/-- A turn of a loop takes one row off the list. -/
theorem rowsTo_next (p : AtRow b w stop u) (h : u < stop) : rowsTo w row stop.toNat u.toNat =
    row u.toNat :: rowsTo w row stop.toNat (u + OfNat.ofNat w).toNat := by
  have h' := USize.lt_iff_toNat_lt.1 h
  rw [rowsTo_cons (Nat.pos_of_dvd_of_pos p.dvd (by omega)) (p.row_le h), p.toNat_next h]

/-- A loop ends with the empty list. -/
theorem rowsTo_done (h : ¬ u < stop) : rowsTo w row stop.toNat u.toNat = [] := by
  rw [rowsTo, Nat.sub_eq_zero_of_le (Nat.not_lt.1 (mt USize.lt_iff_toNat_lt.2 h)), Nat.zero_div]
  rfl

/-- A loop starts with the whole table. -/
theorem rowsTo_start (e : stop.toNat = b.size / w * w) (hw : 0 < w) :
    rowsTo w row stop.toNat (0 : USize).toNat =
      (List.range (b.size / w)).map fun i => row (w * i) := by
  rw [e, USize.toNat_zero, rowsTo, Nat.sub_zero, Nat.mul_div_cancel _ hw]
  exact List.ext_getElem (by simp) (by simp)
end

section
variable {σ : Type} {n m k : Nat} {b : ByteArray} {stop u : USize}

/-- The loop is a fold over the rows it has yet to read. -/
theorem Rel1.go_eq (s : Array Nat) (p : AtRow b 4 stop u) : Rel1.go n b stop u s p =
    (rowsTo 4 (u32At b) stop.toNat u.toNat).foldlM
      (fun s x => if x < n then some (s.push x) else none) s := by
  fun_induction Rel1.go with
  | case3 u s p h => rw [rowsTo_done h]; rfl
  | _ u s p h => rw [rowsTo_next p h, List.foldlM_cons, ← toNat_load32 (p.room h)]; grind

@[inherit_doc Rel1.go_eq]
theorem Rel2.go_eq {step : σ → Nat → Nat → σ} (s : σ) (p : AtRow b 8 stop u) :
    Rel2.go n m step b stop u s p = (rowsTo 8 (Rel2.row b) stop.toNat u.toNat).foldlM
      (fun s c => if c.1 < n ∧ c.2 < m then some (step s c.1 c.2) else none) s := by
  fun_induction Rel2.go with
  | case4 u s p h => rw [rowsTo_done h]; rfl
  | _ u s p h r => rw [rowsTo_next p h, List.foldlM_cons, Rel2.row_eq r]; grind

/-- `edgesGo` is the loop of `fold?` with `Edges.push`. -/
theorem Rel2.edgesGo_eq {src dst : Array Nat} (p : AtRow b 8 stop u) :
    Rel2.edgesGo n m b stop u src dst p = Rel2.go n m Edges.push b stop u { src, dst } p := by
  fun_induction Rel2.edgesGo <;> rw [Rel2.go] <;> grind [Edges.push]

@[inherit_doc Rel1.go_eq]
theorem Rel3.go_eq {step : σ → Nat → Nat → Nat → σ} (s : σ) (p : AtRow b 12 stop u) :
    Rel3.go n m k step b stop u s p = (rowsTo 12 (Rel3.row b) stop.toNat u.toNat).foldlM
      (fun s c => if c.1 < n ∧ c.2.1 < m ∧ c.2.2 < k then some (step s c.1 c.2.1 c.2.2) else none)
      s := by
  fun_induction Rel3.go with
  | case5 u s p h => rw [rowsTo_done h]; rfl
  | _ u s p h r => rw [rowsTo_next p h, List.foldlM_cons, Rel3.row_eq r]; grind
end

section
variable {σ : Type} {n m k : Nat} {s s' : σ}

/-- The rows to read at the start. -/
theorem Rel1.toList_eq {r : Rel1} (h : Fits r.bytes) :
    rowsTo 4 (u32At r.bytes) ((r.bytes.usize >>> 2) <<< 2).toNat (0 : USize).toNat = r.toList :=
  rowsTo_start (toNat_stop_shift h (by decide)) (by decide)
@[inherit_doc Rel1.toList_eq]
theorem Rel2.toList_eq {r : Rel2} (h : Fits r.bytes) :
    rowsTo 8 (Rel2.row r.bytes) ((r.bytes.usize >>> 3) <<< 3).toNat (0 : USize).toNat = r.toList :=
  rowsTo_start (toNat_stop_shift h (by decide)) (by decide)
@[inherit_doc Rel1.toList_eq]
theorem Rel3.toList_eq {r : Rel3} (h : Fits r.bytes) :
    rowsTo 12 (Rel3.row r.bytes) (r.bytes.usize / 12 * 12).toNat (0 : USize).toNat = r.toList :=
  rowsTo_start (toNat_stop h (by decide)) (by decide)

/-- `column?` is a fold over the rows. -/
theorem Rel1.column?_eq (r : Rel1) : r.column? n = r.each? n (fun a x => a.push x) #[] := by
  unfold Rel1.column?; split
  · next h => rw [Rel1.go_eq, Rel1.toList_eq h, Array.emptyWithCapacity_eq]; rfl
  · rfl

/-- `fold?` is a fold over the rows. -/
theorem Rel2.fold?_eq (r : Rel2) {step : σ → Nat → Nat → σ} :
    r.fold? n m step s = r.each? n m step s := by
  unfold Rel2.fold?; split
  · next h => rw [Rel2.go_eq, Rel2.toList_eq h]; rfl
  · rfl

/-- `edges?` is a fold over the rows. -/
theorem Rel2.edges?_eq (r : Rel2) :
    r.edges? n m = r.each? n m Edges.push { src := #[], dst := #[] } := by
  unfold Rel2.edges?; split
  · next h =>
    simp only [Rel2.edgesGo_eq, Rel2.go_eq, Rel2.toList_eq h, Array.emptyWithCapacity_eq]; rfl
  · rfl

@[inherit_doc Rel2.fold?_eq]
theorem Rel3.fold?_eq (r : Rel3) {step : σ → Nat → Nat → Nat → σ} :
    r.fold? n m k step s = r.each? n m k step s := by
  unfold Rel3.fold?; split
  · next h => rw [Rel3.go_eq, Rel3.toList_eq h]; rfl
  · rfl

/-! ### What a reader answers for a whole table -/

/-- An answer means that all rows are in range. -/
theorem Rel1.of_some {β : Type} {ok : Nat → Prop} {P : β → Prop} {r : Rel1} {v : β}
    (a : Answer ok r.toList P (some v)) : P v ∧ ∀ x, r.Has x → ok x :=
  let .some hv ho := a; ⟨hv, fun _ h => ho _ (Rel1.mem_toList.2 h)⟩
/-- No answer means that a row is out of range. -/
theorem Rel1.of_none {β : Type} {ok : Nat → Prop} {P : β → Prop} {r : Rel1}
    (a : Answer ok r.toList P none) : ∃ x, r.Has x ∧ ¬ ok x :=
  let .none hc h := a; ⟨_, Rel1.mem_toList.1 hc, h⟩

@[inherit_doc Rel1.of_some]
theorem Rel2.of_some {β : Type} {ok : Nat × Nat → Prop} {P : β → Prop} {r : Rel2} {v : β}
    (a : Answer ok r.toList P (some v)) : P v ∧ ∀ x y, r.Has x y → ok (x, y) :=
  let .some hv ho := a; ⟨hv, fun _ _ h => ho _ (Rel2.mem_toList.2 h)⟩
@[inherit_doc Rel1.of_none]
theorem Rel2.of_none {β : Type} {ok : Nat × Nat → Prop} {P : β → Prop} {r : Rel2}
    (a : Answer ok r.toList P none) : ∃ x y, r.Has x y ∧ ¬ ok (x, y) :=
  let .none hc h := a; ⟨_, _, Rel2.mem_toList.1 hc, h⟩

@[inherit_doc Rel1.of_some]
theorem Rel3.of_some {β : Type} {ok : Nat × Nat × Nat → Prop} {P : β → Prop} {r : Rel3} {v : β}
    (a : Answer ok r.toList P (some v)) : P v ∧ ∀ x y z, r.Has x y z → ok (x, y, z) :=
  let .some hv ho := a; ⟨hv, fun _ _ _ h => ho _ (Rel3.mem_toList.2 h)⟩
@[inherit_doc Rel1.of_none]
theorem Rel3.of_none {β : Type} {ok : Nat × Nat × Nat → Prop} {P : β → Prop} {r : Rel3}
    (a : Answer ok r.toList P none) : ∃ x y z, r.Has x y z ∧ ¬ ok (x, y, z) :=
  let .none hc h := a; ⟨_, _, _, Rel3.mem_toList.1 hc, h⟩

/-- An answer of `fold?` is the fold over all rows, and all rows are in range. -/
theorem Rel2.fold?_some {r : Rel2} {step : σ → Nat → Nat → σ}
    (h : r.fold? n m step s = some s') :
    s' = r.toList.foldl (fun s c => step s c.1 c.2) s ∧ ∀ x y, r.Has x y → x < n ∧ y < m :=
  Rel2.of_some (answer_of_fold (r.fold?_eq.symm.trans h))
/-- No answer means that a row is out of range. -/
theorem Rel2.fold?_none {r : Rel2} {step : σ → Nat → Nat → σ} (h : r.fold? n m step s = none) :
    ∃ x y, r.Has x y ∧ ¬ (x < n ∧ y < m) :=
  Rel2.of_none (answer_of_fold (r.fold?_eq.symm.trans h))

@[inherit_doc Rel2.fold?_some]
theorem Rel3.fold?_some {r : Rel3} {step : σ → Nat → Nat → Nat → σ}
    (h : r.fold? n m k step s = some s') :
    s' = r.toList.foldl (fun s c => step s c.1 c.2.1 c.2.2) s ∧
      ∀ x y z, r.Has x y z → x < n ∧ y < m ∧ z < k :=
  Rel3.of_some (answer_of_fold (r.fold?_eq.symm.trans h))
@[inherit_doc Rel2.fold?_none]
theorem Rel3.fold?_none {r : Rel3} {step : σ → Nat → Nat → Nat → σ}
    (h : r.fold? n m k step s = none) :
    ∃ x y z, r.Has x y z ∧ ¬ (x < n ∧ y < m ∧ z < k) :=
  Rel3.of_none (answer_of_fold (r.fold?_eq.symm.trans h))
end

section
variable {n m : Nat} {t a a' : Array Nat}

/-- `column?` returns the ids of the table. -/
theorem Rel1.column?_some {r : Rel1} (h : r.column? n = some a) :
    (∀ x, x ∈ a ↔ r.Has x) ∧ ∀ x, r.Has x → x < n := by
  obtain ⟨rfl, hr⟩ := Rel1.of_some (answer_of_fold (r.column?_eq.symm.trans h))
  exact ⟨fun x => by simp [Rel1.mem_toList], hr⟩
/-- No answer means that an id is out of range. -/
theorem Rel1.column?_none {r : Rel1} (h : r.column? n = none) : ∃ x, r.Has x ∧ ¬ x < n :=
  Rel1.of_none (answer_of_fold (r.column?_eq.symm.trans h))

/-- `scatter?` adds the bits of `t[x]` to `a[y]` for every row `(x, y)`. -/
theorem Rel2.scatter?_some {r : Rel2} (h : r.scatter? n m t a = some a') :
    a'.size = a.size ∧ (∀ x y, r.Has x y → x < n ∧ y < m) ∧
      ∀ y b, (rd a' y).testBit b = true ↔ (rd a y).testBit b = true ∨
        y < a.size ∧ ∃ x, r.Has x y ∧ (rd t x).testBit b = true := by
  obtain ⟨rfl, hr⟩ := Rel2.fold?_some h
  refine ⟨size_foldl_orAt .., hr, fun y b => ?_⟩
  simp only [testBit_foldl_orAt, Prod.exists, Rel2.mem_toList]; grind
@[inherit_doc Rel2.fold?_none]
theorem Rel2.scatter?_none {r : Rel2} (h : r.scatter? n m t a = none) :
    ∃ x y, r.Has x y ∧ ¬ (x < n ∧ y < m) := Rel2.fold?_none h

/-- `gather?` adds the bits of `t[y]` to `a[x]` for every row `(x, y)`. -/
theorem Rel2.gather?_some {r : Rel2} (h : r.gather? n m t a = some a') :
    a'.size = a.size ∧ (∀ x y, r.Has x y → x < n ∧ y < m) ∧
      ∀ x b, (rd a' x).testBit b = true ↔ (rd a x).testBit b = true ∨
        x < a.size ∧ ∃ y, r.Has x y ∧ (rd t y).testBit b = true := by
  obtain ⟨rfl, hr⟩ := Rel2.fold?_some h
  refine ⟨size_foldl_orAt .., hr, fun x b => ?_⟩
  simp only [testBit_foldl_orAt, Prod.exists, Rel2.mem_toList]; grind
@[inherit_doc Rel2.fold?_none]
theorem Rel2.gather?_none {r : Rel2} (h : r.gather? n m t a = none) :
    ∃ x y, r.Has x y ∧ ¬ (x < n ∧ y < m) := Rel2.fold?_none h
end

/-! ### Edge lists -/

/-- `p -> q` is on the list. -/
def Edges.Edge (g : Edges) (p q : Nat) : Prop :=
  ∃ i, i < g.src.size ∧ rd g.src i = p ∧ rd g.dst i = q

/-- `g` lists exactly the relation `R`, whose first column is `< n` and second `< m`. -/
structure Edges.Is (g : Edges) (n m : Nat) (R : Nat → Nat → Prop) : Prop where
  size : g.dst.size = g.src.size
  edge : ∀ p q, g.Edge p q ↔ R p q
  bound : ∀ p q, R p q → p < n ∧ q < m

/-- What a search among `n` entries finds once there is one more. -/
theorem exists_lt_push {n : Nat} {P Q : Nat → Prop} (h : ∀ i, i < n → (P i ↔ Q i)) :
    (∃ i, i < n + 1 ∧ P i) ↔ (∃ i, i < n ∧ Q i) ∨ P n := by
  rw [Nat.exists_lt_succ_right]
  exact or_congr_left (exists_congr fun i => and_congr_right (h i))

/-- `g'` lists the edges of `g` and those of `R`. -/
structure Edges.Adds (g : Edges) (R : Nat → Nat → Prop) (g' : Edges) : Prop where
  size : g'.dst.size = g'.src.size
  edge : ∀ p q, g'.Edge p q ↔ g.Edge p q ∨ R p q

/-- `push` adds one edge. -/
theorem Edges.adds_push {g : Edges} (hs : g.dst.size = g.src.size) (x y : Nat) :
    g.Adds (fun p q => p = x ∧ q = y) (g.push x y) where
  size := by simp [Edges.push, hs]
  edge p q := by
    simp only [Edges.Edge, Edges.push, Array.size_push]
    exact (exists_lt_push fun i hi => by simp [rd_push, hs, Nat.ne_of_lt hi]).trans
      (or_congr_right (by simp [rd_push, hs, eq_comm]))

section
variable {n m : Nat} {g : Edges}

/-- `push` for every row of a list. -/
theorem Edges.adds_foldl (l : List (Nat × Nat)) (hs : g.dst.size = g.src.size) :
    g.Adds (fun p q => (p, q) ∈ l) (l.foldl (fun g c => g.push c.1 c.2) g) := by
  induction l generalizing g with
  | nil => exact ⟨hs, by simp⟩
  | cons c l ih =>
    have h1 := Edges.adds_push hs c.1 c.2
    have h2 := ih h1.size
    exact ⟨h2.size, fun p q => by
      simp only [List.foldl_cons, h2.edge, h1.edge, List.mem_cons, Prod.ext_iff, or_assoc]⟩

/-- An empty list has no edges. -/
theorem Edges.not_edge_nil {p q : Nat} : ¬ (Edges.mk #[] #[]).Edge p q := by
  rintro ⟨i, hi, _⟩; simp at hi

/-- `edges?` returns the rows. -/
theorem Rel2.edges?_some {r : Rel2} (h : r.edges? n m = some g) : g.Is n m r.Has := by
  obtain ⟨rfl, hr⟩ := Rel2.of_some (answer_of_fold (r.edges?_eq.symm.trans h))
  have a := Edges.adds_foldl r.toList (g := ⟨#[], #[]⟩) rfl
  exact ⟨a.size, fun p q => by simp [a.edge, Edges.not_edge_nil, Rel2.mem_toList], hr⟩
@[inherit_doc Rel2.fold?_none]
theorem Rel2.edges?_none {r : Rel2} (h : r.edges? n m = none) :
    ∃ x y, r.Has x y ∧ ¬ (x < n ∧ y < m) :=
  Rel2.of_none (answer_of_fold (r.edges?_eq.symm.trans h))

/-! ### `static?` -/

/-- What `static?` may answer for the rows `l`, given the edges `g` found before. -/
def StaticAnswer (n : Nat) (g : Edges) (l : List (Nat × Nat × Nat)) : Option Edges → Prop :=
  Answer (fun c => c.1 < n ∧ c.2.1 < n) l (g.Adds fun a b => a ≠ b ∧ ∃ p, (a, b, p) ∈ l)

/-- One run of rows with origins `x` and `y`. -/
theorem StaticAnswer.run {x y z : Nat} {zs : List Nat} {l : List (Nat × Nat × Nat)}
    {o : Option Edges} (hs : g.dst.size = g.src.size) (hx : x < n) (hy : y < n)
    (h : StaticAnswer n (if x = y then g else g.push x y) l o) :
    StaticAnswer n g ((z :: zs).map (fun z => (x, y, z)) ++ l) o := by
  refine h.append (by simp [hx, hy]) fun g' h => ⟨h.size, fun a b => ?_⟩
  rw [h.edge]
  split
  · simp; grind
  · rw [(Edges.adds_push hs x y).edge]; simp; grind

/-- The loop is right about the rows it has yet to read. -/
theorem staticGo_answer {b : ByteArray} {stop4 stop u : USize} {src dst : Array Nat}
    (p : AtRow b 12 stop u) (h4 : stop4.toNat = stop.toNat - 36) (hs : dst.size = src.size) :
    StaticAnswer n { src, dst } (rowsTo 12 (Rel3.row b) stop.toNat u.toNat)
      (staticGo n b stop4 stop u src dst p h4) := by
  induction hm : stop.toNat - u.toNat using Nat.strongRecOn generalizing u src dst with | _ m ih =>
  subst hm
  rw [staticGo]
  split
  · next h =>
    extract_lets r x y w u₁ p' u' k q
    have e : Rel3.row b u.toNat = (x.toNat, y.toNat, _) := Rel3.row_eq r
    clear_value k q u' p' u₁ w x y
    obtain ⟨z, zs, k⟩ := k
    have hk := k.less h (Nat.succ_pos _)
    split
    · next hx =>
      split
      · next hy =>
        rw [k.rows]
        refine .run hs hx hy ?_
        split
        · next e =>
          rw [if_pos (beq_iff_eq.2 (UInt32.toNat_inj.1 e))]
          exact ih _ hk q hs rfl
        · next e =>
          rw [if_neg fun h => e (congrArg _ (eq_of_beq h))]
          exact ih _ hk q (by simp [hs]) rfl
      · next hy => rw [rowsTo_next p h, e]; exact .none List.mem_cons_self fun h => hy h.2
    · next hx => rw [rowsTo_next p h, e]; exact .none List.mem_cons_self fun h => hx h.1
  · next h => rw [rowsTo_done h]; exact .some ⟨hs, by simp⟩ (by simp)

/-- The plain fold, for a table too large for a machine index, is right as well. -/
theorem staticFold_answer {l : List (Nat × Nat × Nat)} (hs : g.dst.size = g.src.size)
    (hl : ∀ c, c ∈ l → c.2.2 < 2 ^ 32) : StaticAnswer n g l
      (l.foldlM (fun g c => if c.1 < n ∧ c.2.1 < n ∧ c.2.2 < 2 ^ 32 then
        some (if c.1 = c.2.1 then g else g.push c.1 c.2.1) else none) g) := by
  induction l generalizing g with
  | nil => exact .some ⟨hs, by simp⟩ (by simp)
  | cons c l ih =>
    rw [List.foldlM_cons]
    have hc := List.forall_mem_cons.1 hl
    split
    · next h =>
      exact .run (zs := []) hs h.1 h.2.1 (ih (by split <;> simp [Edges.push, hs]) hc.2)
    · next h => exact .none List.mem_cons_self fun h' => h ⟨h'.1, h'.2, hc.1⟩

/-- The bound on points in `static?` excludes nothing. -/
theorem Rel3.point_lt {r : Rel3} {c : Nat × Nat × Nat} (h : c ∈ r.toList) : c.2.2 < 2 ^ 32 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact u32At_lt ..

/-- Either way, `static?` is right about the whole table. -/
theorem Rel3.static?_answer (r : Rel3) (hs : g.dst.size = g.src.size) :
    StaticAnswer n g r.toList (r.static? n g) := by
  unfold Rel3.static?
  split
  · next h => rw [← Rel3.toList_eq h]; exact staticGo_answer _ _ hs
  · exact staticFold_answer hs fun _ => Rel3.point_lt

/-- `static?` adds the edges between different origins that the table has at some point. -/
theorem Rel3.static?_some {r : Rel3} {g' : Edges} (hs : g.dst.size = g.src.size)
    (h : r.static? n g = some g') :
    g.Adds (fun a b => a ≠ b ∧ ∃ p, r.Has a b p) g' ∧ ∀ a b p, r.Has a b p → a < n ∧ b < n := by
  obtain ⟨a, hr⟩ := Rel3.of_some (h ▸ r.static?_answer hs)
  exact ⟨⟨a.size, fun p q => by simp only [a.edge, Rel3.mem_toList]⟩, hr⟩
/-- No answer means that an origin is out of range. -/
theorem Rel3.static?_none {r : Rel3} (hs : g.dst.size = g.src.size) (h : r.static? n g = none) :
    ∃ a b p, r.Has a b p ∧ ¬ (a < n ∧ b < n) := Rel3.of_none (h ▸ r.static?_answer hs)
end

/-! ### `base?` -/

/-- `B` lists the relation `R`: edge `i -> j` is listed for point `p` iff `R` holds at `p` between
two different origins numbered `i + 1` and `j + 1`. -/
structure Base.Is (B : Base) (R : Nat → Nat → Nat → Prop) (n : Nat) (kx : Array Nat) : Prop where
  sizeAll : B.all.dst.size = B.all.src.size
  sizeDst : B.dst.size = B.src.size
  sizeAt : B.at_.size = B.src.size
  edge : ∀ i j p, p < n →
    ((B.all.Edge i j ∨ ∃ e, e < B.src.size ∧ rd B.src e = i ∧ rd B.dst e = j ∧ rd B.at_ e = p) ↔
      i ≠ j ∧ ∃ x y, rd kx x = i + 1 ∧ rd kx y = j + 1 ∧ R x y p)

/-- Edge `i -> j` is listed for point `p`. -/
def Base.At (B : Base) (i j p : Nat) : Prop :=
  B.all.Edge i j ∨ ∃ e, e < B.src.size ∧ rd B.src e = i ∧ rd B.dst e = j ∧ rd B.at_ e = p

/-- The arrays of one list are equally long. -/
structure Base.Ok (B : Base) : Prop where
  sizeAll : B.all.dst.size = B.all.src.size
  sizeDst : B.dst.size = B.src.size
  sizeAt : B.at_.size = B.src.size

/-- `B'` lists, for the points below `n`, the edges of `B` and those of `R`. -/
structure Base.Adds (n : Nat) (B : Base) (R : Nat → Nat → Nat → Prop) (B' : Base) : Prop where
  ok : B'.Ok
  edge : ∀ i j p, p < n → (B'.At i j p ↔ B.At i j p ∨ R i j p)

/-- The edges that the rows `l` give between the origins numbered by `kx`. -/
def RowEdge (kx : Array Nat) (l : List (Nat × Nat × Nat)) (i j p : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, rd kx x = i + 1 ∧ rd kx y = j + 1 ∧ (x, y, p) ∈ l

/-- What `base?` may answer for the rows `l`, given the edges `B` found before. -/
def BaseAnswer (nO n : Nat) (kx : Array Nat) (B : Base) (l : List (Nat × Nat × Nat)) :
    Option Base → Prop :=
  Answer (fun c => c.1 < nO ∧ c.2.1 < nO ∧ c.2.2 < n) l (B.Adds n (RowEdge kx l))

section
variable {nO n : Nat} {kx : Array Nat} {B : Base} {x y z : Nat}

/-- Some rows `l₁` are read and accounted for, `l` are yet to come. -/
theorem BaseAnswer.append {B₁ : Base} {l₁ l : List (Nat × Nat × Nat)} {o : Option Base}
    (h₁ : ∀ c, c ∈ l₁ → c.1 < nO ∧ c.2.1 < nO ∧ c.2.2 < n) (hB : B.Adds n (RowEdge kx l₁) B₁)
    (h : BaseAnswer nO n kx B₁ l o) : BaseAnswer nO n kx B (l₁ ++ l) o := by
  refine Answer.append h₁ (fun B' h => ⟨h.ok, fun i j p hp => ?_⟩) h
  rw [h.edge i j p hp, hB.edge i j p hp]
  simp only [RowEdge, List.mem_append]; grind

/-- The edges of a run. -/
theorem rowEdge_run {zs : List Nat} {i j p : Nat} :
    RowEdge kx (zs.map fun z => (x, y, z)) i j p ↔
      i ≠ j ∧ rd kx x = i + 1 ∧ rd kx y = j + 1 ∧ p ∈ zs := by
  simp only [RowEdge, List.mem_map]; grind

/-- A run gives no edge if an origin has no number or both have the same. -/
theorem Base.adds_skip {zs : List Nat} (hB : B.Ok)
    (h : rd kx x = 0 ∨ rd kx y = 0 ∨ rd kx x = rd kx y) :
    B.Adds n (RowEdge kx (zs.map fun z => (x, y, z))) B :=
  ⟨hB, fun i j p _ => by rw [rowEdge_run]; exact (or_iff_left (by omega)).symm⟩

/-- A row between origins with different numbers gives an edge at its point. -/
theorem Base.adds_row (hB : B.Ok) (h : ¬ (rd kx x = 0 ∨ rd kx y = 0 ∨ rd kx x = rd kx y)) :
    B.Adds n (RowEdge kx ([z].map fun z => (x, y, z)))
      { B with src := B.src.push (rd kx x - 1), dst := B.dst.push (rd kx y - 1),
               at_ := B.at_.push z } where
  ok := ⟨hB.sizeAll, by simp [hB.sizeDst], by simp [hB.sizeAt]⟩
  edge i j p _ := by
    simp only [Base.At, Array.size_push, or_assoc, rowEdge_run]
    refine or_congr_right ((exists_lt_push fun e he => ?_).trans (or_congr_right ?_))
    · simp [rd_push, hB.sizeDst, hB.sizeAt, Nat.ne_of_lt he]
    · simp only [rd_push, hB.sizeDst, hB.sizeAt, if_true, List.mem_singleton]; omega

/-- A run through all points gives an edge at every point. -/
theorem Base.adds_full (hB : B.Ok) (h : ¬ (rd kx x = 0 ∨ rd kx y = 0 ∨ rd kx x = rd kx y)) :
    B.Adds n (RowEdge kx ((List.range n).map fun z => (x, y, z)))
      { B with all := B.all.push (rd kx x - 1) (rd kx y - 1) } where
  ok := ⟨(Edges.adds_push hB.sizeAll ..).size, hB.sizeDst, hB.sizeAt⟩
  edge i j p hp := by
    simp only [Base.At, (Edges.adds_push hB.sizeAll ..).edge, rowEdge_run, List.mem_range]
    grind

/-- The loop is right about the rows it has yet to read. -/
theorem baseGo_answer {b : ByteArray} {stop u : USize} {ps pd rs rt rp : Array Nat}
    (p : AtRow b 12 stop u) (hB : Base.Ok ⟨⟨ps, pd⟩, rs, rt, rp⟩) :
    BaseAnswer nO n kx ⟨⟨ps, pd⟩, rs, rt, rp⟩ (rowsTo 12 (Rel3.row b) stop.toNat u.toNat)
      (baseGo nO n kx b stop u ps pd rs rt rp p) := by
  induction hm : stop.toNat - u.toNat using Nat.strongRecOn generalizing u ps pd rs rt rp with
  | _ m ih =>
  subst hm
  rw [baseGo]
  split
  · next h =>
    extract_lets r x y z i j
    have e : Rel3.row b u.toNat = (x.toNat, y.toNat, z) := Rel3.row_eq r
    split
    · next hr =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      split
      · next hs =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hs
        rw [rowsTo_next p h, e]
        exact .append (l₁ := [(_, _, _)]) (by simpa [and_assoc] using hr)
          (Base.adds_skip (zs := [z]) hB hs) (ih _ (p.less h) _ hB rfl)
      · next hs =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hs
        split
        · next hf =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
          have hn : 0 < n := by omega
          have k := p.full h e hf.1 hn hf.2
          have a := Base.adds_full (n := n) hB hs
          rw [k.rows]
          exact .append (by simp; omega) a (ih _ (k.less h (by simpa using hn)) _ a.ok rfl)
        · next hf =>
          have a := Base.adds_row (n := n) (z := z) hB hs
          rw [rowsTo_next p h, e]
          exact .append (l₁ := [(_, _, _)]) (by simpa [and_assoc] using hr) a
            (ih _ (p.less h) _ a.ok rfl)
    · next hr =>
      rw [rowsTo_next p h, e]
      exact .none List.mem_cons_self fun h => hr (by simpa [and_assoc] using h)
  · next h => rw [rowsTo_done h]; exact .some ⟨hB, by simp [RowEdge]⟩ (by simp)

/-- The plain fold, for a table too large for a machine index, is right as well. -/
theorem baseFold_answer {l : List (Nat × Nat × Nat)} (hB : B.Ok) : BaseAnswer nO n kx B l
    (l.foldlM (fun B c => if c.1 < nO ∧ c.2.1 < nO ∧ c.2.2 < n then
      some (if rd kx c.1 = 0 ∨ rd kx c.2.1 = 0 ∨ rd kx c.1 = rd kx c.2.1 then B
        else { B with
          src := B.src.push (rd kx c.1 - 1), dst := B.dst.push (rd kx c.2.1 - 1),
          at_ := B.at_.push c.2.2 }) else none) B) := by
  induction l generalizing B with
  | nil => exact .some ⟨hB, by simp [RowEdge]⟩ (by simp)
  | cons c l ih =>
    rw [List.foldlM_cons]
    split
    · next h =>
      split
      · next hs =>
        exact .append (l₁ := [c]) (by simpa using h) (Base.adds_skip (zs := [c.2.2]) hB hs) (ih hB)
      · next hs =>
        have a := Base.adds_row (n := n) (z := c.2.2) hB hs
        exact .append (l₁ := [c]) (by simpa using h) a (ih a.ok)
    · next h => exact .none List.mem_cons_self h

/-- Either way, `base?` is right about the whole table. -/
theorem Rel3.base?_answer (r : Rel3) {all : Edges} (hs : all.dst.size = all.src.size) :
    BaseAnswer nO n kx ⟨all, #[], #[], #[]⟩ r.toList (r.base? nO n kx all) := by
  unfold Rel3.base?
  split
  · next h => rw [← Rel3.toList_eq h]; exact baseGo_answer _ ⟨hs, rfl, rfl⟩
  · exact baseFold_answer ⟨hs, rfl, rfl⟩
end

/-- `base?` returns the edges `all`, and those that the rows give. -/
theorem Rel3.base?_some {r : Rel3} {nO n : Nat} {kx : Array Nat} {all : Edges} {B : Base}
    (hs : all.dst.size = all.src.size) (h : r.base? nO n kx all = some B) :
    B.Ok ∧ (∀ i j p, p < n → (B.At i j p ↔ all.Edge i j ∨
      i ≠ j ∧ ∃ x y, rd kx x = i + 1 ∧ rd kx y = j + 1 ∧ r.Has x y p)) ∧
      ∀ x y p, r.Has x y p → x < nO ∧ y < nO ∧ p < n := by
  obtain ⟨a, hr⟩ := Rel3.of_some (h ▸ r.base?_answer hs)
  refine ⟨a.ok, fun i j p hp => ?_, hr⟩
  rw [a.edge i j p hp]
  simp [Base.At, RowEdge, Rel3.mem_toList]
/-- No answer means that a row is out of range. -/
theorem Rel3.base?_none {r : Rel3} {nO n : Nat} {kx : Array Nat} {all : Edges}
    (hs : all.dst.size = all.src.size) (h : r.base? nO n kx all = none) :
    ∃ x y p, r.Has x y p ∧ ¬ (x < nO ∧ y < nO ∧ p < n) := Rel3.of_none (h ▸ r.base?_answer hs)

end VP
