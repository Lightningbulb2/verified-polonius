/-
# The quick check

One pass over an outline (`Outline.lean`). It computes nothing: rustc says for every region where it
matters, for every variable where it is live, and for some loans what their scope is. All of these are
sets that have to be closed under certain steps, and this is what is checked here.

Where the check has to find something (the interval that contains a location, for example), nothing has to
be known about how it searches: what it finds is compared, and if it finds nothing the answer is `false`.
Where it must not find anything, the intervals have to be in order (`inOrder`).
-/
import VP.Outline
import VP.Rows

namespace VP.Quick
open VP

/-! ## Reading

The loaders of `Rows.lean` ask for a proof that a machine index reaches every byte. Here nothing is known
about that: `accept` tests it, but only once. So there are two more loaders, which need less. -/

/-- The `w` bytes from byte `u` on are there, and none of their numbers wraps around. -/
structure Space (b : ByteArray) (u : USize) (w : Nat) : Prop where
  small : u.toNat + w ≤ USize.size
  le : u.toNat + w ≤ b.size

section
variable {b : ByteArray} {u : USize} {w k d : Nat}

/-- The bound that `uget` asks for: for the first byte -/
theorem Space.first (r : Space b u (d + 1)) : u.toNat < b.size := by have := r.le; omega

/-- and for the one at offset `k`. -/
theorem Space.col (r : Space b u (d + (k + 1))) : (u + OfNat.ofNat k).toNat < b.size := by
  have := r.small; have := r.le
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt (by omega),
    Nat.mod_eq_of_lt (show _ < USize.size by omega)]
  omega

/-- Two words: the first one -/
theorem Space.low (r : Space b u 8) : Space b u 4 :=
  ⟨by have := r.small; omega, by have := r.le; omega⟩

/-- and the second one. -/
theorem Space.high (r : Space b u 8) : Space b (u + 4) 4 := by
  have := r.small; have := r.le
  have e : (u + 4).toNat = u.toNat + 4 := by
    rw [USize.toNat_add, show (4 : USize).toNat = 4 from USize.toNat_ofNat_of_lt_32 (by decide),
      Nat.mod_eq_of_lt (show _ < USize.size by omega)]
  exact ⟨by omega, by omega⟩

/-- Where word `i` starts. -/
theorem toNat_byte {i : UInt64} (h : 4 * i.toNat < b.usize.toNat) :
    (i.toUSize <<< 2).toNat = 4 * i.toNat := by
  have hb : _ < 2 ^ System.Platform.numBits := b.usize.toNat_lt_size
  have hi : i.toNat < 2 ^ System.Platform.numBits := by omega
  have e : (2 : USize).toNat % System.Platform.numBits = 2 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  rw [USize.toNat_shiftLeft, UInt64.toNat_toUSize, e, Nat.mod_eq_of_lt hi, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The `w` bytes from there on. -/
theorem Space.of_le {i : UInt64} (hw : 0 < w) (h : 4 * i.toNat + w ≤ b.usize.toNat) :
    Space b (i.toUSize <<< 2) w := by
  have hb := b.usize.toNat_lt_size
  have hs : b.usize.toNat ≤ b.size := USize.toNat_ofNat' ▸ Nat.mod_le ..
  have e := toNat_byte (b := b) (i := i) (by omega)
  exact ⟨by omega, by omega⟩

/-- How many words there are. -/
theorem toNat_words (b : ByteArray) : (b.usize.toUInt64 >>> 2).toNat = b.usize.toNat / 4 := by
  rw [UInt64.toNat_shiftRight, USize.toNat_toUInt64]; exact Nat.shiftRight_eq_div_pow ..

/-- Word `i` is there. -/
theorem word_le {i : UInt64} (h : i < b.usize.toUInt64 >>> 2) :
    4 * i.toNat + 4 ≤ b.usize.toNat := by
  rw [UInt64.lt_iff_toNat_lt, toNat_words] at h; omega

/-- Words `i` and `i + 1` are there. -/
theorem words_le {i : UInt64} (h : i < (b.usize.toUInt64 >>> 2) - 1 ∧ 8 ≤ b.usize) :
    4 * i.toNat + 8 ≤ b.usize.toNat := by
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt_32 (by decide)
  have h8 := USize.le_iff_toNat_le.1 h.2
  have h1 := UInt64.lt_iff_toNat_lt.1 h.1
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_words]; omega),
    toNat_words] at h1
  omega
end

/-- The same code as `load32`. -/
@[inline] def get32 (b : ByteArray) (u : USize) (r : Space b u 4) : UInt32 :=
  (b.uget u r.first).toUInt32 + (b.uget (u + 1) r.col).toUInt32 <<< 8 +
  (b.uget (u + 2) r.col).toUInt32 <<< 16 + (b.uget (u + 3) r.col).toUInt32 <<< 24

/-- The same code as `load64`. -/
@[inline] def get64 (b : ByteArray) (u : USize) (r : Space b u 8) : UInt64 :=
  (get32 b u r.low).toUInt64 + (get32 b (u + 4) r.high).toUInt64 <<< 32

/-- Word `i`, or 0 past the end. -/
@[inline] def rd (b : ByteArray) (i : UInt64) : UInt64 :=
  if h : i < b.usize.toUInt64 >>> 2 then
    (get32 b (i.toUSize <<< 2) (.of_le (by decide) (word_le h))).toUInt64
  else 0

/-- Words `i` (low half) and `i + 1`. -/
@[inline] def rd2 (b : ByteArray) (i : UInt64) : UInt64 :=
  if h : i < (b.usize.toUInt64 >>> 2) - 1 ∧ 8 ≤ b.usize then
    get64 b (i.toUSize <<< 2) (.of_le (by decide) (words_le h))
  else rd b i ||| (rd b (i + 1) <<< 32)

@[inline] def lo (w : UInt64) : UInt64 := w &&& 0xffffffff
@[inline] def hi (w : UInt64) : UInt64 := w >>> 32

/-- At which word each table starts, and how many rows some of them have. The letters: Edges, Regions,
Universal regions, Loans (N), holders (X), Intervals, Locations, Blocks, Predecessors, Successors, the
block of each location (H, a hint), and Groups of universal regions. -/
structure Tables where
  tE : UInt64
  nE : UInt64
  tR : UInt64
  tU : UInt64
  nU : UInt64
  tN : UInt64
  nN : UInt64
  tX : UInt64
  nX : UInt64
  tI : UInt64
  tL : UInt64
  tB : UInt64
  nB : UInt64
  tP : UInt64
  tS : UInt64
  tH : UInt64
  tG : UInt64
  nG : UInt64

set_option compiler.extract_closed false in
def tables (b : ByteArray) : Tables := {
  tE := rd b 0, nE := rd b 1, tR := rd b 2, tU := rd b 4, nU := rd b 5, tN := rd b 6, nN := rd b 7
  tX := rd b 8, nX := rd b 9, tI := rd b 10, tL := rd b 12, tB := rd b 14, nB := rd b 15 - 1
  tP := rd b 16, tS := rd b 18, tH := rd b 20, tG := rd b 22, nG := rd b 23 }

/-! ## Why the loops end -/

/-- One row further. -/
theorem less {i n : UInt64} (h : i < n) : n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  have h := UInt64.lt_iff_toNat_lt.1 h
  have := n.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
  simp; omega

/-- The lower part of a binary search -/
theorem less_left {i m e : UInt64} (h : i < e) (hm : m < e) :
    m.toNat - i.toNat < e.toNat - i.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h; have := UInt64.lt_iff_toNat_lt.1 hm; omega

/-- and the upper one. -/
theorem less_right {i j e : UInt64} (h : i < e) (hj : i < j ∧ j ≤ e) :
    e.toNat - j.toNat < e.toNat - i.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h; have := UInt64.lt_iff_toNat_lt.1 hj.1; omega

/-! ## Sets given as intervals `i ≤ _ < e` of the table that starts at word `t` -/

/-- Some interval contains `k`. Binary search. -/
def has (b : ByteArray) (t k i e : UInt64) : Bool :=
  if h : i < e then
    let m := (i + e) >>> 1
    let w := rd2 b (t + 2 * m)
    if k < lo w then if _h : m < e then has b t k i m else false
    else if k ≤ hi w then true
    else if _h : i < m + 1 ∧ m + 1 ≤ e then has b t k (m + 1) e else false
  else false
termination_by e.toNat - i.toNat
decreasing_by
  · exact less_left h _h
  · exact less_right h _h

/-- Each of the intervals `j ≤ _ < f` is inside one of `i ≤ _ < e`. Often most of them are the same. -/
def covers (b : ByteArray) (t i e j f : UInt64) : Bool :=
  if _h : j < f then
    if _h' : i < e then
      let v := rd2 b (t + 2 * i)
      let w := rd2 b (t + 2 * j)
      if v == w then covers b t (i + 1) e (j + 1) f
      else if lo v ≤ lo w ∧ hi w ≤ hi v then covers b t i e (j + 1) f
      else covers b t (i + 1) e j f
    else false
  else true
termination_by (e.toNat - i.toNat) + (f.toNat - j.toNat)
decreasing_by
  · exact Nat.add_lt_add (less _h') (less _h)
  · exact Nat.add_lt_add_left (less _h) _
  · exact Nat.add_lt_add_right (less _h') _

/-- `k` is one of the entries `i ≤ _ < e` of the list that starts at word `t`. Binary search. -/
def listed (b : ByteArray) (t k i e : UInt64) : Bool :=
  if h : i < e then
    let m := (i + e) >>> 1
    let x := rd b (t + m)
    if k < x then if _h : m < e then listed b t k i m else false
    else if k == x then true
    else if _h : i < m + 1 ∧ m + 1 ≤ e then listed b t k (m + 1) e else false
  else false
termination_by e.toNat - i.toNat
decreasing_by
  · exact less_left h _h
  · exact less_right h _h

/-! ## Regions -/

/-- Constraints `i ≤ _ < n`: what matters for `to` matters for `from`. Bit 0 of the flags: a loan may get
there; bit 1: it matters everywhere. -/
def edgesOk (b : ByteArray) (tE tR tI i n : UInt64) : Bool :=
  if _h : i < n then
    let e := rd2 b (tE + 2 * i)
    let x := rd2 b (tR + 4 * lo e)
    let y := rd2 b (tR + 4 * hi e)
    -- the high halves are `ends`
    if (y &&& (x ^^^ 0xffffffff00000000)) >>> 32 != 0 then false
    else if x &&& 1 == 0 then edgesOk b tE tR tI (i + 1) n
    else if y &&& 1 == 0 then false
    else if x &&& 2 != 0 then edgesOk b tE tR tI (i + 1) n
    else if y &&& 2 != 0 then false
    else
      let v := rd2 b (tR + 4 * lo e + 2)
      let w := rd2 b (tR + 4 * hi e + 2)
      if v == w || covers b tI (lo v) (hi v) (lo w) (hi w) then edgesOk b tE tR tI (i + 1) n
      else false
  else true
termination_by n.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- Universal regions `j ≤ _ < n`: each contains its own end, and matters everywhere. Unless there may be
conditions, it contains no unknown end. -/
def universalsOk (b : ByteArray) (tU tR : UInt64) (conditions : Bool) (j n : UInt64) : Bool :=
  if _h : j < n then
    let u := rd2 b (tU + 2 * j)
    let x := rd2 b (tR + 4 * lo u)
    if j < 32 && (x >>> (32 + j)) &&& 1 == 0 then false
    else if !conditions && hi x &&& (hi u ^^^ 0xffffffff) != 0 then false
    else if x &&& 3 == 1 then false
    else universalsOk b tU tR conditions (j + 1) n
  else true
termination_by n.toNat - j.toNat
decreasing_by all_goals exact less _h

/-! These loops look only at the ends of the first 32 universal regions. The next ones do that for another
group, whose `ends` start at word `e`, and what is `known` at word `k`. -/

def groupEdgesOk (b : ByteArray) (tE e i n : UInt64) : Bool :=
  if _h : i < n then
    let w := rd2 b (tE + 2 * i)
    if rd b (e + hi w) &&& (rd b (e + lo w) ^^^ 0xffffffff) != 0 then false
    else groupEdgesOk b tE e (i + 1) n
  else true
termination_by n.toNat - i.toNat
decreasing_by all_goals exact less _h

def groupUniversalsOk (b : ByteArray) (tU e k g : UInt64) (conditions : Bool) (j n : UInt64) : Bool :=
  if _h : j < n then
    let x := rd b (e + lo (rd2 b (tU + 2 * j)))
    if j >>> 5 == g && (x >>> (j &&& 31)) &&& 1 == 0 then false
    else if !conditions && x &&& (rd b (k + j) ^^^ 0xffffffff) != 0 then false
    else groupUniversalsOk b tU e k g conditions (j + 1) n
  else true
termination_by n.toNat - j.toNat
decreasing_by all_goals exact less _h

/-- Groups `g ≤ _ < n`. -/
def groupsOk (b : ByteArray) (t : Tables) (conditions : Bool) (g n : UInt64) : Bool :=
  if _h : g < n then
    let w := rd2 b (t.tG + 2 * g)
    if groupEdgesOk b t.tE (lo w) 0 t.nE && groupUniversalsOk b t.tU (lo w) (hi w) g conditions 0 t.nU then
      groupsOk b t conditions (g + 1) n
    else false
  else true
termination_by n.toNat - g.toNat
decreasing_by all_goals exact less _h

/-! ## Blocks -/

/-- Blocks start in increasing order: `s` is the start of block `k`. -/
def blocksOk (b : ByteArray) (tB k n s : UInt64) : Bool :=
  if _h : k < n then
    let s' := rd b (tB + 3 * (k + 1))
    if s < s' then blocksOk b tB (k + 1) n s' else false
  else true
termination_by n.toNat - k.toNat
decreasing_by all_goals exact less _h

/-! ## Scopes

A loan starts somewhere, and goes along the control flow until it is killed or gets to a location where it
does not matter. All locations that it gets to are its scope. -/

/-- The loan does not get from the end of a block into its successors `i ≤ _ < e`, except into its scope
`sc ≤ _ < se`: the locations from `s` to `z` are in there. It matters in `lv ≤ _ < le`, or everywhere if `all`. -/
def succsOk (b : ByteArray) (t : Tables) (all : Bool) (lv le sc se s z i e : UInt64) : Bool :=
  if _h : i < e then
    let k := rd b (t.tB + 3 * rd b (t.tS + i))
    if (s ≤ k && k ≤ z) || (!all && !has b t.tI k lv le) || has b t.tI k sc se then
      succsOk b t all lv le sc se s z (i + 1) e
    else false
  else true
termination_by e.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- The same for all blocks from `k` on that end before or at `z`, unless they end where the loan is
killed (`kl ≤ _ < ke`). -/
def endsOk (b : ByteArray) (t : Tables) (all : Bool) (lv le sc se kl ke s z k : UInt64) : Bool :=
  if _h : k < t.nB then
    let j := rd b (t.tB + 3 * k + 3) - 1
    if j ≤ z then
      if listed b t.tL j kl ke ||
          succsOk b t all lv le sc se s z (rd b (t.tB + 3 * k + 2)) (rd b (t.tB + 3 * k + 5)) then
        endsOk b t all lv le sc se kl ke s z (k + 1)
      else false
    else true
  else true
termination_by t.nB.toNat - k.toNat
decreasing_by all_goals exact less _h

/-- The loan does not get out of the locations from `a` to `z`, except into its scope. -/
def stays (b : ByteArray) (t : Tables) (all : Bool) (lv le sc se kl ke s a z : UInt64) : Bool :=
  let k := rd b (t.tH + a)
  if !(k < t.nB && rd b (t.tB + 3 * k) ≤ a && a < rd b (t.tB + 3 * k + 3)) then false
  else if !(endsOk b t all lv le sc se kl ke s z k) then false
  else
    -- the statement after `z`, if `z` does not end a block
    let j := rd b (t.tH + z)
    if !(j < t.nB && rd b (t.tB + 3 * j) ≤ z && z < rd b (t.tB + 3 * j + 3)) then false
    else z + 1 == rd b (t.tB + 3 * j + 3) || listed b t.tL z kl ke ||
      (!all && !has b t.tI (z + 1) lv le) || has b t.tI (z + 1) sc se

def scopeOk (b : ByteArray) (t : Tables) (all : Bool) (lv le sc se kl ke i : UInt64) : Bool :=
  if _h : i < se then
    let w := rd2 b (t.tI + 2 * i)
    if lo w ≤ hi w && stays b t all lv le sc se kl ke (lo w) (lo w) (hi w) then
      scopeOk b t all lv le sc se kl ke (i + 1)
    else false
  else true
termination_by se.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- The intervals `i ≤ _ < e` are in order, and none starts before `z`. Then `has` finds everything. -/
def inOrder (b : ByteArray) (t i e z : UInt64) : Bool :=
  if _h : i < e then
    let w := rd2 b (t + 2 * i)
    if z ≤ lo w && lo w ≤ hi w then inOrder b t (i + 1) e (hi w) else false
  else true
termination_by e.toNat - i.toNat
decreasing_by all_goals exact less _h

/-! ## Liveness -/

/-- What the outline says about a holder: it is live in the intervals `lv ≤ _ < le`, and defined at the
locations `dv ≤ _ < de`. If `some`, then it holds a value only in the intervals `fu ≤ _ < fe`, and all of it
is moved out at the locations `mv ≤ _ < me`. -/
structure Life where
  lv : UInt64
  le : UInt64
  dv : UInt64
  de : UInt64
  some : Bool
  fu : UInt64
  fe : UInt64
  mv : UInt64
  me : UInt64

/-- A holder may start to be live after location `k`: it is defined there, or it holds nothing then. -/
@[inline] def starts (b : ByteArray) (t : Tables) (h : Life) (k : UInt64) : Bool :=
  listed b t.tL k h.dv h.de || (h.some && (!has b t.tI k h.fu h.fe || listed b t.tL k h.mv h.me))

/-- From entry `i` on, the predecessors end where the variable is live or may start to be. -/
def predsOk (b : ByteArray) (t : Tables) (h : Life) (i e : UInt64) : Bool :=
  if _h : i < e then
    let p := rd b (t.tP + i)
    let k := rd b (t.tB + 3 * (p + 1)) - 1
    if has b t.tI k h.lv h.le || starts b t h k then predsOk b t h (i + 1) e else false
  else true
termination_by e.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- The blocks from `k` on that start before or at `z`. -/
def startsOk (b : ByteArray) (t : Tables) (h : Life) (z k : UInt64) : Bool :=
  if _h : k < t.nB then
    if rd b (t.tB + 3 * k) ≤ z then
      if predsOk b t h (rd b (t.tB + 3 * k + 1)) (rd b (t.tB + 3 * k + 4)) then startsOk b t h z (k + 1)
      else false
    else true
  else true
termination_by t.nB.toNat - k.toNat
decreasing_by all_goals exact less _h

/-- The intervals from `i` on are closed: control gets into them only from where `starts` says yes. -/
def liveOk (b : ByteArray) (t : Tables) (h : Life) (i : UInt64) : Bool :=
  if _h : i < h.le then
    let w := rd2 b (t.tI + 2 * i)
    let a := lo w
    let k := rd b (t.tH + a)
    let s := rd b (t.tB + 3 * k)
    if !(k < t.nB && s ≤ a && a < rd b (t.tB + 3 * k + 3)) then false
    else if !(if s == a then predsOk b t h (rd b (t.tB + 3 * k + 1)) (rd b (t.tB + 3 * k + 4))
              else starts b t h (a - 1)) then false
    else if !(startsOk b t h (hi w) (k + 1)) then false
    else liveOk b t h (i + 1)
  else true
termination_by h.le.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- The locations `i ≤ _ < e` of a list are all in the set. -/
def allIn (b : ByteArray) (t : Tables) (lv le i e : UInt64) : Bool :=
  if _h : i < e then if has b t.tI (rd b (t.tL + i)) lv le then allIn b t lv le (i + 1) e else false
  else true
termination_by e.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- A holder is live at all of the locations `i ≤ _ < e` where it holds something. -/
def usesOk (b : ByteArray) (t : Tables) (h : Life) (i e : UInt64) : Bool :=
  if _h : i < e then
    let k := rd b (t.tL + i)
    if has b t.tI k h.lv h.le || (h.some && !has b t.tI k h.fu h.fe) then usesOk b t h (i + 1) e else false
  else true
termination_by e.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- The variable gets a value at the locations `i ≤ _ < e`, and holds one until it is moved out: this is like
the scope of a loan. -/
def fullOk (b : ByteArray) (t : Tables) (h : Life) (i e : UInt64) : Bool :=
  inOrder b t.tI h.fu h.fe 0 && allIn b t h.fu h.fe i e &&
    scopeOk b t true 0 0 h.fu h.fe h.mv h.me h.fu

/-- Regions `r ≤ _ < e`: 0 if none can hold a loan or all matter everywhere, 1 if they matter wherever
`lv ≤ _ < le` say, 2 if one does not. -/
def regionsOk (b : ByteArray) (tR tI lv le r e : UInt64) (need : UInt64) : UInt64 :=
  if _h : r < e then
    let x := rd b (tR + 4 * r)
    if x &&& 3 == 1 then
      let v := rd2 b (tR + 4 * r + 2)
      if covers b tI (lo v) (hi v) lv le then regionsOk b tR tI lv le (r + 1) e 1 else 2
    else regionsOk b tR tI lv le (r + 1) e need
  else need
termination_by e.toNat - r.toNat
decreasing_by all_goals exact less _h

/-- Holders `x ≤ _ < n`. -/
def holdersOk (b : ByteArray) (t : Tables) (tX tR x n : UInt64) : Bool :=
  if _h : x < n then
    let r := rd2 b (tX + 14 * x)
    let l := rd2 b (tX + 14 * x + 2)
    let need := regionsOk b tR t.tI (lo l) (hi l) (lo r) (hi r) 0
    if need == 0 then holdersOk b t tX tR (x + 1) n
    else if need == 2 then false
    else
      let u := rd2 b (tX + 14 * x + 4)
      let d := rd2 b (tX + 14 * x + 6)
      let s := rd2 b (tX + 14 * x + 8)
      let f := rd2 b (tX + 14 * x + 10)
      let m := rd2 b (tX + 14 * x + 12)
      let h := { lv := lo l, le := hi l, dv := lo d, de := hi d
                 some := lo f != 0, fu := lo s, fe := hi s, mv := lo m, me := hi m }
      if lo u != 0 && (!h.some || fullOk b t h (lo f) (hi f)) && usesOk b t h (lo u) (hi u) &&
          liveOk b t h h.lv then holdersOk b t tX tR (x + 1) n
      else false
  else true
termination_by n.toNat - x.toNat
decreasing_by all_goals exact less _h

/-! ## Loans -/

/-- None of the locations `i ≤ _ < e` is in the scope. -/
def noneIn (b : ByteArray) (t : Tables) (sc se i e : UInt64) : Bool :=
  if _h : i < e then if has b t.tI (rd b (t.tL + i)) sc se then false else noneIn b t sc se (i + 1) e
  else true
termination_by e.toNat - i.toNat
decreasing_by all_goals exact less _h

/-- Loans `l ≤ _ < n`. -/
def loansOk (b : ByteArray) (t : Tables) (tN tR l n : UInt64) : Bool :=
  if _h : l < n then
    let w := rd2 b (tN + 8 * l)
    let x := rd b (tR + 4 * lo w)
    if x &&& 1 == 0 then false
    else
      let c := rd2 b (tN + 8 * l + 4)
      if lo c < hi c then
        let s := rd2 b (tN + 8 * l + 2)
        let k := rd2 b (tN + 8 * l + 6)
        let v := rd2 b (tR + 4 * lo w + 2)
        let all := x &&& 2 != 0
        if inOrder b t.tI (lo s) (hi s) 0 && noneIn b t (lo s) (hi s) (lo c) (hi c) &&
            (all || inOrder b t.tI (lo v) (hi v) 0) &&
            stays b t all (lo v) (hi v) (lo s) (hi s) (lo k) (hi k) (hi w + 1) (hi w) (hi w) &&
            scopeOk b t all (lo v) (hi v) (lo s) (hi s) (lo k) (hi k) (lo s) then
          loansOk b t tN tR (l + 1) n
        else false
      else loansOk b t tN tR (l + 1) n
  else true
termination_by n.toNat - l.toNat
decreasing_by all_goals exact less _h

/-! ## All together -/

/-- The function has no errors, for sure. Or, if there may be `conditions`: every error is one of those in the
sense of `Outline.Condition`. -/
def accept (c : Outline) (conditions : Bool := false) : Bool :=
  let b := c.bytes
  if b.usize.toNat = b.size then
    let t := tables b
    edgesOk b t.tE t.tR t.tI 0 t.nE && universalsOk b t.tU t.tR conditions 0 t.nU &&
      (t.nU ≤ 32 || ((t.nU - 1) >>> 5 < t.nG && groupsOk b t conditions 1 t.nG)) &&
      -- without loans there is no more to do
      (t.nN == 0 || (rd b 15 != 0 && blocksOk b t.tB 0 t.nB (rd b t.tB) &&
        holdersOk b t t.tX t.tR 0 t.nX && loansOk b t t.tN t.tR 0 t.nN))
  else false

end VP.Quick
