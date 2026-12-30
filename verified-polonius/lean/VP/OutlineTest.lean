/-
# Testing outlines

`Outline.Describes` says what has to be true of an outline that rustc makes, and nothing in Lean can
say that it is. So it is tested. From an outline and the official facts of the same function,
`describes` finds out whether the property holds. It is exact (`describes_iff`), also for corrupt
outlines, as long as every path belongs to one variable (`pathsOk`); otherwise it says no.

This is not a part of the checker, and it is not made for speed. But for outlines as rustc makes
them, no step takes quadratic time: all searches are in sorted lists of pairs.
-/
import Std.Data.HashSet
import VP.Outline
import VP.Rows

namespace VP

/-! ## Rows of facts -/

/-- Does `p` hold for every row? -/
@[inline] def Rel1.all (r : Rel1) (p : Nat → Bool) : Bool :=
  ((r.column? 4294967296).getD #[]).all p
@[inherit_doc Rel1.all, inline] def Rel2.all (r : Rel2) (p : Nat → Nat → Bool) : Bool :=
  (r.fold? 4294967296 4294967296 (fun ok x y => ok && p x y) true).getD false
@[inherit_doc Rel1.all, inline] def Rel3.all (r : Rel3) (p : Nat → Nat → Nat → Bool) : Bool :=
  (r.fold? 4294967296 4294967296 4294967296 (fun ok x y z => ok && p x y z) true).getD false

/-- `g x y` for every row `(x, y)`. -/
@[inline] def Rel2.list {α : Type} (r : Rel2) (g : Nat → Nat → α) : List α :=
  (r.fold? 4294967296 4294967296 (fun l x y => g x y :: l) []).getD []

/-- One more than the largest id in the second column. -/
def Rel2.top (r : Rel2) : Nat := (r.list fun _ y => y).foldl (fun t y => max t (y + 1)) 0

namespace OutlineTest

/-! ## Sets of pairs of words -/

/-- A pair of words as one number, so that numbers are in the order of the pairs. -/
@[inline] def pair (a b : Nat) : Nat := a * 4294967296 + b

/-- A set of pairs of words, in order. -/
structure Pairs where
  keys : Array Nat
  sorted : ∀ i j, i ≤ j → j < keys.size → rd keys i ≤ rd keys j

/-- The first index from `lo` to `hi` where the key is not less than `x`; `hi` if there is none. -/
def lower (a : Array Nat) (x lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let m := (lo + hi) / 2
    if rd a m < x then lower a x (m + 1) hi else lower a x lo m
  else lo
termination_by hi - lo

/-- Among the keys from index `i` on that are less than `y`: the right half of the first one where
`p` holds for the right half. -/
@[specialize] def findFrom (a : Array Nat) (y : Nat) (p : Nat → Bool) (i : Nat) : Option Nat :=
  if h : i < a.size then
    let k := a[i]
    if k < y then
      let b := k % 4294967296
      if p b then some b else findFrom a y p (i + 1)
    else none
  else none
termination_by a.size - i

namespace Pairs

def ofList (l : List Nat) : Pairs where
  keys := l.mergeSort.toArray
  sorted i j hij hj := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp only [decide_eq_true_eq]; omega)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
    rw [rd_eq_getElem hj, rd_eq_getElem (Nat.lt_of_le_of_lt hij hj)]
    obtain rfl | hij := Nat.eq_or_lt_of_le hij
    · exact Nat.le_refl _
    · simpa using List.pairwise_iff_getElem.1 h i j _ (by simpa using hj) hij

/-- The pairs `(a i, b i)` for `i < n`. -/
@[inline] def ofFn (n : Nat) (a b : Nat → Nat) : Pairs :=
  ofList ((List.range n).map fun i => pair (a i) (b i))

/-- The first `b` with `lo ≤ b < hi` such that `(a, b)` is in the set and `p b` holds. -/
@[inline] def find? (s : Pairs) (a lo hi : Nat) (p : Nat → Bool) : Option Nat :=
  findFrom s.keys (pair a hi) p (lower s.keys (pair a lo) 0 s.keys.size)

/-- Is there such a `b`? -/
@[inline] def any (s : Pairs) (a lo hi : Nat) (p : Nat → Bool := fun _ => true) : Bool :=
  (s.find? a lo hi p).isSome

/-- Is `(a, b)` in the set? -/
def has (s : Pairs) (a b : Nat) : Bool := b < 4294967296 && s.any a b (b + 1)

end Pairs

/-! ## Reading an outline

Past the end all words are 0. So all rows of a table from row `w.size` on are the same, and it
suffices to look at one of them, no matter how many rows there are said to be. -/

/-- The words of an outline. -/
def words (c : Outline) : Array Nat := ((Rel1.mk c.bytes).column? 4294967296).getD #[]

/-- `Outline.rows` and `Outline.cell`. -/
@[inline] def rows (w : Array Nat) (t : Nat) : Nat := rd w (2 * t + 1)
@[inherit_doc rows, inline] def cell (w : Array Nat) (t arity i j : Nat) : Nat :=
  rd w (rd w (2 * t) + arity * i + j)

/-- Does `p i` hold for `i ≤ _ < n`? -/
@[specialize] def allBetween (p : Nat → Bool) (i n : Nat) : Bool :=
  if _h : i < n then p i && allBetween p (i + 1) n else true
termination_by n - i

/-- Does `p i` hold for `a ≤ i < b`? It must not depend on `i` from `z` on. -/
@[inline] def allRows (z a b : Nat) (p : Nat → Bool) : Bool :=
  b ≤ a || allBetween p (min a z) (min b (z + 1))

/-- Where each number occurs in a table of one column. The entries from `stop` on are 0. -/
structure Places where
  stop : Nat
  set : Pairs

/-- The places in table `t`. -/
def places (w : Array Nat) (t : Nat) : Places :=
  let stop := w.size - rd w (2 * t)
  { stop, set := .ofFn (min (stop + 1) 4294967296) (fun i => cell w t 1 i 0) id }

/-- Is `x` one of the entries `a ≤ i < b`? -/
def Places.listed (s : Places) (a b x : Nat) : Bool :=
  a < b && s.set.any x (min a s.stop) (min b (s.stop + 1))

/-! ## The tests, one for each field of `Describes` -/

def edgeOk (w : Array Nat) (f : Facts) : Bool :=
  let s := Pairs.ofFn (min (rows w 0) (w.size + 1)) (cell w 0 2 · 0) (cell w 0 2 · 1)
  f.subset_base.all (fun a b _ => s.has a b) &&
    (f.nPoints == 0 || f.subset_everywhere.all fun a b => s.has a b)

def universalOk (w : Array Nat) (f : Facts) : Bool :=
  let s := Pairs.ofFn (min (rows w 2) (w.size + 1)) (cell w 2 2 · 0) id
  f.universal_region.all fun u => s.any u 0 4294967296

set_option wf.preprocess false in
/-- `s`, and all from which it can be reached. -/
def back (known : List (Nat × Nat)) (s : Std.HashSet Nat) : Std.HashSet Nat :=
  let now := known.filter fun r => s.contains r.2
  if _h : now = [] then s
  else back (known.filter fun r => !s.contains r.2) (now.foldl (fun s r => s.insert r.1) s)
termination_by known.length
decreasing_by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ _h
  have ⟨hr, hs⟩ := List.mem_filter.1 hr
  exact List.length_filter_lt_length_iff_exists.2 ⟨r, hr, by simp [hs]⟩

/-- `Outline.known`. -/
def known (w : Array Nat) (g i : Nat) : Nat :=
  if g = 0 then cell w 2 2 i 1 else rd w (cell w 11 2 g 1 + i)

def knownOk (w : Array Nat) (f : Facts) : Bool :=
  let relations := f.known_placeholder_subset.list Prod.mk
  -- past the end of table 11 all groups are the same
  (List.range (min (rows w 2) (32 * w.size + 64))).all fun j =>
    let s := back relations {cell w 2 2 j 0}
    allRows w.size 0 (rows w 2) fun i =>
      !(known w (j / 32) i).testBit (j % 32) || s.contains (cell w 2 2 i 0)

def loanOk (w : Array Nat) (f : Facts) : Bool :=
  f.loan_issued_at.all fun o l p =>
    l < rows w 3 && cell w 3 8 l 0 == o && 2 * cell w 3 8 l 1 + 1 == p

/-- Does `p` hold for the left halves of all keys? It is known to hold for `last`. -/
@[specialize] def allLeft (p : Nat → Bool) (last : Option Nat) : List Nat → Bool
  | [] => true
  | k :: ks =>
    let a := k / 4294967296
    (last == some a || p a) && allLeft p (some a) ks

/-- `Outline.Matters`. -/
def matters (w : Array Nat) (r k : Nat) : Bool :=
  (cell w 1 4 r 0).testBit 1 || !allRows w.size (cell w 1 4 r 2) (cell w 1 4 r 3) fun i =>
    !(cell w 5 2 i 0 ≤ k && k ≤ cell w 5 2 i 1)

/-- The region of no loan matters where the loan has a conflict that is not listed. If anything is listed for the
loan, it suffices to look at its scope. -/
def conflictOk (w : Array Nat) (locations : Places) (f : Facts) : Bool :=
  let isListed p l := locations.listed (cell w 3 8 l 4) (cell w 3 8 l 5) (p / 2)
  let s := Pairs.ofList ((f.loan_invalidated_at.list fun p l =>
    if isListed p l then none else some (pair l (p / 2))).filterMap id)
  f.loan_invalidated_at.all (fun p _ => p % 2 == 0) &&
    allLeft (fun l =>
      let r := cell w 3 8 l 0
      if cell w 3 8 l 4 < cell w 3 8 l 5 then
        allRows w.size (cell w 3 8 l 2) (cell w 3 8 l 3) fun i =>
          !s.any l (cell w 5 2 i 0) (cell w 5 2 i 1 + 1) (matters w r)
      else !(cell w 1 4 r 0).testBit 1 && allRows w.size (cell w 1 4 r 2) (cell w 1 4 r 3) fun i =>
        !s.any l (cell w 5 2 i 0) (cell w 5 2 i 1 + 1)) none s.keys.toList

def killOk (w : Array Nat) (f : Facts) : Bool :=
  let s := Pairs.ofList (f.loan_killed_at.list pair)
  allRows w.size 0 (rows w 3) fun l =>
    allRows w.size (cell w 3 8 l 6) (cell w 3 8 l 7) fun i => s.has l (2 * cell w 6 1 i 0 + 1)

/-- Uses and definitions of variable `v` agree with what the outline says about holder `x`. -/
def fits (w : Array Nat) (locations : Places) (uses defines : Pairs) (v x : Nat) : Bool :=
  let i := cell w 4 14 x 4
  let e := cell w 4 14 x 5
  (i == 0 || !uses.any v 0 4294967296 fun p => !locations.listed i e (p / 2)) &&
    allRows w.size (cell w 4 14 x 6) (cell w 4 14 x 7) fun i =>
      defines.has v (2 * cell w 6 1 i 0 + 1)

/-- One more than the variable that each path belongs to, or 0. -/
def owners (f : Facts) : Array Nat :=
  let roots := (f.path_is_var.list pair).foldl (fun a k => wr a (k / 4294967296) (k % 4294967296 + 1))
    (Array.replicate f.nPaths 0)
  (f.child_path.list pair).reverse.foldl
    (fun a k => wr a (k / 4294967296) (rd a (k % 4294967296))) roots

/-- Are the paths of each variable a tree with one root, as rustc makes them? -/
def pathsOk (f : Facts) (owner : Array Nat) : Bool :=
  let parents := Pairs.ofList (f.child_path.list pair)
  let roots := Pairs.ofList (f.path_is_var.list pair)
  let paths := Pairs.ofList (f.path_is_var.list fun r v => pair v r)
  (f.path_is_var.all fun r v => rd owner r == v + 1 && !parents.any r 0 4294967296 &&
      !paths.any v 0 4294967296 fun r' => r' != r) &&
    (f.child_path.all fun m r => r < m && rd owner m == rd owner r) &&
    (List.range owner.size).all fun m =>
      rd owner m == 0 || roots.has m (rd owner m - 1) || parents.any m 0 4294967296

/-- Where variables get values, and where all of a variable is moved out. -/
structure Changes where
  /-- The variables with paths. -/
  paths : Pairs
  /-- `(v, p)`: at point `p`, variable `v` or a part of it gets a value. -/
  fills : Pairs
  /-- `(v, p)`: all of it is moved out. -/
  moves : Pairs

def changes (f : Facts) (owner : Array Nat) : Changes where
  paths := .ofList (f.path_is_var.list fun r v => pair v r)
  fills := .ofList ((f.path_assigned_at_base.list fun m p =>
    if rd owner m = 0 then none else some (pair (rd owner m - 1) p)).filterMap id)
  moves :=
    let roots := Pairs.ofList (f.path_is_var.list pair)
    .ofList ((f.path_moved_at_base.list fun m p =>
      if roots.has m (rd owner m - 1) then some (pair (rd owner m - 1) p) else none).filterMap id)

/-- They agree with what the outline says about holder `x`. -/
def fillsFit (w : Array Nat) (locations : Places) (s : Changes) (v x : Nat) : Bool :=
  let i := cell w 4 14 x 10
  let e := cell w 4 14 x 11
  (i == 0 || !s.fills.any v 0 4294967296 fun p => !locations.listed i e (p / 2)) &&
    allRows w.size (cell w 4 14 x 12) (cell w 4 14 x 13) fun i =>
      let p := 2 * cell w 6 1 i 0 + 1
      (!s.paths.any v 0 4294967296 || s.moves.has v p) && !s.fills.has v p

/-- Do two holders say the same about the variable? -/
def same (w : Array Nat) (x y : Nat) : Bool :=
  [4, 5, 6, 7, 10, 11, 12, 13].all fun j => cell w 4 14 x j == cell w 4 14 y j

/-- Is there a holder that fits for each pair of a variable and a region? `last` is a variable and a holder
that is known to fit it. -/
@[specialize] def heldGo (w : Array Nat) (fits : Nat → Nat → Bool) (holders : Pairs)
    (last : Option (Nat × Nat)) : List Nat → Bool
  | [] => true
  | k :: ks =>
    let v := k / 4294967296
    let seen x := match last with
      | some (v', y) => v == v' && same w x y
      | none => false
    match holders.find? (k % 4294967296) 0 4294967296 fun x => seen x || fits v x with
    | some x => heldGo w fits holders (some (v, x)) ks
    | none => false

/-- Every region of a variable has a holder that fits. -/
@[inline] def heldOk (w : Array Nat) (regions : Rel2) (fits : Nat → Nat → Bool) : Bool :=
  let top := regions.top
  let holders := Pairs.ofList ((List.range (min (rows w 4) (w.size + 1))).flatMap fun x =>
    let r := cell w 4 14 x 0
    (List.range' r (min (cell w 4 14 x 1) top - r)).map (pair · x))
  heldGo w fits holders none (Pairs.ofList (regions.list pair)).keys.toList

def useOk (w : Array Nat) (locations : Places) (defines : Pairs) (f : Facts) : Bool :=
  let uses := Pairs.ofList (f.var_used_at.list pair)
  heldOk w f.use_of_var_derefs_origin fun v x =>
    cell w 4 14 x 10 == 0 && fits w locations uses defines v x

def dropOk (w : Array Nat) (locations : Places) (defines : Pairs) (f : Facts) : Bool :=
  let drops := Pairs.ofList (f.var_dropped_at.list pair)
  let owner := owners f
  let s := changes f owner
  pathsOk f owner && heldOk w f.drop_of_var_derefs_origin fun v x =>
    fits w locations drops defines v x && fillsFit w locations s v x

def flowOk (w : Array Nat) (f : Facts) : Bool :=
  let blocks := rows w 7 - 1
  let starts := Pairs.ofFn (min (blocks + 1) w.size) (cell w 7 3 · 0) id
  let preds := places w 8
  let succs := places w 9
  f.cfg_edge.all fun p q =>
    if p % 2 == 0 then q == p + 1
    else
      let k := p / 2 + 1
      (q == 2 * k && !starts.any k 0 4294967296) ||
      (q % 2 == 0 && starts.any k 1 4294967296 fun i => starts.any (q / 2) 0 blocks fun j =>
        preds.listed (cell w 7 3 j 1) (cell w 7 3 (j + 1) 1) (i - 1) &&
          succs.listed (cell w 7 3 (i - 1) 2) (cell w 7 3 i 2) j)

/-! ## All together -/

/-- Which fields of `Describes` hold? -/
def fields (c : Outline) (f : Facts) : List (String × Bool) :=
  let w := words c
  let locations := places w 6
  let defines := Pairs.ofList (f.var_defined_at.list pair)
  [("edge", edgeOk w f), ("universal", universalOk w f), ("known", knownOk w f),
    ("loan", loanOk w f), ("conflict", conflictOk w locations f), ("kill", killOk w f),
    ("use", rows w 3 == 0 || useOk w locations defines f),
    ("drop", rows w 3 == 0 || dropOk w locations defines f),
    ("flow", rows w 3 == 0 || flowOk w f)]

/-- Does the outline describe the function with these facts? -/
def describes (c : Outline) (f : Facts) : Bool := (fields c f).all (·.2)

end OutlineTest

/-! ## What the rows say -/

/-- Ids are read from words of 32 bits. -/
theorem Rel1.has_lt {r : Rel1} {x : Nat} : r.Has x → x < 4294967296 := by
  rintro ⟨_, _, rfl⟩; exact u32At_lt _ _
@[inherit_doc Rel1.has_lt]
theorem Rel2.has_lt {r : Rel2} {x y : Nat} : r.Has x y → x < 4294967296 ∧ y < 4294967296 := by
  rintro ⟨_, _, rfl, rfl⟩; exact ⟨u32At_lt _ _, u32At_lt _ _⟩
@[inherit_doc Rel1.has_lt]
theorem Rel3.has_lt {r : Rel3} {x y z : Nat} :
    r.Has x y z → x < 4294967296 ∧ y < 4294967296 ∧ z < 4294967296 := by
  rintro ⟨_, _, rfl, rfl, rfl⟩; exact ⟨u32At_lt _ _, u32At_lt _ _, u32At_lt _ _⟩

/-- No id is out of range, so the readers always answer. -/
theorem Rel2.fold_all {σ : Type} (r : Rel2) (step : σ → Nat → Nat → σ) (s : σ) :
    r.fold? 4294967296 4294967296 step s = some (r.toList.foldl (fun s c => step s c.1 c.2) s) := by
  match h : r.fold? 4294967296 4294967296 step s with
  | some s' => rw [(Rel2.fold?_some h).1]
  | none => obtain ⟨x, y, hr, hn⟩ := Rel2.fold?_none h; exact absurd (Rel2.has_lt hr) hn
@[inherit_doc Rel2.fold_all]
theorem Rel3.fold_all {σ : Type} (r : Rel3) (step : σ → Nat → Nat → Nat → σ) (s : σ) :
    r.fold? 4294967296 4294967296 4294967296 step s =
      some (r.toList.foldl (fun s c => step s c.1 c.2.1 c.2.2) s) := by
  match h : r.fold? 4294967296 4294967296 4294967296 step s with
  | some s' => rw [(Rel3.fold?_some h).1]
  | none => obtain ⟨x, y, z, hr, hn⟩ := Rel3.fold?_none h; exact absurd (Rel3.has_lt hr) hn

/-- A fold with `&&` is `all`. -/
theorem foldl_and {α : Type} (p : α → Bool) (l : List α) (ok : Bool) :
    l.foldl (fun ok c => ok && p c) ok = (ok && l.all p) := by
  induction l generalizing ok with
  | nil => simp
  | cons c l ih => simp [ih, Bool.and_assoc]

/-- What a fold collects that puts `g c` in front for every `c`. -/
theorem mem_foldl_cons {α β : Type} (g : α → β) (l : List α) (out : List β) (x : β) :
    x ∈ l.foldl (fun out c => g c :: out) out ↔ x ∈ out ∨ ∃ c, c ∈ l ∧ g c = x := by
  induction l generalizing out with
  | nil => simp
  | cons c l ih => simp only [List.foldl_cons, ih, List.mem_cons]; grind

/-- `all` looks at every row. -/
theorem Rel1.all_iff {r : Rel1} {p : Nat → Bool} : r.all p = true ↔ ∀ x, r.Has x → p x = true := by
  unfold Rel1.all
  match h : r.column? 4294967296 with
  | some a =>
    simp only [← (Rel1.column?_some h).1, Option.getD_some, Array.all_eq_true_iff_forall_mem]
  | none => obtain ⟨x, hr, hn⟩ := Rel1.column?_none h; exact absurd (Rel1.has_lt hr) hn
@[inherit_doc Rel1.all_iff]
theorem Rel2.all_iff {r : Rel2} {p : Nat → Nat → Bool} :
    r.all p = true ↔ ∀ x y, r.Has x y → p x y = true := by
  rw [Rel2.all, Rel2.fold_all, Option.getD_some, foldl_and (fun c : Nat × Nat => p c.1 c.2)]
  simp [List.all_eq_true, Rel2.mem_toList]
@[inherit_doc Rel1.all_iff]
theorem Rel3.all_iff {r : Rel3} {p : Nat → Nat → Nat → Bool} :
    r.all p = true ↔ ∀ x y z, r.Has x y z → p x y z = true := by
  rw [Rel3.all, Rel3.fold_all, Option.getD_some,
    foldl_and (fun c : Nat × Nat × Nat => p c.1 c.2.1 c.2.2)]
  simp [List.all_eq_true, Rel3.mem_toList]

/-- `list` has an entry for every row. -/
theorem Rel2.mem_list {α : Type} {r : Rel2} {g : Nat → Nat → α} {a : α} :
    a ∈ r.list g ↔ ∃ x y, r.Has x y ∧ g x y = a := by
  rw [Rel2.list, Rel2.fold_all, Option.getD_some, mem_foldl_cons (fun c : Nat × Nat => g c.1 c.2)]
  simp [Rel2.mem_toList]

/-- `top` is above all ids of the second column. -/
theorem Rel2.lt_top {r : Rel2} {x y : Nat} (h : r.Has x y) : y < r.top := by
  have key : ∀ (l : List Nat) (t : Nat), t ≤ l.foldl (fun t y => max t (y + 1)) t ∧
      ∀ y, y ∈ l → y < l.foldl (fun t y => max t (y + 1)) t := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro t
      have := ih (max t (z + 1))
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      rintro y (rfl | hy)
      · omega
      · exact this.2 y hy
  exact (key _ 0).2 y (Rel2.mem_list.2 ⟨x, y, h, rfl⟩)

namespace OutlineTest

/-! ## What a set of pairs answers -/

/-- `lower` finds the border between the keys below `x` and the others. -/
theorem lower_spec {a : Array Nat} {x lo hi : Nat}
    (ha : ∀ i j, i ≤ j → j < a.size → rd a i ≤ rd a j) (hh : hi ≤ a.size) :
    (∀ i, lo ≤ i → i < lower a x lo hi → rd a i < x) ∧
      ∀ i, lower a x lo hi ≤ i → i < hi → x ≤ rd a i := by
  fun_induction lower a x lo hi with
  | case1 lo hi h m hm ih =>
    refine ⟨fun i h₁ h₂ => ?_, (ih hh).2⟩
    by_cases hi' : m + 1 ≤ i
    · exact (ih hh).1 i hi' h₂
    · have := ha i m (by omega) (by omega); omega
  | case2 lo hi h m hm ih =>
    refine ⟨(ih (by omega)).1, fun i h₁ h₂ => ?_⟩
    by_cases hi' : i < m
    · exact (ih (by omega)).2 i h₁ hi'
    · have := ha m i (by omega) (by omega); omega
  | case3 lo hi h => exact ⟨fun i _ _ => by omega, fun i _ _ => by omega⟩

/-- What `findFrom` finds is there, -/
theorem findFrom_some {a : Array Nat} {y i b : Nat} {p : Nat → Bool}
    (h : findFrom a y p i = some b) :
    p b = true ∧ ∃ j, i ≤ j ∧ j < a.size ∧ rd a j < y ∧ rd a j % 4294967296 = b := by
  fun_induction findFrom a y p i with
  | case1 i hi k hk b' hp =>
    obtain rfl := Option.some.inj h
    exact ⟨hp, i, Nat.le_refl i, hi, by rwa [rd_eq_getElem hi], by rw [rd_eq_getElem hi]⟩
  | case2 i hi k hk b' hp ih =>
    obtain ⟨hb, j, hj, h⟩ := ih h; exact ⟨hb, j, by omega, h⟩
  | case3 => cases h
  | case4 => cases h

/-- and if it finds nothing, there is nothing. -/
theorem findFrom_none {a : Array Nat} {y i : Nat} {p : Nat → Bool}
    (ha : ∀ i j, i ≤ j → j < a.size → rd a i ≤ rd a j) (h : findFrom a y p i = none) :
    ∀ j, i ≤ j → j < a.size → rd a j < y → p (rd a j % 4294967296) = false := by
  fun_induction findFrom a y p i with
  | case1 => cases h
  | case2 i hi k hk b' hp ih =>
    intro j hj hs hy
    by_cases hij : i = j
    · subst hij; rw [rd_eq_getElem hi]; simpa using hp
    · exact ih h j (by omega) hs hy
  | case3 i hi k hk =>
    intro j hj hs hy
    have := ha i j hj hs
    rw [rd_eq_getElem hi] at this; omega
  | case4 i hi => intro j hj hs; omega

namespace Pairs

/-- The set `s` consists of the pairs in the relation `R`. -/
structure Is (s : Pairs) (R : Nat → Nat → Prop) : Prop where
  lt : ∀ a b, R a b → b < 4294967296
  mem : ∀ k, k ∈ s.keys ↔ ∃ a b, R a b ∧ pair a b = k

variable {s : Pairs} {R : Nat → Nat → Prop} {a b lo hi : Nat} {p : Nat → Bool}

/-- What `find?` finds is there, -/
theorem find?_some (hs : s.Is R) (hh : hi ≤ 4294967296) (h : s.find? a lo hi p = some b) :
    R a b ∧ lo ≤ b ∧ b < hi ∧ p b = true := by
  obtain ⟨hp, j, hj, hl, hy, rfl⟩ := findFrom_some h
  have hx := (lower_spec s.sorted (Nat.le_refl _)).2 j hj hl
  obtain ⟨a', b', hr, hk⟩ := (hs.mem _).1 (mem_iff_rd.2 ⟨j, hl, rfl⟩)
  have := hs.lt a' b' hr
  simp only [← hk, pair] at hx hy hp ⊢
  have hb : (a' * 4294967296 + b') % 4294967296 = b' := by omega
  rw [hb] at hp ⊢
  exact ⟨(show a' = a by omega) ▸ hr, by omega, by omega, hp⟩

/-- and if it finds nothing, there is nothing. -/
theorem find?_none (hs : s.Is R) (h : s.find? a lo hi p = none) (hr : R a b) (hl : lo ≤ b)
    (hb : b < hi) : p b = false := by
  obtain ⟨j, hj, hk⟩ := mem_iff_rd.1 ((hs.mem _).2 ⟨a, b, hr, rfl⟩)
  have hlt := hs.lt a b hr
  simp only [pair] at hk
  have hx : lower s.keys (pair a lo) 0 s.keys.size ≤ j := by
    refine Nat.le_of_not_lt fun hx => ?_
    have := (lower_spec s.sorted (Nat.le_refl _)).1 j (Nat.zero_le j) hx
    simp only [pair] at this; omega
  have := findFrom_none s.sorted h j hx hj (by simp only [pair]; omega)
  rwa [show rd s.keys j % 4294967296 = b by omega] at this

/-- `any` is exact. -/
theorem any_iff (hs : s.Is R) (hh : hi ≤ 4294967296) :
    s.any a lo hi p = true ↔ ∃ b, R a b ∧ lo ≤ b ∧ b < hi ∧ p b = true := by
  unfold any
  match h : s.find? a lo hi p with
  | some b => simpa using ⟨b, find?_some hs hh h⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨b, hr, hl, hb, hp⟩
    simp [find?_none hs h hr hl hb] at hp

/-- `has` is exact. -/
theorem has_iff (hs : s.Is R) : s.has a b = true ↔ R a b := by
  simp only [has, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hb, h⟩
    obtain ⟨b', hr, h₁, h₂, _⟩ := (any_iff hs (by omega)).1 h
    exact (show b' = b by omega) ▸ hr
  · intro hr
    have := hs.lt a b hr
    exact ⟨this, (any_iff hs (by omega)).2 ⟨b, hr, by omega, by omega, rfl⟩⟩

/-- A set made from a list has what the list has. -/
theorem is_ofList {l : List Nat} (hlt : ∀ a b, R a b → b < 4294967296)
    (hl : ∀ k, k ∈ l ↔ ∃ a b, R a b ∧ pair a b = k) : (ofList l).Is R :=
  ⟨hlt, fun k => by simp [ofList, hl]⟩

/-- What a set made by `ofFn` consists of. -/
theorem is_ofFn {n : Nat} {x y : Nat → Nat} (h : ∀ i, i < n → y i < 4294967296) :
    (ofFn n x y).Is fun a b => ∃ i, i < n ∧ x i = a ∧ y i = b :=
  is_ofList (by rintro _ _ ⟨i, hi, _, rfl⟩; exact h i hi) fun k => by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, _, ⟨i, hi, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, ⟨i, hi, rfl, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩

/-- The set of the rows of a table. -/
theorem is_rel2 (r : Rel2) : (ofList (r.list pair)).Is r.Has :=
  is_ofList (fun _ _ h => (Rel2.has_lt h).2) fun k => by simp [Rel2.mem_list]

end Pairs

/-! ## What the outline says -/

variable {c : Outline} {f : Facts}

/-- `words` has the words of the outline, and 0 past the end like `Outline.word`. -/
theorem rd_words (c : Outline) (i : Nat) : rd (words c) i = c.word i := by
  unfold words Outline.word
  match h : (Rel1.mk c.bytes).column? 4294967296 with
  | none => obtain ⟨x, hr, hn⟩ := Rel1.column?_none h; exact absurd (Rel1.has_lt hr) hn
  | some a =>
    obtain ⟨rfl, -⟩ := Rel1.of_some (answer_of_fold ((Rel1.column?_eq _).symm.trans h))
    simp only [Option.getD_some, Rel1.toList, Rel1.rows]
    split
    · next hi =>
      rw [rd_eq_getElem (by simp; omega)]; simp
    · next hi => exact rd_of_ge (by simp; omega)

/-- Words have 32 bits. -/
theorem word_lt (c : Outline) (i : Nat) : c.word i < 4294967296 := by
  unfold Outline.word; split
  · exact u32At_lt _ _
  · decide

theorem rows_words (t : Nat) : rows (words c) t = c.rows t := rd_words c _
theorem cell_words (t arity i j : Nat) : cell (words c) t arity i j = c.cell t arity i j := by
  simp only [cell, rd_words]; rfl

theorem word_end {i : Nat} (h : (words c).size ≤ i) : c.word i = 0 := by
  rw [← rd_words, rd_of_ge h]

/-- From row `(words c).size` on, all rows are 0. -/
theorem cell_end {t arity i j : Nat} (ha : 0 < arity) (h : (words c).size ≤ i) :
    c.cell t arity i j = 0 := by
  have := Nat.le_mul_of_pos_left i ha
  exact word_end (by omega)

/-- `allBetween` is exact. -/
theorem allBetween_iff {p : Nat → Bool} {i n : Nat} :
    allBetween p i n = true ↔ ∀ k, i ≤ k → k < n → p k = true := by
  fun_induction allBetween p i n with
  | case1 i h ih =>
    rw [Bool.and_eq_true, ih]
    refine ⟨fun ⟨h₁, h₂⟩ k hk hn => ?_,
      fun h' => ⟨h' i (Nat.le_refl i) h, fun k hk => h' k (by omega)⟩⟩
    obtain rfl | hk := Nat.eq_or_lt_of_le hk
    · exact h₁
    · exact h₂ k hk hn
  | case2 i h => exact ⟨fun _ k _ _ => by omega, fun _ => rfl⟩

/-- `allRows` is exact if nothing changes from row `z` on. -/
theorem allRows_iff {z a b : Nat} {p : Nat → Bool} (hp : ∀ i, z ≤ i → p i = p z) :
    allRows z a b p = true ↔ ∀ i, a ≤ i → i < b → p i = true := by
  simp only [allRows, Bool.or_eq_true, decide_eq_true_eq, allBetween_iff]
  constructor
  · rintro (h | h) i hi hb
    · omega
    · by_cases hz : z ≤ i
      · rw [hp i hz]; exact h z (by omega) (by omega)
      · exact h i (by omega) (by omega)
  · intro h
    by_cases hab : b ≤ a
    · exact .inl hab
    · refine .inr fun i hi hb => ?_
      by_cases hz : i < z
      · exact h i (by omega) (by omega)
      · have := h (max a z) (by omega) (by omega)
        rw [hp _ (by omega)] at this
        rwa [show i = z by omega]

/-- `listed` is exact, for a table of one column. -/
theorem listed_iff {t a b x : Nat} (hb : b ≤ 4294967296) :
    (places (words c) t).listed a b x = true ↔ ∃ i, a ≤ i ∧ i < b ∧ c.cell t 1 i 0 = x := by
  have hs : ∀ i, (words c).size - c.start t ≤ i → c.cell t 1 i 0 = 0 :=
    fun i hi => word_end (by omega)
  have hw : rd (words c) (2 * t) = c.start t := rd_words c _
  simp only [Places.listed, places, Bool.and_eq_true, decide_eq_true_eq, cell_words, hw]
  generalize (words c).size - c.start t = z at hs
  rw [Pairs.any_iff (Pairs.is_ofFn fun i hi => by simp only [id]; omega) (by omega)]
  simp only [id]
  constructor
  · rintro ⟨hab, k, ⟨i, hi, hv, rfl⟩, h₁, h₂, _⟩
    by_cases hz : i < z
    · exact ⟨i, by omega, by omega, hv⟩
    · exact ⟨max a z, by omega, by omega, by rw [hs _ (by omega), ← hv, hs _ (by omega)]⟩
  · rintro ⟨i, ha, hi, hv⟩
    refine ⟨by omega, min i z, ⟨min i z, by omega, ?_, rfl⟩, by omega, by omega, trivial⟩
    by_cases hz : i ≤ z
    · rwa [Nat.min_eq_left hz]
    · rw [← hv, hs _ (by omega), hs _ (by omega)]

/-- The entries of the list of locations. -/
theorem listed_locations {a b x : Nat} (hb : b ≤ 4294967296) :
    (places (words c) 6).listed a b x = true ↔ c.Listed a b x := listed_iff hb

/-- The first rows are enough. -/
theorem exists_row {n z : Nat} {P : Nat → Prop} (hP : ∀ i, z ≤ i → (P i ↔ P z)) :
    (∃ i, i < min n (z + 1) ∧ P i) ↔ ∃ i, i < n ∧ P i := by
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h⟩
    by_cases hz : i ≤ z
    · exact ⟨i, by omega, h⟩
    · exact ⟨z, by omega, (hP i (by omega)).1 h⟩

/-! ## The fields -/

theorem edgeOk_iff : edgeOk (words c) f = true ↔
    ∀ a b p, Spec.SubsetBase f a b p → ∃ i, i < c.edges ∧ c.edgeFrom i = a ∧ c.edgeTo i = b := by
  have hs := Pairs.is_ofFn (n := min (c.rows 0) ((words c).size + 1)) (x := (c.cell 0 2 · 0))
    (y := (c.cell 0 2 · 1)) fun i _ => word_lt c _
  have hr : ∀ a b, (∃ i, i < min (c.rows 0) ((words c).size + 1) ∧ c.cell 0 2 i 0 = a ∧
      c.cell 0 2 i 1 = b) ↔ ∃ i, i < c.edges ∧ c.edgeFrom i = a ∧ c.edgeTo i = b := fun a b =>
    exists_row fun i hi => by
      simp only [cell_end Nat.zero_lt_two hi, cell_end Nat.zero_lt_two (Nat.le_refl _)]
  simp only [edgeOk, rows_words, cell_words, Bool.and_eq_true, Bool.or_eq_true, Rel3.all_iff,
    Rel2.all_iff, Pairs.has_iff hs, hr, beq_iff_eq, Spec.SubsetBase]
  constructor
  · rintro ⟨h₁, h₂⟩ a b p (h | ⟨h, hp⟩)
    · exact h₁ a b p h
    · exact h₂.elim (fun h0 => by omega) fun h₂ => h₂ a b h
  · intro h
    refine ⟨fun a b p hr => h a b p (.inl hr), ?_⟩
    by_cases h0 : f.nPoints = 0
    · exact .inl h0
    · exact .inr fun a b hr => h a b 0 (.inr ⟨hr, by omega⟩)

theorem universalOk_iff : universalOk (words c) f = true ↔
    ∀ u, f.universal_region.Has u → ∃ j, j < c.universals ∧ c.universal j = u := by
  have hn := word_lt c (2 * 2 + 1)
  have hs := Pairs.is_ofFn (n := min (c.rows 2) ((words c).size + 1)) (x := (c.cell 2 2 · 0))
    (y := id) fun i hi => by simp only [id, Outline.rows] at *; omega
  simp only [universalOk, rows_words, cell_words, Rel1.all_iff, Pairs.any_iff hs (Nat.le_refl _)]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  rw [show (∃ j, j < c.universals ∧ c.universal j = u) ↔
    ∃ j, j < min (c.rows 2) ((words c).size + 1) ∧ c.cell 2 2 j 0 = u from
    (exists_row (P := fun j => c.cell 2 2 j 0 = u) fun i hi => by
      simp only [cell_end Nat.zero_lt_two hi, cell_end Nat.zero_lt_two (Nat.le_refl _)]).symm]
  constructor
  · rintro ⟨b, ⟨i, hi, hv, rfl⟩, _⟩; exact ⟨i, hi, hv⟩
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, ⟨i, hi, hv, rfl⟩, by omega, by simp only [Outline.rows] at hi; omega, trivial⟩

/-! ### Known relations -/

/-- Known relations can be continued on the left, too. -/
theorem known_head {a b d : Nat} (h : f.known_placeholder_subset.Has a b)
    (hk : Spec.KnownPlaceholderSubset f b d) : Spec.KnownPlaceholderSubset f a d := by
  induction hk with
  | base h' => exact .step (.base h) h'
  | step _ h' ih => exact .step ih h'

/-- What a fold inserts into a set. -/
theorem mem_foldl_insert (l : List (Nat × Nat)) (s : Std.HashSet Nat) (x : Nat) :
    x ∈ l.foldl (fun s r => s.insert r.1) s ↔ x ∈ s ∨ ∃ r, r ∈ l ∧ r.1 = x := by
  induction l generalizing s with
  | nil => simp
  | cons r l ih => simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, List.mem_cons]; grind

/-- `back` adds only what has to be there. -/
theorem back_sound {P : Nat → Prop} {known : List (Nat × Nat)} {s : Std.HashSet Nat}
    (hk : ∀ r, r ∈ known → P r.2 → P r.1) (hs : ∀ x, x ∈ s → P x) :
    ∀ x, x ∈ back known s → P x := by
  fun_induction back known s with
  | case1 known s now h => exact hs
  | case2 known s now h ih =>
    refine ih (fun r hr => hk r (List.mem_filter.1 hr).1) fun x hx => ?_
    obtain hx | ⟨r, hr, rfl⟩ := (mem_foldl_insert _ _ _).1 hx
    · exact hs x hx
    · have ⟨hr, h⟩ := List.mem_filter.1 hr
      exact hk r hr (hs _ (Std.HashSet.contains_iff_mem.1 h))

/-- `back` leaves nothing out. -/
theorem back_closed (known : List (Nat × Nat)) (s : Std.HashSet Nat) :
    (∀ x, x ∈ s → x ∈ back known s) ∧
      ∀ r, r ∈ known → r.2 ∈ back known s → r.1 ∈ back known s := by
  fun_induction back known s with
  | case1 known s now h =>
    refine ⟨fun x hx => hx, fun r hr hs => ?_⟩
    have : r ∈ now := List.mem_filter.2 ⟨hr, Std.HashSet.contains_iff_mem.2 hs⟩
    simp [h] at this
  | case2 known s now h ih =>
    refine ⟨fun x hx => ih.1 x ((mem_foldl_insert _ _ _).2 (.inl hx)), fun r hr hs => ?_⟩
    by_cases hc : s.contains r.2 = true
    · exact ih.1 _ ((mem_foldl_insert _ _ _).2 (.inr ⟨r, List.mem_filter.2 ⟨hr, hc⟩, rfl⟩))
    · exact ih.2 r (List.mem_filter.2 ⟨hr, by simp [hc]⟩) hs

/-- `back` finds what is known to outlive `u`, and `u`. -/
theorem mem_back {x u : Nat} : x ∈ back (f.known_placeholder_subset.list Prod.mk) {u} ↔
    x = u ∨ Spec.KnownPlaceholderSubset f x u := by
  constructor
  · refine back_sound (P := fun x => x = u ∨ Spec.KnownPlaceholderSubset f x u) ?_ ?_ x
    · rintro ⟨a, b⟩ hr h
      obtain ⟨_, _, hr, he⟩ := Rel2.mem_list.1 hr
      cases he
      obtain rfl | h := h
      · exact .inr (.base hr)
      · exact .inr (known_head hr h)
    · intro x hx; exact .inl (Eq.symm (by simpa using hx))
  · have ⟨h₁, h₂⟩ := back_closed (f.known_placeholder_subset.list Prod.mk) {u}
    generalize back _ _ = t at h₁ h₂ ⊢
    have hu : u ∈ t := h₁ u (by simp)
    have h₂ {a b : Nat} (h : f.known_placeholder_subset.Has a b) : b ∈ t → a ∈ t :=
      h₂ (a, b) (Rel2.mem_list.2 ⟨a, b, h, rfl⟩)
    rintro (rfl | h)
    · exact hu
    · clear h₁
      induction h with
      | base h => exact h₂ h hu
      | step _ h ih => exact ih (h₂ h hu)

theorem known_words (g i : Nat) : known (words c) g i = c.known g i := by
  simp only [known, cell_words, rd_words]; rfl

theorem known_row {g i : Nat} (h : (words c).size ≤ i) : c.known g i = 0 := by
  unfold Outline.known; split
  · exact cell_end Nat.zero_lt_two h
  · exact word_end (by omega)

theorem known_group {g g' : Nat} (h : (words c).size < g) (h' : (words c).size < g') (i : Nat) :
    c.known g i = c.known g' i := by
  simp only [Outline.known, Outline.knownAt, if_neg (Nat.ne_zero_of_lt h),
    if_neg (Nat.ne_zero_of_lt h'), cell_end Nat.zero_lt_two (Nat.le_of_lt h),
    cell_end Nat.zero_lt_two (Nat.le_of_lt h')]

theorem knownOk_iff : knownOk (words c) f = true ↔ ∀ i j, i < c.universals → j < c.universals →
    c.Known i j → c.universal i = c.universal j ∨
      Spec.KnownPlaceholderSubset f (c.universal i) (c.universal j) := by
  simp only [knownOk, rows_words, cell_words, known_words, List.all_eq_true, List.mem_range]
  have hz : ∀ j (s : Std.HashSet Nat) i, (words c).size ≤ i →
      (!(c.known (j / 32) i).testBit (j % 32) || s.contains (c.cell 2 2 i 0)) =
        (!(c.known (j / 32) (words c).size).testBit (j % 32) ||
          s.contains (c.cell 2 2 (words c).size 0)) := by
    intro j s i hi
    simp only [known_row hi, known_row (Nat.le_refl (words c).size), cell_end Nat.zero_lt_two hi,
      cell_end Nat.zero_lt_two (Nat.le_refl (words c).size)]
  simp only [allRows_iff (hz _ _), Bool.or_eq_true, Bool.not_eq_true', Std.HashSet.contains_iff_mem,
    mem_back]
  constructor
  · intro h i j hi hj hb
    have h {j : Nat} (hj : j < c.universals) (hm : j < 32 * (words c).size + 64) (hb : c.Known i j) :=
      (h j (Nat.lt_min.2 ⟨hj, hm⟩) i (Nat.zero_le i) hi).resolve_left fun h => by
        simp only [Outline.Known] at hb; simp [hb] at h
    by_cases hm : j < 32 * (words c).size + 64
    · exact h hj hm hb
    · -- row `j` is the same as this one
      let j' := 32 * ((words c).size + 1) + j % 32
      have hb : c.Known i j' := by
        have e : j' % 32 = j % 32 := by omega
        rwa [Outline.Known, e, known_group (g' := j / 32) (by omega) (by omega)]
      have h := h (j := j') (by omega) (by omega) hb
      simpa only [Outline.universal, cell_end Nat.zero_lt_two (show (words c).size ≤ j' by omega),
        cell_end Nat.zero_lt_two (show (words c).size ≤ j by omega)] using h
  · intro h j hj i _ hi
    by_cases hb : (c.known (j / 32) i).testBit (j % 32) = true
    · exact .inr (h i j hi (Nat.lt_min.1 hj).1 hb)
    · exact .inl (by simpa using hb)

/-! ### Loans -/

theorem loanOk_iff : loanOk (words c) f = true ↔ ∀ o l p, f.loan_issued_at.Has o l p →
    l < c.loans ∧ c.loanRegion l = o ∧ 2 * c.loanAt l + 1 = p := by
  simp only [loanOk, rows_words, cell_words, Rel3.all_iff, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc]
  rfl

/-- `q` holds for everything that is listed. -/
theorem allRows_locations {a b : Nat} (q : Nat → Bool) :
    allRows (words c).size a b (fun i => q (c.cell 6 1 i 0)) = true ↔
      ∀ k, c.Listed a b k → q k = true := by
  rw [allRows_iff fun i hi => by
    rw [cell_end Nat.zero_lt_one hi, cell_end Nat.zero_lt_one (Nat.le_refl _)]]
  exact ⟨fun h k ⟨i, h₁, h₂, hk⟩ => hk ▸ h i h₁ h₂, fun h i h₁ h₂ => h _ ⟨i, h₁, h₂, rfl⟩⟩

theorem killOk_iff : killOk (words c) f = true ↔ ∀ l k, l < c.loans →
    c.Listed (c.killFrom l) (c.killTo l) k → f.loan_killed_at.Has l (2 * k + 1) := by
  simp only [killOk, rows_words, cell_words]
  have h (l : Nat) := allRows_locations (c := c) (a := c.killFrom l) (b := c.killTo l) fun k =>
    (Pairs.ofList (f.loan_killed_at.list pair)).has l (2 * k + 1)
  simp only [Pairs.has_iff (Pairs.is_rel2 _)] at h
  rw [allRows_iff fun l hl => ?_]
  · exact ⟨fun h' l k hl => (h l).1 (h' l (Nat.zero_le l) hl) k,
      fun h' l _ hl => (h l).2 fun k => h' l k hl⟩
  · have h8 : ∀ {i j}, (words c).size ≤ i → c.cell 3 8 i j = 0 := cell_end (by decide)
    simp only [h8 hl, h8 (Nat.le_refl _)]; simp [allRows]

/-- `allLeft` is exact if `p` holds for `last`. -/
theorem allLeft_go {p : Nat → Bool} {last : Option Nat} {ks : List Nat}
    (hl : ∀ a, last = some a → p a = true) :
    allLeft p last ks = true ↔ ∀ k, k ∈ ks → p (k / 4294967296) = true := by
  induction ks generalizing last with
  | nil => simp [allLeft]
  | cons k ks ih =>
    simp only [allLeft, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.forall_mem_cons]
    have h : last = some (k / 4294967296) ∨ p (k / 4294967296) = true ↔ p (k / 4294967296) = true :=
      ⟨fun h => h.elim (hl _) id, .inr⟩
    rw [h]
    exact and_congr_right fun h => ih fun a ha => Option.some.inj ha ▸ h

/-- The same for all pairs of a set. -/
theorem allLeft_iff {s : Pairs} {R : Nat → Nat → Prop} (hs : s.Is R) {p : Nat → Bool} :
    allLeft p none s.keys.toList = true ↔ ∀ a b, R a b → p a = true := by
  have hd : ∀ a b, R a b → pair a b / 4294967296 = a := fun a b h => by
    have := hs.lt a b h; simp only [pair]; omega
  simp only [allLeft_go (last := none) (by simp), Array.mem_toList_iff, hs.mem]
  constructor
  · intro h a b hr; exact hd a b hr ▸ h _ ⟨a, b, hr, rfl⟩
  · rintro h _ ⟨a, b, hr, rfl⟩; exact (hd a b hr).symm ▸ h a b hr

/-- What `conflictOk` finds out about a loan with a conflict that is not listed. -/
theorem unmattering {s : Pairs} {R : Nat → Nat → Prop} (hs : s.Is R) {l r : Nat} (hl : ∃ k, R l k) :
    (!(c.flags r).testBit 1 && allRows (words c).size (c.spanFrom r) (c.spanTo r) fun i =>
      !s.any l (c.first i) (c.last i + 1)) = true ↔ ∀ k, R l k → ¬ c.Matters r k := by
  have h5 : ∀ {i j}, (words c).size ≤ i → c.cell 5 2 i j = 0 := cell_end Nat.zero_lt_two
  rw [Bool.and_eq_true, allRows_iff fun i hi => by
    simp only [Outline.first, Outline.last, h5 hi, h5 (Nat.le_refl _)]]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, Outline.Matters, Outline.In]
  constructor
  · rintro ⟨h₁, h₂⟩ k hk (h | ⟨i, hi, hi', hl, hl'⟩)
    · exact h₁ h
    · exact h₂ i hi hi' ((Pairs.any_iff hs (word_lt c _)).2 ⟨k, hk, hl, Nat.lt_succ_of_le hl', rfl⟩)
  · intro h
    refine ⟨fun hb => ?_, fun i hi hi' hs' => ?_⟩
    · obtain ⟨k, hk⟩ := hl; exact h k hk (.inl hb)
    · obtain ⟨k, hk, h₁, h₂, _⟩ := (Pairs.any_iff hs (word_lt c _)).1 hs'
      exact h k hk (.inr ⟨i, hi, hi', h₁, Nat.le_of_lt_succ h₂⟩)

theorem matters_iff {r k : Nat} : matters (words c) r k = true ↔ c.Matters r k := by
  have h5 : ∀ {i j}, (words c).size ≤ i → c.cell 5 2 i j = 0 := cell_end Nat.zero_lt_two
  have h : allRows (words c).size (c.spanFrom r) (c.spanTo r) (fun i =>
      !(c.cell 5 2 i 0 ≤ k && k ≤ c.cell 5 2 i 1)) = true ↔ ¬ c.In (c.spanFrom r) (c.spanTo r) k := by
    rw [allRows_iff fun i hi => by simp only [h5 hi, h5 (Nat.le_refl _)]]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h ⟨i, hi, hi', hk⟩ => h i hi hi' hk, fun h i hi hi' hk => h ⟨i, hi, hi', hk⟩⟩
  simp only [matters, cell_words, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  exact or_congr_right ((not_congr h).trans Classical.not_not)

/-- The same if something is listed for the loan. -/
theorem unmattering_in {s : Pairs} {R : Nat → Nat → Prop} (hs : s.Is R) {l r a b : Nat} :
    (allRows (words c).size a b fun i =>
      !s.any l (c.first i) (c.last i + 1) (matters (words c) r)) = true ↔
      ∀ k, R l k → c.Matters r k → ¬ c.In a b k := by
  have h5 : ∀ {i j}, (words c).size ≤ i → c.cell 5 2 i j = 0 := cell_end Nat.zero_lt_two
  rw [allRows_iff fun i hi => by simp only [Outline.first, Outline.last, h5 hi, h5 (Nat.le_refl _)]]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, Outline.In]
  constructor
  · rintro h k hk hm ⟨i, hi, hi', hl, hl'⟩
    exact h i hi hi' ((Pairs.any_iff hs (word_lt c _)).2
      ⟨k, hk, hl, Nat.lt_succ_of_le hl', matters_iff.2 hm⟩)
  · intro h i hi hi' hs'
    obtain ⟨k, hk, h₁, h₂, hm⟩ := (Pairs.any_iff hs (word_lt c _)).1 hs'
    exact h k hk (matters_iff.1 hm) ⟨i, hi, hi', h₁, Nat.le_of_lt_succ h₂⟩

theorem conflictOk_iff : conflictOk (words c) (places (words c) 6) f = true ↔
    ∀ p l, f.loan_invalidated_at.Has p l → ∃ k, p = 2 * k ∧
      (c.Listed (c.conflictFrom l) (c.conflictTo l) k ∨ ¬ c.Matters (c.loanRegion l) k ∨
        c.conflictFrom l < c.conflictTo l ∧ ¬ c.In (c.scopeFrom l) (c.scopeTo l) k) := by
  have hL : ∀ l k, (places (words c) 6).listed (c.cell 3 8 l 4) (c.cell 3 8 l 5) k = true ↔
      c.Listed (c.conflictFrom l) (c.conflictTo l) k :=
    fun l k => listed_locations (Nat.le_of_lt (word_lt c _))
  simp only [conflictOk, cell_words, Bool.and_eq_true, Rel2.all_iff, beq_iff_eq]
  generalize hs : Pairs.ofList _ = s
  have hs : s.Is fun l k => ∃ p, f.loan_invalidated_at.Has p l ∧
      ¬ c.Listed (c.conflictFrom l) (c.conflictTo l) k ∧ p / 2 = k := by
    subst hs
    refine Pairs.is_ofList ?_ fun k => ?_
    · rintro l _ ⟨p, hr, _, rfl⟩; have := (Rel2.has_lt hr).1; omega
    · simp only [List.mem_filterMap, Rel2.mem_list, id]
      constructor
      · rintro ⟨_, ⟨p, l, hr, rfl⟩, h⟩
        split at h
        · cases h
        · next hn => exact ⟨l, p / 2, ⟨p, hr, by rwa [hL] at hn, rfl⟩, Option.some.inj h⟩
      · rintro ⟨l, _, ⟨p, hr, hn, rfl⟩, rfl⟩
        exact ⟨_, ⟨p, l, hr, rfl⟩, by rw [if_neg (by rwa [hL])]⟩
  rw [allLeft_iff hs]
  constructor
  · rintro ⟨he, h⟩ p l hr
    refine ⟨p / 2, by have := he p l hr; omega, ?_⟩
    by_cases hl : c.Listed (c.conflictFrom l) (c.conflictTo l) (p / 2)
    · exact .inl hl
    · have hk : ∃ q, f.loan_invalidated_at.Has q l ∧
          ¬ c.Listed (c.conflictFrom l) (c.conflictTo l) (p / 2) ∧ q / 2 = p / 2 := ⟨p, hr, hl, rfl⟩
      have h := h l _ hk
      split at h
      · next hc =>
        by_cases hm : c.Matters (c.loanRegion l) (p / 2)
        · exact .inr (.inr ⟨hc, (unmattering_in hs).1 h _ hk hm⟩)
        · exact .inr (.inl hm)
      · exact .inr (.inl ((unmattering hs ⟨_, hk⟩).1 h _ hk))
  · intro h
    refine ⟨fun p l hr => by obtain ⟨k, rfl, _⟩ := h p l hr; omega, fun l k hk => ?_⟩
    have h : ∀ k, (∃ p, f.loan_invalidated_at.Has p l ∧
        ¬ c.Listed (c.conflictFrom l) (c.conflictTo l) k ∧ p / 2 = k) →
        ¬ c.Matters (c.loanRegion l) k ∨
          c.conflictFrom l < c.conflictTo l ∧ ¬ c.In (c.scopeFrom l) (c.scopeTo l) k := by
      rintro k ⟨p, hr, hl, hk⟩
      obtain ⟨k', rfl, h⟩ := h p l hr
      obtain rfl : k' = k := by omega
      exact h.resolve_left hl
    split
    · exact (unmattering_in hs).2 fun k hk hm => ((h k hk).resolve_left fun h => h hm).2
    · next hc =>
      exact (unmattering hs ⟨k, hk⟩).2 fun k hk => (h k hk).resolve_right fun h => hc h.1

/-! ### Paths -/

/-- What `pathsOk` finds out: the paths of a variable are a tree, and `owner` knows which one. -/
structure Trees (f : Facts) (owner : Array Nat) : Prop where
  root : ∀ r v, f.path_is_var.Has r v → rd owner r = v + 1 ∧ (∀ m, ¬ f.child_path.Has r m) ∧
    ∀ r', f.path_is_var.Has r' v → r' = r
  child : ∀ m r, f.child_path.Has m r → r < m ∧ rd owner m = rd owner r
  owned : ∀ m v, rd owner m = v + 1 → f.path_is_var.Has m v ∨ ∃ r, f.child_path.Has m r

/-- The rows of `path_is_var`, the variable first. -/
theorem is_paths (f : Facts) : (Pairs.ofList (f.path_is_var.list fun r v => pair v r)).Is
    fun v r => f.path_is_var.Has r v :=
  Pairs.is_ofList (fun _ _ h => (Rel2.has_lt h).1) fun k => by
    rw [Rel2.mem_list]
    exact ⟨fun ⟨r, v, h, e⟩ => ⟨v, r, h, e⟩, fun ⟨v, r, h, e⟩ => ⟨r, v, h, e⟩⟩

theorem trees_of_pathsOk {owner : Array Nat} (h : pathsOk f owner = true) : Trees f owner := by
  simp only [pathsOk, Bool.and_eq_true, Rel2.all_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    Pairs.any_iff (Pairs.is_rel2 _) (Nat.le_refl _), Pairs.any_iff (is_paths f) (Nat.le_refl _),
    Pairs.has_iff (Pairs.is_rel2 _)] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨fun r v hr => ?_, h₂, fun m v hm => ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h₁ r v hr
    refine ⟨h₁, fun m hm => h₂ ⟨m, hm, Nat.zero_le _, (Rel2.has_lt hm).2, trivial⟩, fun r' h => ?_⟩
    exact Decidable.byContradiction fun hn =>
      h₃ ⟨r', h, Nat.zero_le _, (Rel2.has_lt h).1, bne_iff_ne.2 hn⟩
  · have hs : m < owner.size := Nat.lt_of_not_le fun h => by rw [rd_of_ge h] at hm; cases hm
    obtain (h | h) | ⟨r, h, -⟩ := h₃ m hs
    · omega
    · rw [hm] at h; exact .inl h
    · exact .inr ⟨r, h⟩

/-- A variable with a path has a root. -/
theorem root_of_begins {m v : Nat} (h : Spec.PathBeginsWithVar f m v) :
    ∃ r, f.path_is_var.Has r v := by
  induction h with
  | base h => exact ⟨_, h⟩
  | child _ _ ih => exact ih

namespace Trees
variable {owner : Array Nat} {m r v p : Nat} (t : Trees f owner)
include t

theorem ancestor (h : Spec.AncestorPath f r m) :
    rd owner r = rd owner m ∧ ∃ r', f.child_path.Has m r' := by
  induction h with
  | base h => exact ⟨(t.child _ _ h).2.symm, _, h⟩
  | step _ h ih => exact ⟨(t.child _ _ h).2.symm.trans ih.1, ih.2⟩

theorem begins_iff : Spec.PathBeginsWithVar f m v ↔ rd owner m = v + 1 := by
  constructor
  · intro h
    induction h with
    | base h => exact (t.root _ _ h).1
    | child _ h ih => exact (t.ancestor h).1 ▸ ih
  · intro h
    induction m using Nat.strongRecOn with
    | ind m ih =>
      obtain h' | ⟨r, hr⟩ := t.owned m v h
      · exact .base h'
      · have := t.child m r hr
        exact .child (ih r this.1 (this.2 ▸ h)) (.base hr)

/-- Some path of a variable is assigned iff there is a fact that says so about one of them. -/
theorem filled_iff : (∃ m, Spec.PathBeginsWithVar f m v ∧ Spec.PathAssignedAt f m p) ↔
    ∃ m, f.path_assigned_at_base.Has m p ∧ rd owner m = v + 1 := by
  constructor
  · rintro ⟨m, hm, h⟩
    rw [t.begins_iff] at hm
    induction h with
    | base h => exact ⟨_, h, hm⟩
    | child _ ha ih => exact ih ((t.ancestor ha).1.trans hm)
  · rintro ⟨m, h, hm⟩; exact ⟨m, t.begins_iff.2 hm, .base h⟩

/-- All paths of a variable are moved iff there is a fact that says so about the root. -/
theorem moved_iff (hr : f.path_is_var.Has r v) :
    (∀ m, Spec.PathBeginsWithVar f m v → Spec.PathMovedAt f m p) ↔ f.path_moved_at_base.Has r p := by
  constructor
  · intro h
    cases h r (.base hr) with
    | base h => exact h
    | child _ h => obtain ⟨r', h'⟩ := (t.ancestor h).2; exact absurd h' ((t.root _ _ hr).2.1 r')
  · intro h m hm
    induction hm with
    | base h' => exact (t.root _ _ hr).2.2 _ h' ▸ .base h
    | child _ ha ih => exact .child (ih hr) ha

theorem is_fills : (changes f owner).fills.Is
    fun v p => ∃ m, f.path_assigned_at_base.Has m p ∧ rd owner m = v + 1 := by
  have _ := t
  refine Pairs.is_ofList (fun v p ⟨m, h, _⟩ => (Rel2.has_lt h).2) fun k => ?_
  simp only [List.mem_filterMap, Rel2.mem_list, id]
  constructor
  · rintro ⟨_, ⟨m, p, h, rfl⟩, e⟩
    split at e
    · cases e
    · exact ⟨_, p, ⟨m, h, by omega⟩, Option.some.inj e⟩
  · rintro ⟨v, p, ⟨m, h, hm⟩, rfl⟩
    exact ⟨_, ⟨m, p, h, rfl⟩, by rw [hm, if_neg (by omega), Nat.add_sub_cancel]⟩

theorem is_moves : (changes f owner).moves.Is
    fun v p => ∃ r, f.path_is_var.Has r v ∧ f.path_moved_at_base.Has r p := by
  refine Pairs.is_ofList (fun v p ⟨m, _, h⟩ => (Rel2.has_lt h).2) fun k => ?_
  simp only [List.mem_filterMap, Rel2.mem_list, id]
  constructor
  · rintro ⟨_, ⟨m, p, h, rfl⟩, e⟩
    split at e
    · next hm => exact ⟨_, p, ⟨m, (Pairs.has_iff (Pairs.is_rel2 _)).1 hm, h⟩, Option.some.inj e⟩
    · cases e
  · rintro ⟨v, p, ⟨m, hm, h⟩, rfl⟩
    have e := (t.root _ _ hm).1
    exact ⟨_, ⟨m, p, h, rfl⟩, by
      rw [e, Nat.add_sub_cancel, if_pos ((Pairs.has_iff (Pairs.is_rel2 _)).2 hm)]⟩

/-- `fillsFit` is exact. -/
theorem fillsFit_iff {x : Nat} :
    fillsFit (words c) (places (words c) 6) (changes f owner) v x = true ↔ c.Fills f x v := by
  have hL (p : Nat) : (places (words c) 6).listed (c.fillFrom x) (c.fillTo x) p = true ↔ _ :=
    listed_locations (Nat.le_of_lt (word_lt c _))
  have hM := allRows_locations (c := c) (a := c.moveFrom x) (b := c.moveTo x) fun k =>
    (!(changes f owner).paths.any v 0 4294967296 || (changes f owner).moves.has v (2 * k + 1)) &&
      !(changes f owner).fills.has v (2 * k + 1)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Pairs.has_iff t.is_fills, Pairs.has_iff t.is_moves,
    Pairs.any_iff (show (changes f owner).paths.Is _ from is_paths f) (Nat.le_refl _),
    ← t.filled_iff] at hM
  simp only [fillsFit, cell_words, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, Pairs.any_iff t.is_fills (Nat.le_refl _),
    ← t.filled_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun h0 m p hm hp => ?_, fun k hk m hm => ?_⟩
    · have h₁ := h₁.resolve_left h0
      refine (hL _).1 (Decidable.byContradiction fun hn => h₁ ⟨p, ⟨m, hm, hp⟩, Nat.zero_le p, ?_, hn⟩)
      obtain ⟨_, h, _⟩ := t.filled_iff.1 ⟨m, hm, hp⟩
      exact (Rel2.has_lt h).2
    · obtain ⟨h₃, h₄⟩ := hM.1 h₂ k hk
      obtain ⟨r, hr⟩ := root_of_begins hm
      have h₃ := h₃.resolve_left fun h => h ⟨r, hr, Nat.zero_le _, (Rel2.has_lt hr).1, trivial⟩
      obtain ⟨r', hr', h₃⟩ := h₃
      exact ⟨(t.moved_iff hr').2 h₃ m hm, fun h => h₄ ⟨m, hm, h⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, hM.2 fun k hk => ⟨?_, fun ⟨m, hm, h⟩ => (h₂ k hk m hm).2 h⟩⟩
    · by_cases h0 : c.fillFrom x = 0
      · exact .inl h0
      · exact .inr fun ⟨p, ⟨m, hm, hp⟩, _, _, hn⟩ => hn ((hL _).2 (h₁ h0 m p hm hp))
    · by_cases hr : ∃ r, f.path_is_var.Has r v
      · obtain ⟨r, hr⟩ := hr
        exact .inr ⟨r, hr, (t.moved_iff hr).1 fun m hm => (h₂ k hk m hm).1⟩
      · exact .inl fun ⟨r, h, _⟩ => hr ⟨r, h⟩

end Trees

/-! ### Holders -/

/-- The last two fields of `Outline.Holds`. -/
abbrev Fits (c : Outline) (x : Nat) (uses defines : Nat → Prop) : Prop :=
  (c.useFrom x ≠ 0 → ∀ p, uses p → c.Listed (c.useFrom x) (c.useTo x) (p / 2)) ∧
    ∀ k, c.Listed (c.defFrom x) (c.defTo x) k → defines (2 * k + 1)

/-- `fits` decides these. -/
theorem fits_iff {uses defines : Pairs} {U D : Nat → Nat → Prop} (hu : uses.Is U)
    (hd : defines.Is D) {v x : Nat} :
    fits (words c) (places (words c) 6) uses defines v x = true ↔ Fits c x (U v) (D v) := by
  have hL (p : Nat) : (places (words c) 6).listed (c.useFrom x) (c.useTo x) p = true ↔ _ :=
    listed_locations (Nat.le_of_lt (word_lt c _))
  have hD := allRows_locations (c := c) (a := c.defFrom x) (b := c.defTo x) fun k =>
    defines.has v (2 * k + 1)
  simp only [Pairs.has_iff hd] at hD
  simp only [fits, cell_words, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
  refine and_congr ?_ hD
  rw [← Bool.not_eq_true, Pairs.any_iff hu (Nat.le_refl _)]
  constructor
  · rintro (h | h) h0 p hp
    · exact absurd h h0
    · refine (hL _).1 (Bool.not_eq_false _ ▸ fun hn => h ⟨p, hp, Nat.zero_le p, hu.lt _ _ hp, ?_⟩)
      simp only [Outline.useFrom, Outline.useTo] at hn; simp [hn]
  · intro h
    by_cases h0 : c.useFrom x = 0
    · exact .inl h0
    · refine .inr fun ⟨p, hp, _, _, hn⟩ => ?_
      have := (hL _).2 (h h0 p hp)
      simp only [Outline.useFrom, Outline.useTo] at this; simp [this] at hn

theorem same_iff {w : Array Nat} {x y : Nat} : same w x y = true ↔
    (cell w 4 14 x 4 = cell w 4 14 y 4 ∧ cell w 4 14 x 5 = cell w 4 14 y 5 ∧
      cell w 4 14 x 6 = cell w 4 14 y 6 ∧ cell w 4 14 x 7 = cell w 4 14 y 7) ∧
      cell w 4 14 x 10 = cell w 4 14 y 10 ∧ cell w 4 14 x 11 = cell w 4 14 y 11 ∧
      cell w 4 14 x 12 = cell w 4 14 y 12 ∧ cell w 4 14 x 13 = cell w 4 14 y 13 := by
  simp [same, and_assoc]

/-- Holders that say the same fit the same variables. -/
theorem fits_same {w : Array Nat} {locations : Places} {uses defines : Pairs} {v x y : Nat}
    (h : same w x y = true) :
    fits w locations uses defines v x = fits w locations uses defines v y := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, _⟩ := same_iff.1 h
  simp only [fits, h₁, h₂, h₃, h₄]

/-- `heldGo` is exact if `last` fits. -/
theorem heldGo_iff {w : Array Nat} {fits : Nat → Nat → Bool} {holders : Pairs}
    {H : Nat → Nat → Prop} (hh : holders.Is H)
    (hf : ∀ v x y, same w x y = true → fits v x = fits v y) {last : Option (Nat × Nat)}
    {ks : List Nat} (hl : ∀ v x, last = some (v, x) → fits v x = true) :
    heldGo w fits holders last ks = true ↔ ∀ k, k ∈ ks →
      ∃ x, H (k % 4294967296) x ∧ fits (k / 4294967296) x = true := by
  induction ks generalizing last with
  | nil => simp [heldGo]
  | cons k ks ih =>
    simp only [heldGo, List.forall_mem_cons]
    split
    · next x hx =>
      obtain ⟨hr, -, -, hx⟩ := Pairs.find?_some hh (Nat.le_refl _) hx
      have hf : fits (k / 4294967296) x = true := by
        obtain hx | hx := Bool.or_eq_true_iff.1 hx
        · split at hx
          · next v' y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hx
            rw [hf _ _ _ hx.2, hx.1]; exact hl _ _ rfl
          · cases hx
        · exact hx
      rw [ih fun v' y h => by cases h; exact hf]
      exact ⟨fun h => ⟨⟨x, hr, hf⟩, h⟩, fun h => h.2⟩
    · next hx =>
      refine ⟨fun h => (by cases h), fun ⟨⟨x, hr, hf⟩, _⟩ => ?_⟩
      have := Pairs.find?_none hh hx hr (Nat.zero_le _) (hh.lt _ _ hr)
      simp [hf] at this

/-- `heldOk` is exact if `fits` is. -/
theorem heldOk_iff {regions : Rel2} {fits : Nat → Nat → Bool} {F : Nat → Nat → Prop}
    (hs : ∀ v x y, same (words c) x y = true → fits v x = fits v y)
    (hF : ∀ v x, fits v x = true ↔ F v x) : heldOk (words c) regions fits = true ↔
    ∀ v o, regions.Has v o → ∃ x, x < c.holders ∧ c.regionFrom x ≤ o ∧ o < c.regionTo x ∧ F v x := by
  have h4 : ∀ {i j}, (words c).size ≤ i → c.cell 4 14 i j = 0 := cell_end (by decide)
  have hn := word_lt c (2 * 4 + 1)
  simp only [heldOk, rows_words, cell_words]
  rw [heldGo_iff (H := fun r x =>
    r < regions.top ∧ x < c.holders ∧ c.regionFrom x ≤ r ∧ r < c.regionTo x) ?_ hs (by simp)]
  · have hs := Pairs.is_rel2 regions
    simp only [Array.mem_toList_iff, hs.mem, hF]
    constructor
    · intro h v o hr
      have hv := Rel2.has_lt hr
      obtain ⟨x, ⟨_, h₁, h₂, h₃⟩, h₄⟩ := h _ ⟨v, o, hr, rfl⟩
      simp only [show pair v o % 4294967296 = o by simp only [pair]; omega,
        show pair v o / 4294967296 = v by simp only [pair]; omega] at h₂ h₃ h₄
      exact ⟨x, h₁, h₂, h₃, h₄⟩
    · rintro h _ ⟨v, o, hr, rfl⟩
      have hv := Rel2.has_lt hr
      obtain ⟨x, h₁, h₂, h₃, h₄⟩ := h v o hr
      simp only [show pair v o % 4294967296 = o by simp only [pair]; omega,
        show pair v o / 4294967296 = v by simp only [pair]; omega]
      exact ⟨x, ⟨Rel2.lt_top hr, h₁, h₂, h₃⟩, h₄⟩
  · refine Pairs.is_ofList (fun r x h => Nat.lt_trans h.2.1 hn) fun k => ?_
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨x, hx, r, hr, rfl⟩
      exact ⟨r, x, ⟨by omega, by simp only [Outline.holders]; omega, hr.1,
        by simp only [Outline.regionTo]; omega⟩, rfl⟩
    · rintro ⟨r, x, ⟨h₀, h₁, h₂, h₃⟩, rfl⟩
      simp only [Outline.holders, Outline.regionFrom, Outline.regionTo] at h₁ h₂ h₃
      have hx : x < (words c).size := Nat.lt_of_not_le fun hx => by rw [h4 hx] at h₃; omega
      exact ⟨x, by omega, r, by omega, rfl⟩

theorem useOk_iff : useOk (words c) (places (words c) 6)
      (Pairs.ofList (f.var_defined_at.list pair)) f = true ↔
    ∀ v o, f.use_of_var_derefs_origin.Has v o →
      ∃ x, c.Holds x o (f.var_used_at.Has v) (f.var_defined_at.Has v) ∧ c.fillFrom x = 0 := by
  refine (heldOk_iff (F := fun v x => c.fillFrom x = 0 ∧
    Fits c x (f.var_used_at.Has v) (f.var_defined_at.Has v)) (fun v x y h => ?_) fun v x => ?_).trans ?_
  · rw [fits_same h, (same_iff.1 h).2.1]
  · rw [Bool.and_eq_true, beq_iff_eq, cell_words,
      fits_iff (Pairs.is_rel2 f.var_used_at) (Pairs.is_rel2 f.var_defined_at)]
    exact Iff.rfl
  · refine forall_congr' fun v => forall_congr' fun o => imp_congr_right fun _ =>
      exists_congr fun x => ?_
    exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨⟨h₁, h₂, h₃, h₅, h₆⟩, h₄⟩,
      fun ⟨⟨h₁, h₂, h₃, h₅, h₆⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

theorem dropOk_iff : dropOk (words c) (places (words c) 6)
      (Pairs.ofList (f.var_defined_at.list pair)) f = true ↔ pathsOk f (owners f) = true ∧
    ∀ v o, f.drop_of_var_derefs_origin.Has v o →
      ∃ x, c.Holds x o (f.var_dropped_at.Has v) (f.var_defined_at.Has v) ∧ c.Fills f x v := by
  rw [dropOk, Bool.and_eq_true]
  refine and_congr_right fun h => ?_
  have t := trees_of_pathsOk h
  refine (heldOk_iff (F := fun v x => Fits c x (f.var_dropped_at.Has v) (f.var_defined_at.Has v) ∧
    c.Fills f x v) (fun v x y h => ?_) fun v x => ?_).trans ?_
  · obtain ⟨_, h₁, h₂, h₃, h₄⟩ := same_iff.1 h
    simp only [fits_same h, fillsFit, h₁, h₂, h₃, h₄]
  · rw [Bool.and_eq_true, t.fillsFit_iff,
      fits_iff (Pairs.is_rel2 f.var_dropped_at) (Pairs.is_rel2 f.var_defined_at)]
  · refine forall_congr' fun v => forall_congr' fun o => imp_congr_right fun _ =>
      exists_congr fun x => ?_
    exact ⟨fun ⟨h₁, h₂, h₃, ⟨h₄, h₅⟩, h₆⟩ => ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩,
      fun ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩ => ⟨h₁, h₂, h₃, ⟨h₄, h₅⟩, h₆⟩⟩

/-! ### Control flow -/

theorem flowOk_iff : flowOk (words c) f = true ↔ ∀ p q, f.cfg_edge.Has p q →
    ∃ k, (p = 2 * k ∧ q = 2 * k + 1) ∨ (p = 2 * k + 1 ∧
      ((q = 2 * (k + 1) ∧ ∀ i, i ≤ c.blocks → c.blockStart i ≠ k + 1) ∨
       ∃ i j, i < c.blocks ∧ j < c.blocks ∧ c.blockStart (i + 1) = k + 1 ∧ q = 2 * c.blockStart j ∧
        (∃ e, c.predFrom j ≤ e ∧ e < c.predFrom (j + 1) ∧ c.pred e = i) ∧
        (∃ e, c.succFrom i ≤ e ∧ e < c.succFrom (i + 1) ∧ c.succ e = j))) := by
  have h7 : ∀ {i j}, (words c).size ≤ i → c.cell 7 3 i j = 0 := cell_end (by decide)
  have hn : c.blocks < 4294967296 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (word_lt c (2 * 7 + 1))
  have hP (a b x : Nat) : (places (words c) 8).listed (c.cell 7 3 a 1) (c.cell 7 3 b 1) x = true ↔
      ∃ e, c.predFrom a ≤ e ∧ e < c.predFrom b ∧ c.pred e = x :=
    listed_iff (Nat.le_of_lt (word_lt c _))
  have hS (a b x : Nat) : (places (words c) 9).listed (c.cell 7 3 a 2) (c.cell 7 3 b 2) x = true ↔
      ∃ e, c.succFrom a ≤ e ∧ e < c.succFrom b ∧ c.succ e = x :=
    listed_iff (Nat.le_of_lt (word_lt c _))
  simp only [flowOk, rows_words, cell_words, Rel2.all_iff]
  generalize hs : Pairs.ofFn _ _ _ = starts
  have hs : starts.Is fun k i => i ≤ c.blocks ∧ i < (words c).size ∧ c.blockStart i = k := by
    subst hs
    have := Pairs.is_ofFn (n := min (c.rows 7 - 1 + 1) (words c).size) (x := (c.cell 7 3 · 0))
      (y := id) fun i hi => by simp only [id, Outline.blocks] at *; omega
    refine ⟨fun k i h => by omega, fun k => (this.mem k).trans ?_⟩
    constructor
    · rintro ⟨_, _, ⟨i, hi, rfl, rfl⟩, rfl⟩
      exact ⟨_, i, ⟨by simp only [Outline.blocks]; omega, by omega, rfl⟩, rfl⟩
    · rintro ⟨_, i, ⟨h₁, h₂, rfl⟩, rfl⟩
      exact ⟨_, _, ⟨i, by simp only [Outline.blocks] at h₁; omega, rfl, rfl⟩, rfl⟩
  -- a block that starts somewhere else than at 0 is really there
  have hW {i k : Nat} (h : c.blockStart i = k + 1) : i < (words c).size :=
    Nat.lt_of_not_le fun hi => by simp only [Outline.blockStart, h7 hi] at h; omega
  refine forall_congr' fun p => forall_congr' fun q => imp_congr_right fun hr => ?_
  by_cases hp : p % 2 = 0
  · simp only [hp, beq_self_eq_true, if_true, beq_iff_eq]
    refine ⟨fun h => ⟨p / 2, .inl ⟨by omega, by omega⟩⟩, ?_⟩
    rintro ⟨k, h | h⟩
    · omega
    · have := h.1; omega
  · rw [if_neg (by simpa using hp)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      Pairs.any_iff hs (Nat.le_refl _),
      Pairs.any_iff hs (show c.rows 7 - 1 ≤ 4294967296 from Nat.le_of_lt hn), hP, hS]
    constructor
    · rintro (⟨hq, h⟩ | ⟨hq, i, ⟨h₁, _, h₂⟩, h₃, _, j, ⟨_, _, h₄⟩, _, h₅, h₆, h₇⟩)
      · exact ⟨p / 2, .inr ⟨by omega, .inl ⟨hq, fun i hi he =>
          h ⟨i, ⟨hi, hW he, he⟩, by omega, by omega, trivial⟩⟩⟩⟩
      · have hi : i - 1 + 1 = i := by omega
        exact ⟨p / 2, .inr ⟨by omega, .inr ⟨i - 1, j, by omega, h₅, by rw [hi, h₂], by omega, h₆,
          by rwa [hi]⟩⟩⟩
    · rintro ⟨k, h | ⟨rfl, h⟩⟩
      · exfalso; omega
      · rw [show (2 * k + 1) / 2 = k by omega]
        obtain ⟨rfl, h⟩ | ⟨i, j, hi, hj, h₁, rfl, h₂, h₃⟩ := h
        · exact .inl ⟨rfl, fun ⟨i, ⟨hi, _, he⟩, _⟩ => h i hi he⟩
        · have hj' : j < (words c).size := Nat.lt_of_not_le fun h => by
            obtain ⟨e, _, h', _⟩ := h₂
            simp only [Outline.predFrom, h7 (Nat.le_succ_of_le h)] at h'; omega
          exact .inr ⟨by omega, i + 1, ⟨by omega, hW h₁, h₁⟩, by omega, by omega, j,
            ⟨by omega, hj', by omega⟩, by omega, hj, h₂, h₃⟩

/-! ## The theorem -/

/-- Without loans some fields of `Describes` say nothing. -/
theorem with_loans {P : Prop} {b : Bool} (h : b = true ↔ P) :
    (c.rows 3 == 0 || b) = true ↔ (0 < c.loans → P) := by
  simp only [Bool.or_eq_true, beq_iff_eq, h, Outline.loans]
  by_cases h0 : c.rows 3 = 0
  · simp [h0]
  · simp [h0, Nat.pos_of_ne_zero h0]

/-- What the test accepts has the property that the quick check relies on. -/
theorem describes_sound (h : describes c f = true) : c.Describes f := by
  simp only [describes, fields, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    rows_words, edgeOk_iff, universalOk_iff, knownOk_iff, loanOk_iff, conflictOk_iff, killOk_iff,
    with_loans useOk_iff, with_loans dropOk_iff, with_loans flowOk_iff] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun h0 => (h₈ h0).2, h₉⟩

/-- **The test is exact**: it says yes if the outline describes the function, and only then. -/
theorem describes_iff (hp : pathsOk f (owners f) = true) : describes c f = true ↔ c.Describes f := by
  refine ⟨describes_sound, fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ => ?_⟩
  simp only [describes, fields, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    rows_words, edgeOk_iff, universalOk_iff, knownOk_iff, loanOk_iff, conflictOk_iff, killOk_iff,
    with_loans useOk_iff, with_loans dropOk_iff, with_loans flowOk_iff]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun h0 => ⟨hp, h₈ h0⟩, h₉⟩

end OutlineTest
end VP
