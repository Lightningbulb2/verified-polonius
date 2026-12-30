/-
# Least fixpoints over edge lists

One loop solves 63 reachability questions at once: bit `b` of `x[p]` says that the search for item
`b` has reached `p`. Every dataflow problem of the checker is an instance.
-/
import VP.Rows

namespace VP

/-- `tr v p q` is what crosses the edge `p -> q` of the items `v`: never more than `v`. This is why
the loops below end. -/
def Shrinks (tr : Nat → Nat → Nat → Nat) : Prop :=
  ∀ v p q b, (tr v p q).testBit b = true → v.testBit b = true

/-- Proves `Shrinks tr` for the functions used here. -/
macro "shrinks" : tactic =>
  `(tactic| (intro v p q b h; simp_all [testBit_andNot, Nat.testBit_and]))

/-! ## Why the loops end

Items are only copied from one entry to another, so the union of all entries never changes, and
every change of an entry takes it closer to that union. Nothing here is computed at run time. -/

namespace Flow

theorem rd_set {x : Array Nat} {q : Nat} (hq : q < x.size) (w r : Nat) :
    rd (x.set q w) r = if q = r then w else rd x r := by
  rw [← wr_eq_set hq, rd_wr]; simp [hq]

/-- The union of all entries. -/
def union (x : Array Nat) : Nat := x.toList.foldl (fun acc v => acc ||| v) 0

/-- How far the entries are from the union, added up. -/
def room (x : Array Nat) : Nat := (x.toList.map (union x - ·)).sum

theorem testBit_union {x : Array Nat} {b : Nat} :
    (union x).testBit b = true ↔ ∃ p, (rd x p).testBit b = true := by
  rw [union, testBit_foldl_or x.toList (fun v => v)]
  constructor
  · rintro (h | ⟨v, hv, h⟩)
    · simp at h
    · obtain ⟨p, hp, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hv)
      exact ⟨p, by rwa [rd_eq_getElem hp]⟩
  · rintro ⟨p, h⟩
    by_cases hp : p < x.size
    · exact .inr ⟨x[p], by simp, by rwa [rd_eq_getElem hp] at h⟩
    · simp [rd_of_ge (Nat.not_lt.1 hp)] at h

theorem sum_sub_set {u w : Nat} : ∀ {l : List Nat} {q : Nat} (h : q < l.length), l[q] < w → w ≤ u →
    ((l.set q w).map (u - ·)).sum < (l.map (u - ·)).sum
  | _ :: _, 0, _, h₁, h₂ => by simp at h₁ ⊢; omega
  | _ :: _, _ + 1, h, h₁, h₂ => by simpa using sum_sub_set (Nat.lt_of_succ_lt_succ h) h₁ h₂

theorem room_set {tr : Nat → Nat → Nat → Nat} (htr : Shrinks tr) {x : Array Nat} {p q : Nat}
    (hq : q < x.size) (hne : ¬ x[q] ||| tr (rd x p) p q = x[q]) :
    room (x.set q (x[q] ||| tr (rd x p) p q)) < room x := by
  have hu : union (x.set q (x[q] ||| tr (rd x p) p q)) = union x := by
    refine Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.2 ?_
    have := htr (rd x p) p q b
    simp only [testBit_union, rd_set hq, ← rd_eq_getElem hq]
    grind
  have hw : x[q] ||| tr (rd x p) p q ≤ union (x.set q (x[q] ||| tr (rd x p) p q)) :=
    Nat.le_of_testBit fun b hb => testBit_union.2 ⟨q, by rwa [rd_set hq, if_pos rfl]⟩
  rw [room, hu, Array.toList_set]
  exact sum_sub_set hq (Nat.lt_of_le_of_ne Nat.left_le_or (Ne.symm hne)) (hu ▸ hw)

/-- A change may call for another pass, but it takes up room, and the loop is one edge further. -/
theorem lex_set {tr : Nat → Nat → Nat → Nat} (htr : Shrinks tr) {x : Array Nat} {p q k k' : Nat}
    {again again' : Bool} (hq : q < x.size) (hne : ¬ x[q] ||| tr (rd x p) p q = x[q])
    (hk : k' < k) : Prod.Lex (· < ·) (· < ·)
      (room (x.set q (x[q] ||| tr (rd x p) p q)) + again'.toNat, k') (room x + again.toNat, k) := by
  have := room_set htr hq hne
  have := again'.toNat_le
  rw [Prod.lex_def]; simp only; omega

end Flow

/-- `x[q] |= tr x[p] p q` for every edge `p -> q`, in order, again and again until nothing
changes. `top` is one more than the largest source read in this pass: only a change of an
entry that may have been read already calls for another pass. -/
@[specialize] def flowGo (src dst : Array Nat) (tr : Nat → Nat → Nat → Nat) (htr : Shrinks tr)
    (i top : Nat) (again : Bool) (x : Array Nat) : Array Nat :=
  if h : i < src.size then
    let p := src[i]
    let q := rd dst i
    let top := if top ≤ p then p + 1 else top
    if hq : q < x.size then
      let old := x[q]
      let new := old ||| tr (rd x p) p q
      if new = old then flowGo src dst tr htr (i + 1) top again x
      else if q < top then flowGo src dst tr htr (i + 1) top true (x.set q new)
      else flowGo src dst tr htr (i + 1) top again (x.set q new)
    else flowGo src dst tr htr (i + 1) top again x
  else if again then flowGo src dst tr htr 0 0 false x
  else x
termination_by (Flow.room x + again.toNat, src.size - i)
decreasing_by all_goals first | exact Flow.lex_set htr _ ‹_› (by omega) | grind

@[inline] def Edges.flow (g : Edges) (tr : Nat → Nat → Nat → Nat) (htr : Shrinks tr)
    (x : Array Nat) : Array Nat :=
  flowGo g.src g.dst tr htr 0 0 false x

/-- `x[p] |= tr x[q] q p` for every edge `p -> q`, last edge first, until nothing changes.
`low` is the smallest entry read in this pass. -/
@[specialize] def flowBackGo (src dst : Array Nat) (tr : Nat → Nat → Nat → Nat) (htr : Shrinks tr)
    (i low : Nat) (again : Bool) (x : Array Nat) : Array Nat :=
  if h : i = 0 then
    if again then flowBackGo src dst tr htr src.size x.size false x else x
  else
    let i := i - 1
    let p := rd src i
    let q := rd dst i
    let low := if q < low then q else low
    if hp : p < x.size then
      let old := x[p]
      let new := old ||| tr (rd x q) q p
      if new = old then flowBackGo src dst tr htr i low again x
      else if low ≤ p then flowBackGo src dst tr htr i low true (x.set p new)
      else flowBackGo src dst tr htr i low again (x.set p new)
    else flowBackGo src dst tr htr i low again x
termination_by (Flow.room x + again.toNat, i)
decreasing_by all_goals first | exact Flow.lex_set htr _ ‹_› (by omega) | grind

@[inline] def Edges.flowBack (g : Edges) (tr : Nat → Nat → Nat → Nat) (htr : Shrinks tr)
    (x : Array Nat) : Array Nat :=
  flowBackGo g.src g.dst tr htr g.src.size x.size false x

/-! ## Long paths

If the edges of a path come in the wrong order, then each pass gets only one edge further. In the
control flow of a function there are no long paths of this kind, but there are some in its relations
between regions. So for these `spread` follows the edges from place to place first. That finds
everything already, and one pass of `flow` verifies it. -/

/-- `x[q] |= tr x[p] p q`, where `x` is the second part of `s`. If this changes `x`, then `q` goes to
the list in the first part. -/
@[inline] def send (tr : Nat → Nat → Nat → Nat) (s : Array Nat × Array Nat) (p q : Nat) :
    Array Nat × Array Nat :=
  let ⟨todo, x⟩ := s
  if h : q < x.size then
    let old := x[q]
    let new := old ||| tr (rd x p) p q
    if new = old then (todo, x) else (todo.push q, x.set q new)
  else (todo, x)

/-- Either nothing changes, or there is less room. -/
theorem send_room {tr : Nat → Nat → Nat → Nat} (htr : Shrinks tr) (s : Array Nat × Array Nat)
    (p q : Nat) : send tr s p q = s ∨ Flow.room (send tr s p q).2 < Flow.room s.2 := by
  unfold send
  split
  dsimp only
  split
  · next hq =>
    split
    · exact .inl rfl
    · next hn => exact .inr (Flow.room_set htr hq hn)
  · exact .inl rfl

theorem foldl_send_room {tr : Nat → Nat → Nat → Nat} (htr : Shrinks tr) (p : Nat)
    (l : List Nat) (val : Nat → Nat) (s : Array Nat × Array Nat) :
    l.foldl (fun s r => send tr s p (val r)) s = s ∨
      Flow.room (l.foldl (fun s r => send tr s p (val r)) s).2 < Flow.room s.2 := by
  induction l generalizing s with
  | nil => exact .inl rfl
  | cons r l ih =>
    rw [List.foldl_cons]
    have := send_room htr s p (val r)
    have := ih (send tr s p (val r))
    grind

/-- Takes one place after the other from the list in `s`, and sends what is there along its edges. -/
@[specialize] def spreadGo (g : Adj) (tr : Nat → Nat → Nat → Nat) (htr : Shrinks tr)
    (s : Array Nat × Array Nat) : Array Nat :=
  if h : 0 < s.1.size then
    let p := s.1[s.1.size - 1]
    spreadGo g tr htr (g.fold p (fun s r => send tr s p (rd g.val r)) (s.1.pop, s.2))
  else s.2
termination_by (Flow.room s.2, s.1.size)
decreasing_by
  rw [Index.fold_eq]
  rcases foldl_send_room htr p (g.toIndex.rows p) (rd g.val) (s.1.pop, s.2) with h' | h'
  · rw [h', Prod.lex_def]; simp; omega
  · rw [Prod.lex_def]; exact .inl h'

/-- The same as `flow`. The search is for larger graphs: before it starts, it has to make lists of the
edges of each place. -/
@[inline] def Edges.spread (g : Edges) (tr : Nat → Nat → Nat → Nat) (htr : Shrinks tr)
    (x : Array Nat) : Array Nat :=
  g.flow tr htr (if g.src.size < 256 then x
    else spreadGo (.build x.size g.src g.dst) tr htr (support x 0 #[], x))

/-- The same as `flowBack`. -/
@[inline] def Edges.spreadBack (g : Edges) (tr : Nat → Nat → Nat → Nat) (htr : Shrinks tr)
    (x : Array Nat) : Array Nat :=
  g.flowBack tr htr (if g.src.size < 256 then x
    else spreadGo (.build x.size g.dst g.src) tr htr (support x 0 #[], x))

/-! ## What the loops do

Every change is a step `x[q] |= tr x[p] p q` along some edge, so nothing wrong gets in; and when
a loop stops no edge has anything left to carry, so nothing is missing. -/

namespace Flow

/-- `y` is what some steps `x[q] |= tr x[p] p q` along edges `p -> q` of `E` make of `x`. -/
inductive Steps (tr : Nat → Nat → Nat → Nat) (E : Nat → Nat → Prop) (x : Array Nat) :
    Array Nat → Prop
  | refl : Steps tr E x x
  | step {y p q} (hq : q < y.size) : Steps tr E x y → E p q →
      Steps tr E x (y.set q (y[q] ||| tr (rd y p) p q))

/-- The edge `p -> q` has nothing left to carry. -/
def Done (tr : Nat → Nat → Nat → Nat) (x : Array Nat) (p q : Nat) : Prop :=
  rd x q ||| tr (rd x p) p q = rd x q

section
variable {tr : Nat → Nat → Nat → Nat} {E : Nat → Nat → Prop} {ok : Nat → Nat → Nat → Prop}
  {x₀ x y : Array Nat} {g : Edges} {htr : Shrinks tr} {i p q top low : Nat} {again : Bool}

theorem Steps.size (h : Steps tr E x y) : y.size = x.size := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => simpa using ih

/-- Steps until every edge is done find exactly what a search finds. -/
theorem Steps.reach (h : Steps tr E x y) (hd : ∀ p q, E p q → Done tr y p q)
    (hok : ∀ v p q b, (tr v p q).testBit b = true ↔ v.testBit b = true ∧ ok p q b) {p b : Nat} :
    (rd y p).testBit b = true ↔ Reach (fun p => (rd x p).testBit b = true)
      (fun p q => E p q ∧ ok p q b) (fun _ => True) (fun _ => True) p := by
  constructor
  · clear hd
    induction h generalizing p with
    | refl => exact .seed (seed := fun p => (rd x p).testBit b = true)
    | step hq _ he ih =>
      rw [rd_set hq, ← rd_eq_getElem hq]
      split
      · next hqp =>
        rw [Nat.testBit_or, Bool.or_eq_true, hok]
        rintro (h | ⟨h, ho⟩)
        · exact ih (hqp ▸ h)
        · exact .step (ih h) trivial ⟨hqp ▸ he, hqp ▸ ho⟩ trivial
      · exact ih
  · intro hr
    induction hr with
    | seed hp =>
      clear hd
      induction h with
      | refl => exact hp
      | step hq _ _ ih => rw [rd_set hq, ← rd_eq_getElem hq]; grind
    | step _ _ he _ ih => rw [← hd _ _ he.1, Nat.testBit_or, (hok ..).2 ⟨ih, he.2⟩, Bool.or_true]

theorem flowGo_steps (h : Steps tr g.Edge x₀ x) :
    Steps tr g.Edge x₀ (flowGo g.src g.dst tr htr i top again x) := by
  fun_induction flowGo g.src g.dst tr htr i top again x with
  | case2 | case3 =>
    rename_i hi p q top hq old new hne hlt ih
    exact ih (h.step hq ⟨_, hi, rd_eq_getElem hi, rfl⟩)
  | _ => simp_all

theorem flowBackGo_steps (h : Steps tr (fun q p => g.Edge p q) x₀ x) (hi : i ≤ g.src.size) :
    Steps tr (fun q p => g.Edge p q) x₀ (flowBackGo g.src g.dst tr htr i low again x) := by
  fun_induction flowBackGo g.src g.dst tr htr i low again x with
  | case4 | case5 =>
    rename_i hi0 i p q low hp old new hne hlt ih
    exact ih (h.step hp ⟨i, by omega, rfl, rfl⟩) (by omega)
  | _ => grind

theorem send_steps {s : Array Nat × Array Nat} (h : Steps tr E x₀ s.2) (he : E p q) :
    Steps tr E x₀ (send tr s p q).2 := by
  unfold send
  split
  dsimp only
  split
  · next hq =>
    split
    · exact h
    · exact h.step hq he
  · exact h

theorem spreadGo_steps {l : Adj} (hl : ∀ p q, q ∈ l.list p → E p q) {s : Array Nat × Array Nat}
    (h : Steps tr E x₀ s.2) : Steps tr E x₀ (spreadGo l tr htr s) := by
  fun_induction spreadGo l tr htr s with
  | case1 s hs p ih =>
    refine ih ?_
    rw [Index.fold_eq]
    have hr : ∀ r, r ∈ l.toIndex.rows p → E p (rd l.val r) :=
      fun r hr => hl _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)
    generalize l.toIndex.rows p = rows at hr
    generalize hs' : (s.1.pop, s.2) = s'
    replace h : Steps tr E x₀ s'.2 := hs' ▸ h
    clear hs' ih
    induction rows generalizing s' with
    | nil => exact h
    | cons r rows ih =>
      exact ih (fun r h => hr r (.tail _ h)) _ (send_steps h (hr r (.head _)))
  | case2 => exact h

/-- An edge along which nothing new was found is done. -/
theorem done_of_eq (hq : q < x.size) (h : x[q] ||| tr (rd x p) p q = x[q]) : Done tr x p q := by
  rwa [Done, rd_eq_getElem hq]

/-- A step along `p -> q` gets this edge done, and all others stay done, except those that start
at `q`. -/
theorem done_set (hq : q < x.size) {p' q' : Nat} (hp : p' ≠ q)
    (h : p' = p ∧ q' = q ∨ Done tr x p' q') :
    Done tr (x.set q (x[q] ||| tr (rd x p) p q)) p' q' := by
  rw [Done, rd_set hq, rd_set hq, if_neg (Ne.symm hp), ← rd_eq_getElem hq]
  grind [Done]

/-- Before edge `i` in a pass: all earlier edges start below `top`, and they are done unless there
will be another pass. -/
theorem flowGo_done (hb : ∀ j, j < g.src.size → rd g.dst j < x.size)
    (hd : ∀ j, j < i → rd g.src j < top ∧ (again = true ∨ Done tr x (rd g.src j) (rd g.dst j)))
    {j : Nat} (hj : j < g.src.size) :
    Done tr (flowGo g.src g.dst tr htr i top again x) (rd g.src j) (rd g.dst j) := by
  fun_induction flowGo g.src g.dst tr htr i top again x with
  | case1 =>
    rename_i hi p q top hq old new hn ih
    refine ih hb fun j hj => ?_
    have := done_of_eq hq hn
    have := rd_eq_getElem hi
    grind
  | case2 =>
    rename_i hi p q top hq old new hn hlt ih
    refine ih (by simpa using hb) fun j hj => ?_
    have := rd_eq_getElem hi
    grind
  | case3 =>
    rename_i hi p q top hq old new hn hlt ih
    refine ih (by simpa using hb) fun j hj => ?_
    have := @done_set tr _ p q hq (rd g.src j) (rd g.dst j)
    have := rd_eq_getElem hi
    grind
  | case4 => grind
  | case5 _ _ _ _ ih => exact ih hb (by omega)
  | case6 => grind

/-- The same from the other end: edges `i` and later end at `low` or above. -/
theorem flowBackGo_done (hb : ∀ j, j < g.src.size → rd g.src j < x.size) (hi : i ≤ g.src.size)
    (hd : ∀ j, i ≤ j → j < g.src.size →
      low ≤ rd g.dst j ∧ (again = true ∨ Done tr x (rd g.dst j) (rd g.src j)))
    {j : Nat} (hj : j < g.src.size) :
    Done tr (flowBackGo g.src g.dst tr htr i low again x) (rd g.dst j) (rd g.src j) := by
  fun_induction flowBackGo g.src g.dst tr htr i low again x with
  | case1 _ _ ih => exact ih hb (by omega) (by omega)
  | case2 => grind
  | case3 =>
    rename_i hi0 i p q low hp old new hn ih
    refine ih hb (by omega) fun j hij hj => ?_
    have := done_of_eq hp hn
    grind
  | case4 =>
    rename_i hi0 i p q low hp old new hn hlt ih
    refine ih (by simpa using hb) (by omega) fun j hij hj => ?_
    grind
  | case5 =>
    rename_i hi0 i p q low hp old new hn hlt ih
    refine ih (by simpa using hb) (by omega) fun j hij hj => ?_
    have := @done_set tr _ q p hp (rd g.dst j) (rd g.src j)
    grind
  | case6 => grind

end
end Flow

/-! ## Contracts

For bit `b`, `tr` is the question `ok p q b`: may item `b` cross the edge from `p` to `q`? -/

/-- Reachability along edges that satisfy a condition, in the vocabulary of `Reach`. -/
theorem reach_and {s : Nat → Prop} {a : Nat → Nat → Prop} {ex en : Nat → Prop} {p : Nat} :
    Reach s (fun p q => a p q ∧ ex p ∧ en q) (fun _ => True) (fun _ => True) p ↔
      Reach s a ex en p := by
  constructor
  · intro h
    induction h with
    | seed h => exact .seed h
    | step _ _ h _ ih => exact .step ih h.2.1 h.1 h.2.2
  · intro h
    induction h with
    | seed h => exact .seed h
    | step _ hx ha hn ih => exact .step ih trivial ⟨ha, hx, hn⟩ trivial

variable {g : Edges} {n : Nat} {R : Nat → Nat → Prop} {tr : Nat → Nat → Nat → Nat}
  {ok : Nat → Nat → Nat → Prop} {x : Array Nat} {htr : Shrinks tr}

theorem Edges.size_flow : (g.flow tr htr x).size = x.size :=
  (Flow.flowGo_steps .refl).size

theorem Edges.size_flowBack : (g.flowBack tr htr x).size = x.size :=
  (Flow.flowBackGo_steps .refl (Nat.le_refl _)).size

/-- Forwards: bit `b` spreads from `p` to `q` along every edge `p -> q` with `ok p q b`. -/
theorem Edges.flow_spec (hg : g.Is n n R) (hx : x.size = n)
    (hok : ∀ v p q b, (tr v p q).testBit b = true ↔ v.testBit b = true ∧ ok p q b) (p b : Nat) :
    (rd (g.flow tr htr x) p).testBit b = true ↔
      Reach (fun p => (rd x p).testBit b = true) (fun p q => R p q ∧ ok p q b)
        (fun _ => True) (fun _ => True) p := by
  simp only [← hg.edge]
  refine (Flow.flowGo_steps .refl).reach ?_ hok
  rintro _ _ ⟨j, hj, rfl, rfl⟩
  exact Flow.flowGo_done (fun j hj => hx ▸ (hg.bound _ _ ((hg.edge _ _).1 ⟨j, hj, rfl, rfl⟩)).2)
    (by omega) hj

/-- Backwards: bit `b` spreads from `q` to `p` along every edge `p -> q` with `ok q p b`. -/
theorem Edges.flowBack_spec (hg : g.Is n n R) (hx : x.size = n)
    (hok : ∀ v q p b, (tr v q p).testBit b = true ↔ v.testBit b = true ∧ ok q p b) (p b : Nat) :
    (rd (g.flowBack tr htr x) p).testBit b = true ↔
      Reach (fun p => (rd x p).testBit b = true) (fun q p => R p q ∧ ok q p b)
        (fun _ => True) (fun _ => True) p := by
  simp only [← hg.edge]
  refine (Flow.flowBackGo_steps .refl (Nat.le_refl _)).reach ?_ hok
  rintro _ _ ⟨j, hj, rfl, rfl⟩
  exact Flow.flowBackGo_done (fun j hj => hx ▸ (hg.bound _ _ ((hg.edge _ _).1 ⟨j, hj, rfl, rfl⟩)).1)
    (Nat.le_refl _) (by omega) hj

/-- The lists of edges, in both directions. -/
theorem Edges.mem_adj (hg : g.Is n n R) {p q : Nat} :
    (p ∈ (Adj.build n g.dst g.src).list q ↔ R p q) ∧
      (q ∈ (Adj.build n g.src g.dst).list p ↔ R p q) := by
  have key : (∃ i : Nat, g.src[i]? = some p ∧ g.dst[i]? = some q) ↔ R p q := by
    rw [← hg.edge]
    refine exists_congr fun i => ?_
    have := hg.size
    simp only [Array.getElem?_eq_some_iff]
    constructor
    · rintro ⟨⟨h₁, e₁⟩, h₂, e₂⟩
      exact ⟨h₁, (rd_eq_getElem h₁).trans e₁, (rd_eq_getElem h₂).trans e₂⟩
    · rintro ⟨h₁, e₁, e₂⟩
      have h₂ : i < g.dst.size := by omega
      exact ⟨⟨h₁, (rd_eq_getElem h₁).symm.trans e₁⟩, h₂, (rd_eq_getElem h₂).symm.trans e₂⟩
  have hb := hg.bound p q
  rw [← key] at hb ⊢
  rw [Adj.mem_list_build, Adj.mem_list_build]
  grind

/-- The search only takes steps that `flow` could take. -/
theorem Edges.spread_eq (hg : g.Is n n R) (hx : x.size = n) :
    ∃ y, Flow.Steps tr g.Edge x y ∧ g.spread tr htr x = g.flow tr htr y := by
  unfold Edges.spread
  split
  · exact ⟨x, .refl, rfl⟩
  · exact ⟨_, Flow.spreadGo_steps (s := (_, x))
      (fun p q h => (hg.edge p q).2 ((mem_adj hg).2.1 (hx ▸ h))) .refl, rfl⟩

theorem Edges.spreadBack_eq (hg : g.Is n n R) (hx : x.size = n) :
    ∃ y, Flow.Steps tr (fun q p => g.Edge p q) x y ∧ g.spreadBack tr htr x = g.flowBack tr htr y := by
  unfold Edges.spreadBack
  split
  · exact ⟨x, .refl, rfl⟩
  · exact ⟨_, Flow.spreadGo_steps (s := (_, x))
      (fun q p h => (hg.edge p q).2 ((mem_adj hg).1.1 (hx ▸ h))) .refl, rfl⟩

theorem Edges.size_spread (hg : g.Is n n R) (hx : x.size = n) : (g.spread tr htr x).size = n := by
  obtain ⟨y, hy, h⟩ := spread_eq (tr := tr) (htr := htr) hg hx
  rw [h, size_flow, hy.size, hx]

theorem Edges.size_spreadBack (hg : g.Is n n R) (hx : x.size = n) :
    (g.spreadBack tr htr x).size = n := by
  obtain ⟨y, hy, h⟩ := spreadBack_eq (tr := tr) (htr := htr) hg hx
  rw [h, size_flowBack, hy.size, hx]

/-- `spread` finds the same as `flow`, -/
theorem Edges.spread_spec (hg : g.Is n n R) (hx : x.size = n)
    (hok : ∀ v p q b, (tr v p q).testBit b = true ↔ v.testBit b = true ∧ ok p q b) (p b : Nat) :
    (rd (g.spread tr htr x) p).testBit b = true ↔
      Reach (fun p => (rd x p).testBit b = true) (fun p q => R p q ∧ ok p q b)
        (fun _ => True) (fun _ => True) p := by
  obtain ⟨y, hy, h⟩ := spread_eq (tr := tr) (htr := htr) hg hx
  simp only [h, ← hg.edge]
  refine (Flow.flowGo_steps hy).reach ?_ hok
  rintro _ _ ⟨j, hj, rfl, rfl⟩
  have hs : y.size = n := hy.size.trans hx
  exact Flow.flowGo_done (fun j hj => hs ▸ (hg.bound _ _ ((hg.edge _ _).1 ⟨j, hj, rfl, rfl⟩)).2)
    (by omega) hj

/-- and `spreadBack` the same as `flowBack`. -/
theorem Edges.spreadBack_spec (hg : g.Is n n R) (hx : x.size = n)
    (hok : ∀ v q p b, (tr v q p).testBit b = true ↔ v.testBit b = true ∧ ok q p b) (p b : Nat) :
    (rd (g.spreadBack tr htr x) p).testBit b = true ↔
      Reach (fun p => (rd x p).testBit b = true) (fun q p => R p q ∧ ok q p b)
        (fun _ => True) (fun _ => True) p := by
  obtain ⟨y, hy, h⟩ := spreadBack_eq (tr := tr) (htr := htr) hg hx
  simp only [h, ← hg.edge]
  refine (Flow.flowBackGo_steps hy (Nat.le_refl _)).reach ?_ hok
  rintro _ _ ⟨j, hj, rfl, rfl⟩
  have hs : y.size = n := hy.size.trans hx
  exact Flow.flowBackGo_done (fun j hj => hs ▸ (hg.bound _ _ ((hg.edge _ _).1 ⟨j, hj, rfl, rfl⟩)).1)
    (Nat.le_refl _) (by omega) hj

end VP
