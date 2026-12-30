/-
# Alpha's rules, decided

`keep?` removes from a list of illegal accesses those that Polonius alpha does not report, and
nothing else. It runs only for functions that full Polonius rejects, and only looks at the loans
in the list. For each of them it searches alpha's graph, whose nodes are the pairs of an origin and
a point; then it follows the control flow from where the loan is issued, for up to 63 loans at once.
-/
import VP.Check
import VP.Alpha

namespace VP.Alpha

/-! ## A search with 63 nodes per word -/

/-- All 63 bits. Not to be inlined: Lean compiles a constant of this size to a text that is read again
each time. -/
@[noinline] def full : Nat := 2 ^ 63 - 1

/-- What a search has found. A node is one bit of one word: bit `j` of `seen[e]` says that node `j`
of word `e` is found, bit `j` of `pend[e]` that its successors are still to be added. `todo` lists
the words that have such bits. -/
structure Found where
  seen : Array Nat
  pend : Array Nat
  todo : Array Nat

/-- Nothing found yet, in `m` words. -/
def Found.empty (m : Nat) : Found :=
  { seen := Array.replicate m 0, pend := Array.replicate m 0, todo := #[] }

/-- Add the nodes `v` of word `e`. -/
@[inline] def Found.add (s : Found) (e v : Nat) : Found :=
  if h : e < s.seen.size then
    let old := s.seen[e]
    let new := andNot (v &&& full) old
    if new = 0 then s
    else
      let ⟨seen, pend, todo⟩ := s
      let w := rd pend e
      { seen := wr seen e (old ||| new), pend := wr pend e (w ||| new),
        todo := if w = 0 then todo.push e else todo }
  else s

/-- Add the nodes of a list, given as pairs of a word and some of its bits. Specification only. -/
def Found.addAll (s : Found) (l : List (Nat × Nat)) : Found := l.foldl (fun s c => s.add c.1 c.2) s

/-- `next e w` adds nodes that depend on `e` and `w` alone. -/
def Adds (next : Nat → Nat → Found → Found) : Prop :=
  ∃ succs : Nat → Nat → List (Nat × Nat), ∀ e w s, next e w s = s.addAll (succs e w)

/-- How many nodes are missing, in a measure that every new node makes smaller. -/
def room (a : Array Nat) : Nat := (a.toList.map fun v => full - (v &&& full)).sum

theorem sum_set {g : Nat → Nat} {w : Nat} : ∀ {l : List Nat} {q : Nat} (h : q < l.length),
    g w < g l[q] → ((l.set q w).map g).sum < (l.map g).sum
  | _ :: _, 0, _, hw => by simp at hw ⊢; omega
  | _ :: _, _ + 1, h, hw => by simpa using sum_set (Nat.lt_of_succ_lt_succ h) hw

theorem room_add {old new : Nat} (h : new ≠ 0) (hf : ∀ j, new.testBit j = true →
    full.testBit j = true ∧ old.testBit j = false) :
    full - ((old ||| new) &&& full) < full - (old &&& full) := by
  have h1 : (old ||| new) &&& full ≤ full := Nat.and_le_right
  have h2 : old &&& full ≤ (old ||| new) &&& full := Nat.le_of_testBit fun j hj => by
    simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true] at hj ⊢; simp [hj]
  have h3 : old &&& full ≠ (old ||| new) &&& full := fun e => by
    obtain ⟨j, hj⟩ := ne_zero_iff_bit.1 h
    have := congrArg (·.testBit j) e
    simp [hj, hf j hj] at this
  omega

theorem testBit_full (j : Nat) : full.testBit j = true ↔ j < W := by
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem testBit_new (v old j : Nat) : (andNot (v &&& full) old).testBit j = true ↔
    j < W ∧ v.testBit j = true ∧ old.testBit j = false := by
  rw [testBit_andNot, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, testBit_full,
    Bool.not_eq_true', and_comm (a := v.testBit j = true), and_assoc]

/-- Either nothing is new, or there is less room. -/
theorem Found.add_room (s : Found) (e v : Nat) :
    s.add e v = s ∨ room (s.add e v).seen < room s.seen := by
  unfold Found.add
  split
  · next h =>
    dsimp only
    split
    · exact .inl rfl
    · next hn =>
      refine .inr ?_
      rw [wr_eq_set h, room, room, Array.toList_set]
      refine sum_set (g := fun v => full - (v &&& full)) (by simpa using h) ?_
      rw [Array.getElem_toList]
      refine room_add hn fun j hj => ?_
      have := (testBit_new ..).1 hj
      exact ⟨(testBit_full j).2 this.1, this.2.2⟩
  · exact .inl rfl

theorem Found.addAll_room (s : Found) (l : List (Nat × Nat)) :
    s.addAll l = s ∨ room (s.addAll l).seen < room s.seen := by
  induction l generalizing s with
  | nil => exact .inl rfl
  | cons c l ih =>
    show (s.add c.1 c.2).addAll l = s ∨ _
    have := s.add_room c.1 c.2
    have := ih (s.add c.1 c.2)
    grind [Found.addAll]

/-- Find everything that can be reached: take a word from the list and add the successors of its
pending nodes, until the list is empty. -/
@[specialize] def search (next : Nat → Nat → Found → Found) (hn : Adds next) (s : Found) : Found :=
  if h : 0 < s.todo.size then
    let ⟨seen, pend, todo⟩ := s
    let e := todo[todo.size - 1]
    let w := rd pend e
    search next hn (next e w { seen, pend := wr pend e 0, todo := todo.pop })
  else s
termination_by (room s.seen, s.todo.size)
decreasing_by
  obtain ⟨succs, hs⟩ := hn
  rw [hs]
  rcases Found.addAll_room ⟨seen, wr pend e 0, todo.pop⟩ (succs e w) with h' | h'
  · rw [h', Prod.lex_def]; simp at h ⊢; omega
  · rw [Prod.lex_def]; exact .inl h'

/-! ### What the search finds -/

/-- Node `j` of word `e` is marked in `a`. -/
abbrev At (a : Array Nat) (e j : Nat) : Prop := (rd a e).testBit j = true

/-- `a` has all nodes that `c` lists, as far as they exist. -/
def Has (a : Array Nat) (c : Nat × Nat) : Prop :=
  c.1 < a.size → ∀ j, j < W → c.2.testBit j = true → At a c.1 j

/-- Only found nodes are pending, and `todo` lists their words. -/
structure Found.Ok (s : Found) : Prop where
  size : s.pend.size = s.seen.size
  sub : ∀ e j, At s.pend e j → At s.seen e j
  todo : ∀ e, rd s.pend e ≠ 0 → e ∈ s.todo

/-- `t` is `s` with the nodes `N` added: they are pending if they are new. -/
structure Found.Gets (s : Found) (N : Nat → Nat → Prop) (t : Found) : Prop where
  ok : t.Ok
  size : t.seen.size = s.seen.size
  seen : ∀ e j, At t.seen e j ↔ At s.seen e j ∨ e < s.seen.size ∧ j < W ∧ N e j
  keep : ∀ e j, At s.pend e j → At t.pend e j
  pend : ∀ e j, At t.seen e j → At s.seen e j ∨ At t.pend e j

theorem Found.gets_add {s : Found} (h : s.Ok) (e v : Nat) :
    s.Gets (fun e' j => e' = e ∧ v.testBit j = true) (s.add e v) := by
  unfold Found.add
  split
  · next he =>
    simp only [← rd_eq_getElem he]
    have key : ∀ j, (andNot (v &&& full) (rd s.seen e)).testBit j = true ↔
        j < W ∧ v.testBit j = true ∧ ¬ At s.seen e j := fun j => by
      rw [testBit_new, At, Bool.not_eq_true]
    split
    · next hn =>
      refine ⟨h, rfl, fun e' j => ⟨.inl, ?_⟩, fun _ _ => id, fun _ _ => .inl⟩
      rintro (hs | ⟨_, hj, rfl, hv⟩)
      · exact hs
      · have := key j
        simp only [hn, Nat.zero_testBit, Bool.false_eq_true, false_iff] at this
        grind
    · next hn =>
      generalize andNot (v &&& full) (rd s.seen e) = new at key hn
      have hp : e < s.pend.size := h.size ▸ he
      have hsub := h.sub
      have htodo := h.todo
      refine ⟨⟨by simp [size_wr, h.size], fun e' j => ?_, fun e' => ?_⟩, by simp [size_wr],
        fun e' j => ?_, fun e' j => ?_, fun e' j => ?_⟩
      all_goals simp only [At, rd_wr, he, hp, and_true] at key hsub htodo ⊢
      · split
        · next hx => subst hx; simp only [Nat.testBit_or, Bool.or_eq_true]; grind
        · exact hsub e' j
      · split
        · next hx => subst hx; intro _; split <;> grind
        · intro hx; have := htodo e' hx; split <;> grind
      · split
        · next hx => subst hx; simp only [Nat.testBit_or, Bool.or_eq_true, key]; grind
        · grind
      · split
        · next hx => subst hx; simp only [Nat.testBit_or, Bool.or_eq_true]; grind
        · exact id
      · split
        · next hx => subst hx; simp only [Nat.testBit_or, Bool.or_eq_true]; grind
        · exact .inl
  · next he =>
    exact ⟨h, rfl, fun e' j => ⟨.inl, by grind⟩, fun _ _ => id, fun _ _ => .inl⟩

theorem Found.gets_addAll {s : Found} (h : s.Ok) (l : List (Nat × Nat)) :
    s.Gets (fun e j => ∃ c, c ∈ l ∧ c.1 = e ∧ c.2.testBit j = true) (s.addAll l) := by
  induction l generalizing s with
  | nil => exact ⟨h, rfl, by simp [addAll], fun _ _ => id, fun _ _ => .inl⟩
  | cons c l ih =>
    have h1 := gets_add h c.1 c.2
    have h2 := ih h1.ok
    refine ⟨h2.ok, h2.size.trans h1.size, fun e j => ?_, fun e j hp => h2.keep e j (h1.keep e j hp),
      fun e j hs => (h2.pend e j hs).elim (fun hs => (h1.pend e j hs).imp_right (h2.keep e j)) .inr⟩
    refine (h2.seen e j).trans ?_
    rw [h1.seen, h1.size]
    simp only [List.mem_cons]
    grind

/-- Every found node is pending, or its successors are found. -/
def Found.Closed (succs : Nat → Nat → List (Nat × Nat)) (s : Found) : Prop :=
  ∀ e j, At s.seen e j → At s.pend e j ∨
    ∃ w, w.testBit j = true ∧ ∀ c, c ∈ succs e w → Has s.seen c

theorem mem_pop {a : Array Nat} {x : Nat} (h : x ∈ a) (hs : 0 < a.size)
    (hx : x ≠ a[a.size - 1]) : x ∈ a.pop := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 h
  have : i ≠ a.size - 1 := fun e => hx (by simp [e])
  exact Array.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩

/-- The last word is taken from the list, and nothing of it is pending any more. -/
theorem Found.Ok.pop {seen pend todo : Array Nat} (h : (Found.mk seen pend todo).Ok)
    (hs : 0 < todo.size) :
    (Found.mk seen (wr pend todo[todo.size - 1] 0) todo.pop).Ok where
  size := by simpa [size_wr] using h.size
  sub e j hj := h.sub e j <| by
    simp only [At, rd_wr] at hj ⊢; split at hj <;> simp_all
  todo e he := by
    simp only [rd_wr] at he
    split at he
    · exact absurd rfl he
    · next hne =>
      refine mem_pop (h.todo e he) hs fun hx => hne ⟨hx.symm, ?_⟩
      exact Nat.lt_of_not_le fun hle => he (by rw [hx]; exact rd_of_ge hle)

/-- **What `search` finds.** If `P` holds for the nodes found before and is kept by every step, it
holds for all found nodes; and if a node is found, so are its successors. -/
theorem search_spec {next : Nat → Nat → Found → Found} {succs : Nat → Nat → List (Nat × Nat)}
    (hn : ∀ e w s, next e w s = s.addAll (succs e w)) {P : Nat → Nat → Prop} {s : Found}
    (ok : s.Ok) (hc : s.Closed succs) (hP : ∀ e w, (∀ j, w.testBit j = true → P e j) →
      ∀ c, c ∈ succs e w → c.1 < s.seen.size → ∀ j, j < W → c.2.testBit j = true → P c.1 j)
    (hs : ∀ e j, At s.seen e j → P e j) {a : Array Nat}
    (ha : (search next ⟨succs, hn⟩ s).seen = a) :
    a.size = s.seen.size ∧ (∀ e j, At a e j → P e j) ∧ (∀ e j, At s.seen e j → At a e j) ∧
      ∀ e j, At a e j → ∃ w, w.testBit j = true ∧ ∀ c, c ∈ succs e w → Has a c := by
  fun_induction search next ⟨succs, hn⟩ s with
  | case1 seen pend todo h e w ih =>
    have g := Found.gets_addAll (ok.pop h) (succs e w)
    rw [← hn] at g
    generalize next e w _ = t at g ih ha
    have mono : ∀ c, Has seen c → Has t.seen c := fun c hc hlt j hj hb =>
      (g.seen _ _).2 (.inl (hc (g.size ▸ hlt) j hj hb))
    have ⟨size, sound, old, closed⟩ := ih g.ok (fun e' j hj => ?_) (by simpa [g.size] using hP)
      (fun e' j hj => ?_) ha
    · exact ⟨size.trans g.size, sound, fun e' j hj => old e' j ((g.seen e' j).2 (.inl hj)), closed⟩
    · refine (g.pend e' j hj).elim (fun hj => ?_) .inl
      refine (hc e' j hj).elim (fun hp => ?_) fun ⟨v, hv, hc⟩ =>
        .inr ⟨v, hv, fun c h => mono c (hc c h)⟩
      by_cases he : e = e'
      · subst he
        exact .inr ⟨w, hp, fun c hc hlt j hj hb =>
          (g.seen _ _).2 (.inr ⟨g.size ▸ hlt, hj, c, hc, rfl, hb⟩)⟩
      · exact .inl (g.keep e' j (by rwa [At, rd_wr, if_neg fun h => he h.1]))
    · rcases (g.seen e' j).1 hj with hj | ⟨hlt, hW, c, hc, rfl, hb⟩
      · exact hs e' j hj
      · exact hP e w (fun j hj => hs e j (ok.sub e j hj)) c hc hlt j hW hb
  | case2 s h =>
    subst ha
    refine ⟨rfl, hs, fun _ _ => id, fun e j h => (hc e j h).resolve_left fun hp => ?_⟩
    have ⟨i, hi, _⟩ := Array.mem_iff_getElem.1 (ok.todo e (ne_zero_iff_bit.2 ⟨j, hp⟩))
    omega

theorem Found.empty_ok (m : Nat) : (Found.empty m).Ok where
  size := by simp [empty]
  sub e j h := by simp [empty, At, rd_replicate] at h
  todo e h := by simp [empty, rd_replicate] at h

/-- The same for a search that starts with the nodes `seeds` in `m` words. -/
theorem search_seeds {next : Nat → Nat → Found → Found} {succs : Nat → Nat → List (Nat × Nat)}
    (hn : ∀ e w s, next e w s = s.addAll (succs e w)) {P : Nat → Nat → Prop} {m : Nat}
    {seeds : List (Nat × Nat)}
    (hs : ∀ c, c ∈ seeds → c.1 < m → ∀ j, j < W → c.2.testBit j = true → P c.1 j)
    (hP : ∀ e w, (∀ j, w.testBit j = true → P e j) →
      ∀ c, c ∈ succs e w → c.1 < m → ∀ j, j < W → c.2.testBit j = true → P c.1 j)
    {a : Array Nat} (ha : (search next ⟨succs, hn⟩ ((Found.empty m).addAll seeds)).seen = a) :
    a.size = m ∧ (∀ e j, At a e j → P e j) ∧ (∀ c, c ∈ seeds → Has a c) ∧
      ∀ e j, At a e j → ∃ w, w.testBit j = true ∧ ∀ c, c ∈ succs e w → Has a c := by
  have g := Found.gets_addAll (Found.empty_ok m) seeds
  have hm : (Found.empty m).seen.size = m := by simp [Found.empty]
  have h0 : ∀ e j, ¬ At (Found.empty m).seen e j := by simp [Found.empty, At, rd_replicate]
  generalize (Found.empty m).addAll seeds = s at g ha
  have hsize := g.size.trans hm
  have ⟨size, sound, old, closed⟩ := search_spec (P := P) hn g.ok
    (fun e j hj => .inl ((g.pend e j hj).resolve_left (h0 e j))) (by rwa [hsize])
    (fun e j hj => ?_) ha
  · exact ⟨size.trans hsize, sound, fun c hc hlt j hj hb => old _ _ <|
      (g.seen _ _).2 (.inr ⟨by omega, hj, c, hc, rfl, hb⟩), closed⟩
  · obtain ⟨hlt, hW, c, hc, rfl, hb⟩ := ((g.seen e j).1 hj).resolve_left (h0 e j)
    exact hs c hc (hm ▸ hlt) j hW hb

/-! ## Alpha's graph -/

/-- The origins that matter have numbers. Origin `i` at point `p` is bit `i % 63` of word
`i / 63 * n + p`. -/
structure Graph where
  /-- number of points -/
  n : Nat
  /-- the nodes whose origin is live at their point -/
  live : Array Nat
  /-- bit `i % 63` of `fwd[i / 63]`: what is in origin `i` may move to the next point -/
  fwd : Array Nat
  /-- the same for the previous point -/
  bwd : Array Nat
  /-- next points -/
  after : Adj
  /-- previous points -/
  before : Adj
  /-- subsets that hold at every point -/
  all : Adj
  /-- the other subsets, by point: `src[r]` is a subset of `dst[r]` -/
  rows : Index
  src : Array Nat
  dst : Array Nat

/-- Add origin `i` at point `p`. -/
@[inline] def Found.mark (s : Found) (n i p : Nat) : Found :=
  s.add (i / W * n + p) (rd pow2 (i % W))

/-- Add the successors of the nodes `w` of word `e`. -/
def Graph.next (g : Graph) (e w : Nat) (s : Found) : Found :=
  let c := e / g.n
  let p := e % g.n
  let v := w &&& rd g.fwd c
  let s := g.after.toIndex.fold p (fun s r =>
    let q := c * g.n + rd g.after.val r
    s.add q (v &&& rd g.live q)) s
  let v := w &&& rd g.bwd c &&& rd g.live e
  let s := g.before.toIndex.fold p (fun s r => s.add (c * g.n + rd g.before.val r) v) s
  let s := g.rows.fold p (fun s r =>
    if rd g.src r / W = c ∧ bitAt w (rd g.src r % W) = true then s.mark g.n (rd g.dst r) p else s) s
  foldBits (fun s i => g.all.toIndex.fold i (fun s r => s.mark g.n (rd g.all.val r) p) s)
    (c * W) w s

/-- What `next` adds. Specification only. -/
def Graph.succs (g : Graph) (e w : Nat) : List (Nat × Nat) :=
  let c := e / g.n
  let p := e % g.n
  let node i := (i / W * g.n + p, rd pow2 (i % W))
  (g.after.list p).map (fun q => (c * g.n + q, w &&& rd g.fwd c &&& rd g.live (c * g.n + q))) ++
  (g.before.list p).map (fun q => (c * g.n + q, w &&& rd g.bwd c &&& rd g.live e)) ++
  ((g.rows.rows p).filter fun r => rd g.src r / W = c ∧ bitAt w (rd g.src r % W) = true).map
    (fun r => node (rd g.dst r)) ++
  (bitsFrom (c * W) w).flatMap fun i => (g.all.list i).map node

theorem Graph.next_eq (g : Graph) (e w : Nat) (s : Found) :
    g.next e w s = s.addAll (g.succs e w) := by
  simp only [Graph.next, Graph.succs, Found.mark, Found.addAll, Index.fold_eq, foldBits_eq,
    List.foldl_append, List.foldl_map, List.foldl_filter, List.foldl_flatMap, Adj.list,
    decide_eq_true_eq]

/-! ### The graph of the facts -/

variable {f : Facts} {d : Directions} {g : Graph} {ks : Array Nat}

/-- `g` is the graph of the facts for the origins `ks`. -/
structure Graph.Is (g : Graph) (f : Facts) (d : Directions) (ks : Array Nat) : Prop where
  n : g.n = f.nPoints
  size : ∀ i p, i < ks.size → p < g.n → i / W * g.n + p < g.live.size
  live : ∀ i p, i < ks.size → p < g.n →
    (At g.live (i / W * g.n + p) (i % W) ↔ Spec.OriginLiveOnEntry f (rd ks i) p)
  fwd : ∀ i, i < ks.size → (At g.fwd (i / W) (i % W) ↔
    (d.backward_only.Has (rd ks i) → f.universal_region.Has (rd ks i)))
  bwd : ∀ i, i < ks.size → (At g.bwd (i / W) (i % W) ↔
    ¬ d.forward_only.Has (rd ks i) ∧ ¬ f.universal_region.Has (rd ks i))
  after : ∀ p q, q ∈ g.after.list p ↔ f.cfg_edge.Has p q
  before : ∀ p q, q ∈ g.before.list p ↔ f.cfg_edge.Has q p
  points : ∀ p q, f.cfg_edge.Has p q → p < g.n ∧ q < g.n
  subset : ∀ i j p, p < g.n →
    ((j ∈ g.all.list i ∨ ∃ r, r ∈ g.rows.rows p ∧ rd g.src r = i ∧ rd g.dst r = j) ↔
      i ≠ j ∧ i < ks.size ∧ j < ks.size ∧ Spec.SubsetBase f (rd ks i) (rd ks j) p)

theorem div_row {a n p : Nat} (hp : p < n) : (a * n + p) / n = a ∧ (a * n + p) % n = p := by
  have hn : 0 < n := Nat.zero_lt_of_lt hp
  rw [Nat.mul_comm]
  exact ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hp, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]⟩

theorem mod_W (i : Nat) : i % W < W := Nat.mod_lt _ (by decide)

/-- The bit of origin `i`. -/
theorem testBit_bit {i j : Nat} : (rd pow2 (i % W)).testBit j = true ↔ j = i % W := by
  rw [testBit_pow2]; exact and_iff_right (mod_W i)

/-- The successors of the nodes `w` of word `e`: at the next points, at the previous points, and
along the two kinds of subsets. -/
theorem Graph.mem_succs {e w : Nat} {x : Nat × Nat} : x ∈ g.succs e w ↔
    (∃ q, q ∈ g.after.list (e % g.n) ∧
      (e / g.n * g.n + q, w &&& rd g.fwd (e / g.n) &&& rd g.live (e / g.n * g.n + q)) = x) ∨
    (∃ q, q ∈ g.before.list (e % g.n) ∧
      (e / g.n * g.n + q, w &&& rd g.bwd (e / g.n) &&& rd g.live e) = x) ∨
    (∃ r, r ∈ g.rows.rows (e % g.n) ∧ rd g.src r / W = e / g.n ∧
      w.testBit (rd g.src r % W) = true ∧
      (rd g.dst r / W * g.n + e % g.n, rd pow2 (rd g.dst r % W)) = x) ∨
    ∃ j i, w.testBit j = true ∧ i ∈ g.all.list (e / g.n * W + j) ∧
      (i / W * g.n + e % g.n, rd pow2 (i % W)) = x := by
  simp only [Graph.succs, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    mem_bitsFrom, bitAt_eq, decide_eq_true_eq, or_assoc]
  grind

/-- Node `j` of word `e` stands for an origin that contains loan `l` at a point. -/
def Reached (f : Facts) (d : Directions) (n : Nat) (ks : Array Nat) (l e j : Nat) : Prop :=
  ∃ i p, i < ks.size ∧ p < n ∧ e = i / W * n + p ∧ j = i % W ∧ Reaches f d l (rd ks i) p

/-- Every step in the graph follows one of the rules. -/
theorem Graph.Is.step (hg : g.Is f d ks) {l e w : Nat}
    (hw : ∀ j, w.testBit j = true → Reached f d g.n ks l e j) {x : Nat × Nat}
    (hx : x ∈ g.succs e w) {j : Nat} (hj : x.2.testBit j = true) :
    Reached f d g.n ks l x.1 j := by
  rcases Graph.mem_succs.1 hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨r, hr, hc, hb, rfl⟩ |
    ⟨j', i', hb, hi', rfl⟩
  · simp only [Nat.testBit_and, Bool.and_eq_true] at hj
    obtain ⟨i, p, hi, hp, rfl, rfl, h⟩ := hw j hj.1.1
    simp only [div_row hp] at hq hj ⊢
    have he := (hg.after p q).1 hq
    have hqn := (hg.points p q he).2
    exact ⟨i, q, hi, hqn, rfl, rfl,
      .forward h he ((hg.live i q hi hqn).1 hj.2) ((hg.fwd i hi).1 hj.1.2)⟩
  · simp only [Nat.testBit_and, Bool.and_eq_true] at hj
    obtain ⟨i, p, hi, hp, rfl, rfl, h⟩ := hw j hj.1.1
    simp only [div_row hp] at hq hj ⊢
    have he := (hg.before p q).1 hq
    have ⟨hf, hu⟩ := (hg.bwd i hi).1 hj.1.2
    exact ⟨i, q, hi, (hg.points q p he).1, rfl, rfl,
      .backward h he ((hg.live i p hi hp).1 hj.2) hf hu⟩
  · obtain ⟨i, p, hi, hp, rfl, hm, h⟩ := hw _ hb
    simp only [div_row hp] at hr hc ⊢
    have ⟨_, _, hd, hs⟩ := (hg.subset _ _ p hp).1 (.inr ⟨r, hr, rfl, rfl⟩)
    have hi : rd g.src r = i := by rw [← Nat.div_add_mod i W, ← hc, ← hm, Nat.div_add_mod]
    exact ⟨_, p, hd, hp, rfl, testBit_bit.1 hj, .subset h (hi ▸ hs)⟩
  · obtain ⟨i, p, hi, hp, rfl, rfl, h⟩ := hw _ hb
    simp only [div_row hp, Nat.div_add_mod' i W] at hi' ⊢
    have ⟨_, _, hd, hs⟩ := (hg.subset _ _ p hp).1 (.inl hi')
    exact ⟨_, p, hd, hp, rfl, testBit_bit.1 hj, .subset h hs⟩

/-- Nodes closed under the steps of the graph contain whatever the rules derive, if they contain
the origins where the loan is issued. `hk`: a loan gets into the origins `ks` through them only. -/
theorem Graph.Is.complete (hg : g.Is f d ks) {l : Nat} {a : Array Nat} (ha : a.size = g.live.size)
    (hs : ∀ i p, i < ks.size → f.loan_issued_at.Has (rd ks i) l p →
      At a (i / W * g.n + p) (i % W))
    (hp : ∀ o p, f.loan_issued_at.Has o l p → p < g.n)
    (hc : ∀ e j, At a e j → ∃ w, w.testBit j = true ∧ ∀ c, c ∈ g.succs e w → Has a c)
    (hk : ∀ o1 o2 p, Reaches f d l o1 p → Spec.SubsetBase f o1 o2 p → o2 ∈ ks → o1 ∈ ks)
    {o p : Nat} (h : Reaches f d l o p) :
    p < g.n ∧ ∀ i, i < ks.size → rd ks i = o → At a (i / W * g.n + p) (i % W) := by
  induction h with
  | issue h => exact ⟨hp _ _ h, fun i hi hio => hs i _ hi (hio ▸ h)⟩
  | @subset o1 o2 p h he ih =>
    refine ⟨ih.1, fun j hj hjo => ?_⟩
    obtain ⟨i, hi, hio⟩ := mem_iff_rd.1 (hk _ _ _ h he (mem_iff_rd.2 ⟨j, hj, hjo⟩))
    have hai := ih.2 i hi hio
    by_cases hij : i = j
    · exact hij ▸ hai
    obtain ⟨w, hw, hc⟩ := hc _ _ hai
    simp only [Graph.mem_succs, div_row ih.1] at hc
    subst hio hjo
    refine hc (j / W * g.n + p, rd pow2 (j % W)) ?_ (ha ▸ hg.size j p hj ih.1) (j % W) (mod_W j)
      (testBit_bit.2 rfl)
    rcases (hg.subset i j p ih.1).2 ⟨hij, hi, hj, he⟩ with h | ⟨r, hr, rfl, rfl⟩
    · exact .inr (.inr (.inr ⟨i % W, j, hw, by rwa [Nat.div_add_mod' i W], rfl⟩))
    · exact .inr (.inr (.inl ⟨r, hr, rfl, hw, rfl⟩))
  | @forward o p q h he hl hd ih =>
    have hq := (hg.points _ _ he).2
    refine ⟨hq, fun i hi hio => ?_⟩
    obtain ⟨w, hw, hc⟩ := hc _ _ (ih.2 i hi hio)
    simp only [Graph.mem_succs, div_row ih.1] at hc
    subst hio
    refine hc _ (.inl ⟨q, (hg.after p q).2 he, rfl⟩) (ha ▸ hg.size i q hi hq) _ (mod_W i) ?_
    simp only [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨hw, (hg.fwd i hi).2 hd⟩, (hg.live i q hi hq).2 hl⟩
  | @backward o p q h he hl hd hu ih =>
    have hp := (hg.points _ _ he).1
    refine ⟨hp, fun i hi hio => ?_⟩
    obtain ⟨w, hw, hc⟩ := hc _ _ (ih.2 i hi hio)
    simp only [Graph.mem_succs, div_row ih.1] at hc
    subst hio
    refine hc _ (.inr (.inl ⟨p, (hg.before q p).2 he, rfl⟩)) (ha ▸ hg.size i p hi hp) _ (mod_W i) ?_
    simp only [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨hw, (hg.bwd i hi).2 ⟨hd, hu⟩⟩, (hg.live i q hi ih.1).2 hl⟩

/-- Alpha's graph has fewer edges than the static one. -/
theorem Reaches.loanReach {l o p : Nat} (h : Reaches f d l o p) : Theory.LoanReach f l o := by
  induction h with
  | issue h => exact ⟨_, _, h, .refl⟩
  | subset _ he ih => exact ih.trans (.step .refl ⟨_, he⟩)
  | forward _ _ _ _ ih => exact ih
  | backward _ _ _ _ _ ih => exact ih

/-! ### Where a loan is live -/

/-- The nodes that loan number `j` reaches from where it is issued. `ix` lists the rows of `I` by
loan. -/
def Graph.reach (g : Graph) (I : Exact.Issues) (ix : Index) (j : Nat) : Array Nat :=
  (search g.next ⟨_, g.next_eq⟩ (ix.fold j (fun s r => s.mark g.n (rd I.io r) (rd I.ip r))
    (Found.empty g.live.size))).seen

/-- `a[e % n] |= v` for every word `e` in which `x` and `y` have a bit in common. -/
def hits (x y : Array Nat) (n v e : Nat) (a : Array Nat) : Array Nat :=
  if h : e < x.size then
    hits x y n v (e + 1) (if x[e] &&& rd y e = 0 then a else orAt a (e % n) v)
  else a
termination_by x.size - e

/-- Bit `j` of `a[p]` for every point `p` where loan number `lo + j` is live. -/
def Graph.liveness (g : Graph) (I : Exact.Issues) (ix : Index) (lo hi j : Nat) (a : Array Nat) :
    Array Nat :=
  if lo + j < hi then
    g.liveness I ix lo hi (j + 1) (hits (g.reach I ix (lo + j)) g.live g.n (rd pow2 j) 0 a)
  else a
termination_by hi - (lo + j)

variable {I : Exact.Issues} {kx lx ls : Array Nat}

/-- What the search needs to know about its input. -/
structure Setup (g : Graph) (f : Facts) (d : Directions) (ks ls : Array Nat) (I : Exact.Issues)
    (ix : Index) : Prop where
  graph : g.Is f d ks
  /-- the rows of loan number `j` are where it is issued -/
  issue : ∀ j i p, j < ls.size → ((∃ r, r ∈ ix.rows j ∧ rd I.io r = i ∧ rd I.ip r = p) ↔
    i < ks.size ∧ f.loan_issued_at.Has (rd ks i) (rd ls j) p)
  point : ∀ o l p, f.loan_issued_at.Has o l p → p < g.n
  /-- a loan gets into the origins `ks` through them only -/
  inner : ∀ j o1 o2 p, j < ls.size → Reaches f d (rd ls j) o1 p → Spec.SubsetBase f o1 o2 p →
    o2 ∈ ks → o1 ∈ ks
  /-- and they are all that matter -/
  live : ∀ j o p, j < ls.size → Reaches f d (rd ls j) o p → Spec.OriginLiveOnEntry f o p → o ∈ ks

variable {ix : Index} {cfg : Edges}

/-- `reach` finds exactly the origins and points of the rules. -/
theorem Setup.reach (h : Setup g f d ks ls I ix) {j : Nat} (hj : j < ls.size) :
    (∀ e b, At (g.reach I ix j) e b → Reached f d g.n ks (rd ls j) e b) ∧
      ∀ i p, i < ks.size → Reaches f d (rd ls j) (rd ks i) p →
        At (g.reach I ix j) (i / W * g.n + p) (i % W) := by
  have hg := h.graph
  have ⟨size, sound, seeds, closed⟩ := search_seeds (P := Reached f d g.n ks (rd ls j))
    (m := g.live.size) (a := g.reach I ix j) (seeds := (ix.rows j).map fun r =>
      (rd I.io r / W * g.n + rd I.ip r, rd pow2 (rd I.io r % W)))
    g.next_eq (fun c hc _ b _ hb => ?_)
    (fun e w hw c hc _ b _ hb => hg.step hw hc hb)
    (by simp only [Graph.reach, Index.fold_eq, Found.addAll, Found.mark, List.foldl_map])
  · refine ⟨sound, fun i p hi hr => ?_⟩
    refine (hg.complete size (fun i p hi hp => ?_) (h.point · _) closed
      (h.inner j · · · hj) hr).2 i hi rfl
    obtain ⟨r, hr, rfl, rfl⟩ := (h.issue j i p hj).2 ⟨hi, hp⟩
    exact seeds _ (List.mem_map.2 ⟨r, hr, rfl⟩) (size ▸ hg.size _ _ hi (h.point _ _ _ hp)) _
      (mod_W _) (testBit_bit.2 rfl)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    have ⟨hi, hp⟩ := (h.issue j _ _ hj).1 ⟨r, hr, rfl, rfl⟩
    exact ⟨_, _, hi, h.point _ _ _ hp, rfl, testBit_bit.1 hb, .issue hp⟩

theorem size_hits (x y : Array Nat) (n v e : Nat) (a : Array Nat) :
    (hits x y n v e a).size = a.size := by
  fun_induction hits x y n v e a with
  | case1 e a h ih =>
    simp only [dite_eq_ite] at ih
    rw [ih]; split <;> simp [size_orAt]
  | case2 => rfl

theorem testBit_hits {x y a : Array Nat} {n v e p b : Nat} : At (hits x y n v e a) p b ↔ At a p b ∨
    p < a.size ∧ v.testBit b = true ∧ ∃ e', e ≤ e' ∧ e' % n = p ∧ ∃ j, At x e' j ∧ At y e' j := by
  fun_induction hits x y n v e a with
  | case1 e a h ih =>
    simp only [dite_eq_ite] at ih
    have key : ¬ x[e] &&& rd y e = 0 ↔ ∃ j, At x e j ∧ At y e j := by
      rw [← rd_eq_getElem h]
      exact ne_zero_iff_bit.trans (exists_congr fun j => by rw [Nat.testBit_and, Bool.and_eq_true])
    rw [ih]
    have hle : ∀ e', e ≤ e' ↔ e = e' ∨ e + 1 ≤ e' := by omega
    simp only [hle, or_and_right, exists_or, exists_eq_left']
    split
    · next h0 => rw [← key]; simp [h0]
    · next h0 =>
      rw [← key, size_orAt, At, rd_orAt]
      simp only [h0, not_false_eq_true, and_true]
      split
      · next hp => obtain ⟨rfl, hp⟩ := hp; simp only [Nat.testBit_or, Bool.or_eq_true, At]; grind
      · next hp => grind
  | case2 e a h =>
    refine ⟨.inl, fun h' => h'.elim id fun ⟨_, _, e', he, _, j, hj, _⟩ => ?_⟩
    simp [At, rd_of_ge (show x.size ≤ e' by omega)] at hj

/-- Points where a loan is live, read off the nodes that it reaches. -/
theorem Setup.common (h : Setup g f d ks ls I ix) {j p : Nat} (hj : j < ls.size) (hp : p < g.n) :
    (∃ e, 0 ≤ e ∧ e % g.n = p ∧ ∃ b, At (g.reach I ix j) e b ∧ At g.live e b) ↔
      Live f d (rd ls j) p := by
  have ⟨sound, complete⟩ := h.reach hj
  constructor
  · rintro ⟨e, _, rfl, b, ha, hl⟩
    obtain ⟨i, p, hi, hq, rfl, rfl, hr⟩ := sound e b ha
    rw [(div_row hq).2]
    exact ⟨_, hr, (h.graph.live i p hi hq).1 hl⟩
  · rintro ⟨o, hr, hl⟩
    obtain ⟨i, hi, rfl⟩ := mem_iff_rd.1 (h.live j o p hj hr hl)
    exact ⟨_, Nat.zero_le _, (div_row hp).2, _, complete i p hi hr, (h.graph.live i p hi hp).2 hl⟩

/-- `liveness` marks the points where the loans of the group are live. -/
theorem Setup.testBit_live (h : Setup g f d ks ls I ix) {lo hi j p b : Nat} {a : Array Nat}
    (hhi : hi ≤ ls.size) (ha : a.size = g.n) : At (g.liveness I ix lo hi j a) p b ↔ At a p b ∨
      p < g.n ∧ j ≤ b ∧ b < W ∧ lo + b < hi ∧ Live f d (rd ls (lo + b)) p := by
  fun_induction Graph.liveness g I ix lo hi j a with
  | case1 j a hj ih =>
    rw [ih (by rw [size_hits, ha]), testBit_hits, testBit_pow2, ha]
    by_cases hp : p < g.n
    · rw [h.common (by omega) hp]
      have hle : j ≤ b ↔ j = b ∨ j + 1 ≤ b := by omega
      grind
    · simp [hp]
  | case2 j a hj => grind

/-! ## The scope of a loan -/

/-- `z[q] |= tr y[p] p q` for every edge `p -> q`: a single step. -/
@[specialize] def once (g : Edges) (tr : Nat → Nat → Nat → Nat) (y : Array Nat) (i : Nat)
    (z : Array Nat) : Array Nat :=
  if h : i < g.src.size then
    let p := g.src[i]
    let q := rd g.dst i
    once g tr y (i + 1) (orAt z q (tr (rd y p) p q))
  else z
termination_by g.src.size - i

/-- Follow the loans from the points where they are `issued` as long as they are live and not
killed. A loan comes into scope at the next points. -/
def scope (cfg : Edges) (issued kill live : Array Nat) : Array Nat :=
  cfg.flow (fun v p q => andNot v (rd kill p) &&& rd live q) (by shrinks)
    (once cfg (fun v p q => andNot v (rd kill p) &&& rd live q) issued 0
      (Array.replicate issued.size 0))

/-- Bit `j` of entry `p`: alpha reports loan `ls[lo + j]`, for `lo + j < hi`, at `p`. -/
def errors? (f : Facts) (cfg : Edges) (g : Graph) (I : Exact.Issues) (ix : Index) (ls : Array Nat)
    (lo hi : Nat) : Option (Array Nat) := do
  let n := f.nPoints
  let unit := unitBits ls lo hi 0 (Array.replicate f.nLoans 0)
  let issued ← f.loan_issued_at.fold? f.nOrigins f.nLoans n
    (fun a _ l p => orAt a p (rd unit l)) (Array.replicate n 0)
  let kill ← f.loan_killed_at.scatter? f.nLoans n unit (Array.replicate n 0)
  let inv ← f.loan_invalidated_at.gather? n f.nLoans unit (Array.replicate n 0)
  let live := g.liveness I ix lo hi 0 (Array.replicate n 0)
  return (scope cfg issued kill live).mapIdx fun p v => v &&& rd inv p

theorem testBit_once {cfg : Edges} {n : Nat} {R : Nat → Nat → Prop} (hg : cfg.Is n n R)
    {tr : Nat → Nat → Nat → Nat} {y : Array Nat} {q b : Nat} :
    At (once cfg tr y 0 (Array.replicate n 0)) q b ↔
      ∃ p, R p q ∧ (tr (rd y p) p q).testBit b = true := by
  have key : ∀ i z, z.size = n → (At (once cfg tr y i z) q b ↔ At z q b ∨ ∃ e, i ≤ e ∧
      e < cfg.src.size ∧ rd cfg.dst e = q ∧
        (tr (rd y (rd cfg.src e)) (rd cfg.src e) q).testBit b = true) := by
    intro i z hz
    fun_induction once cfg tr y i z with
    | case1 i z h p q' ih =>
      have hq := (hg.bound _ _ ((hg.edge _ _).1 ⟨i, h, rfl, rfl⟩)).2
      have hp : p = rd cfg.src i := (rd_eq_getElem h).symm
      have hle : ∀ e, i ≤ e ↔ i = e ∨ i + 1 ≤ e := by omega
      rw [ih (by rw [size_orAt, hz])]
      simp only [hle, or_and_right, exists_or, exists_eq_left', At, rd_orAt, hz, h, true_and]
      split
      · next hq' => simp only [Nat.testBit_or, Bool.or_eq_true]; grind
      · next hq' => grind
    | case2 i z h => grind
  rw [key 0 _ (by simp)]
  simp only [At, rd_replicate, ite_self, Nat.zero_testBit, Bool.false_eq_true, false_or, ← hg.edge]
  constructor
  · rintro ⟨e, _, he, rfl, h⟩; exact ⟨_, ⟨e, he, rfl, rfl⟩, h⟩
  · rintro ⟨_, ⟨e, he, rfl, rfl⟩, h⟩; exact ⟨e, Nat.zero_le _, he, rfl, h⟩

theorem size_once (cfg : Edges) (tr : Nat → Nat → Nat → Nat) (y : Array Nat) (i : Nat)
    (z : Array Nat) : (once cfg tr y i z).size = z.size := by
  fun_induction once cfg tr y i z <;> simp_all [size_orAt]

theorem size_scope {cfg : Edges} {issued kill live : Array Nat} :
    (scope cfg issued kill live).size = issued.size := by
  rw [scope, Edges.size_flow, size_once, Array.size_replicate]

/-- Bit `b` belongs to loan `l`, or to no loan if `c` is false. -/
theorem testBit_scope {n : Nat} (hcfg : cfg.Is n n f.cfg_edge.Has) {issued kill live : Array Nat}
    (hn : issued.size = n) {l p b : Nat} {c : Prop}
    (hi : ∀ p, At issued p b ↔ c ∧ ∃ o, f.loan_issued_at.Has o l p)
    (hk : c → ∀ p, At kill p b ↔ f.loan_killed_at.Has l p)
    (hl : c → ∀ p, At live p b ↔ p < n ∧ Live f d l p) :
    At (scope cfg issued kill live) p b ↔ c ∧ InScope f d l p := by
  have htr : ∀ v p q b, (andNot v (rd kill p) &&& rd live q).testBit b = true ↔
      v.testBit b = true ∧ ¬ At kill p b ∧ At live q b := by
    intro v p q b
    simp only [Nat.testBit_and, testBit_andNot, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true, and_assoc]
  have hs : ∀ q, At (once cfg (fun v p q => andNot v (rd kill p) &&& rd live q) issued 0
      (Array.replicate n 0)) q b ↔ ∃ p, f.cfg_edge.Has p q ∧
        (c ∧ ∃ o, f.loan_issued_at.Has o l p) ∧ ¬ At kill p b ∧ At live q b := fun q => by
    rw [testBit_once hcfg]
    exact exists_congr fun p => by rw [htr, ← hi]
  rw [scope, hn, At, Edges.flow_spec hcfg (by rw [size_once, Array.size_replicate]) htr]
  constructor
  · intro h
    induction h with
    | seed h =>
      obtain ⟨p, he, ⟨hc, o, hi⟩, h1, h2⟩ := (hs _).1 h
      exact ⟨hc, .issue hi (mt (hk hc p).2 h1) he ((hl hc _).1 h2).2⟩
    | step _ _ h _ ih =>
      exact ⟨ih.1, .step ih.2 (mt (hk ih.1 _).2 h.2.1) h.1 ((hl ih.1 _).1 h.2.2).2⟩
  · rintro ⟨hc, h⟩
    induction h with
    | issue hi h1 he h2 =>
      exact .seed ((hs _).2 ⟨_, he, ⟨hc, _, hi⟩, mt (hk hc _).1 h1,
        (hl hc _).2 ⟨(hcfg.bound _ _ he).2, h2⟩⟩)
    | step _ h1 he h2 ih =>
      exact .step ih trivial
        ⟨he, mt (hk hc _).1 h1, (hl hc _).2 ⟨(hcfg.bound _ _ he).2, h2⟩⟩ trivial

theorem at_mapIdx {x y : Array Nat} {p b : Nat} :
    At (x.mapIdx fun i v => v &&& rd y i) p b ↔ At x p b ∧ At y p b := by
  have e : rd (x.mapIdx fun i v => v &&& rd y i) p = rd x p &&& rd y p := by
    simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
    cases x[p]? <;> simp
  rw [At, e, Nat.testBit_and, Bool.and_eq_true]

/-- **What `errors?` computes**: the errors that alpha reports for a group of loans. -/
theorem errors?_some (h : Setup g f d ks ls I ix) (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    {lo hi : Nat} (hhi : hi ≤ ls.size) {x : Array Nat}
    (hx : errors? f cfg g I ix ls lo hi = some x) : x.size = f.nPoints ∧ ∀ p b, At x p b ↔
      b < W ∧ lo + b < hi ∧ LoanError f d (rd ls (lo + b)) p := by
  simp only [errors?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hx
  obtain ⟨issued, hi', kill, hk, inv, hv, rfl⟩ := hx
  have ⟨size, inI, atIssued⟩ := Filter.fold?_orAt_some hi'
  have ⟨_, inK, atKill⟩ := Rel2.scatter?_some hk
  have ⟨_, inV, atInv⟩ := Rel2.gather?_some hv
  refine ⟨by rw [Array.size_mapIdx, size_scope, size], fun p b => ?_⟩
  have atLive := fun q => h.testBit_live (lo := lo) (j := 0) (p := q) (b := b) hhi
    (a := Array.replicate f.nPoints 0) (by rw [Array.size_replicate, h.graph.n])
  simp only [At, rd_replicate, ite_self, Nat.zero_testBit, Bool.false_eq_true, false_or,
    Array.size_replicate, Filter.testBit_unit, Paths.Member, Nat.zero_le, true_and, h.graph.n]
    at atIssued atKill atInv atLive
  rw [at_mapIdx, testBit_scope hcfg size (l := rd ls (lo + b)) (d := d) (c := b < W ∧ lo + b < hi)
    (fun p => ?_) (fun hc p => ?_) (fun hc p => ?_)]
  · simp only [LoanError, At, atInv]; grind
  · simp only [At, atIssued]; grind
  · simp only [At, atKill]; grind
  · simp only [At, atLive]; grind

/-! ## Tables for more than 63 items -/

/-- `part lo hi` says something about the items `lo ..< hi`, at most 63, at each of `n` points. This
puts the parts for `0 ..< m` one after the other: item `i` at point `p` is bit `i % 63` of word
`i / 63 * n + p`. -/
@[specialize] def parts? (part : Nat → Nat → Option (Array Nat)) (m lo : Nat) (out : Array Nat) :
    Option (Array Nat) :=
  if lo < m then
    match part lo (min (lo + W) m) with
    | some x => parts? part m (lo + W) (out ++ x)
    | none => none
  else some out
termination_by m - lo
decreasing_by simp only [W]; omega

/-- `out` has the items below `m`. -/
structure Table (out : Array Nat) (n m : Nat) (Q : Nat → Nat → Prop) : Prop where
  size : ∀ i p, i < m → p < n → i / W * n + p < out.size
  item : ∀ i p, i < m → p < n → (At out (i / W * n + p) (i % W) ↔ Q i p)

theorem rd_append (a b : Array Nat) (i : Nat) :
    rd (a ++ b) i = if i < a.size then rd a i else rd b (i - a.size) := by
  simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_append]; split <;> rfl

theorem parts?_some {part : Nat → Nat → Option (Array Nat)} {n m : Nat} {Q : Nat → Nat → Prop}
    (hpart : ∀ lo hi x, hi ≤ m → part lo hi = some x → x.size = n ∧
      ∀ p b, b < W → lo + b < hi → p < n → (At x p b ↔ Q (lo + b) p))
    {out : Array Nat} (h : parts? part m 0 #[] = some out) : Table out n m Q := by
  suffices key : ∀ c lo out', lo = c * W → out'.size = c * n →
      (∀ i p, i < lo → i < m → p < n → (At out' (i / W * n + p) (i % W) ↔ Q i p)) →
      parts? part m lo out' = some out → Table out n m Q from
    key 0 0 #[] (by simp) (by simp) (by omega) h
  intro c lo out' hc hs hq h
  fun_induction parts? part m lo out' generalizing c with
  | case1 lo out' hlt x hx ih =>
    have ⟨hn, hx⟩ := hpart _ _ _ (Nat.min_le_right ..) hx
    refine ih (c + 1) (by rw [hc, Nat.add_mul, Nat.one_mul])
      (by rw [Array.size_append, hs, hn, Nat.add_mul, Nat.one_mul]) (fun i p hi him hp => ?_) h
    rw [At, rd_append, hs]
    by_cases hlo : i < lo
    · rw [if_pos (row_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; omega) hp)]
      exact hq i p hlo him hp
    · have hd : i / W = c := by rw [Nat.div_eq_iff (by decide)]; simp only [W] at *; omega
      have hm := Nat.div_add_mod' i W
      rw [hd, if_neg (by omega), Nat.add_sub_cancel_left]
      have hi : lo + i % W = i := by rw [hc, ← hd, hm]
      have := hx p (i % W) (mod_W i) (by have := mod_W i; omega) hp
      rwa [hi] at this
  | case2 => cases h
  | case3 lo out' hlt =>
    cases h
    have hi : ∀ i, i < m → i < lo := by omega
    exact ⟨fun i p him hp => hs ▸ row_lt
      (by rw [Nat.div_lt_iff_lt_mul (by decide)]; have := hi i him; omega) hp,
      fun i p him hp => hq i p (hi i him) him hp⟩

theorem parts?_none {part : Nat → Nat → Option (Array Nat)} {m lo : Nat} {out : Array Nat}
    (h : parts? part m lo out = none) : ∃ lo hi, part lo hi = none := by
  fun_induction parts? part m lo out with
  | case1 lo out hlt x hx ih => exact ih h
  | case2 lo out hlt hx => exact ⟨_, _, hx⟩
  | case3 lo out hlt => cases h

/-! ## All together -/

/-- One bit for each number below `k`, 63 in a word: is `t` zero at the item with this number? -/
def zeros (items t : Array Nat) : Array Nat :=
  (List.range items.size).foldl
    (fun a i => if rd t (rd items i) ≠ 0 then a else orAt a (i / W) (rd pow2 (i % W)))
    (Array.replicate ((items.size + W - 1) / W) 0)

/-- Mark the numbers of a list. -/
def markAll (l a : Array Nat) : Array Nat := l.foldl (fun a o => wr a o 1) a
/-- Take the marks of the numbers of a list away. -/
def unmarkAll (l a : Array Nat) : Array Nat := l.foldl (fun a o => wr a o 0) a

/-- The graph for the origins `ks`, whose numbers are in `kx`. -/
def graph? (f : Facts) (d : Directions) (cfg : Edges) (us ks kx : Array Nat) : Option Graph := do
  let n := f.nPoints
  let B ← f.base? kx
  let live ← parts? (fun lo hi =>
    Live.image? f cfg us (unitBits ks lo hi 0 (Array.replicate f.nOrigins 0))) ks.size 0 #[]
  let stay ← d.backward_only.column? (2 ^ 32)
  let stay := unmarkAll us (markAll stay (Array.replicate f.nOrigins 0))
  let back ← d.forward_only.column? (2 ^ 32)
  let back := markAll us (markAll back (Array.replicate f.nOrigins 0))
  return {
    n, live
    fwd := zeros ks stay
    bwd := zeros ks back
    after := Adj.build n cfg.src cfg.dst
    before := Adj.build n cfg.dst cfg.src
    all := Adj.build ks.size B.all.src B.all.dst
    rows := Index.build n B.src.size B.at_
    src := B.src
    dst := B.dst }

/-- `keep?` for a list that is not empty. -/
def keepSome? (f : Facts) (d : Directions) (errors : Array (Nat × Nat)) :
    Option (Array (Nat × Nat)) := do
  let n := f.nPoints
  let cfg ← f.cfg_edge.edges? n n
  let us ← f.universal_region.column? f.nOrigins
  let st ← f.static?
  let ls := support (errors.foldl (fun a r => wr a r.1 1) (Array.replicate f.nLoans 0)) 0 #[]
  let lx := number ls 0 (Array.replicate f.nLoans 0)
  let ks ← Exact.members? f st us ls lx #[]
  let kx := number ks 0 (Array.replicate f.nOrigins 0)
  let g ← graph? f d cfg us ks kx
  let I ← Exact.issues? f kx lx
  let ix := Index.build ls.size I.il.size I.il
  let bad ← parts? (errors? f cfg g I ix ls) ls.size 0 #[]
  return errors.filter fun r =>
    let j := rd lx r.1
    j ≠ 0 && r.2 < n && bitAt (rd bad ((j - 1) / W * n + r.2)) ((j - 1) % W)

/-- The pairs `(loan, point)` of the list that alpha reports, or `none` if an id in the facts is out
of range. -/
def keep? (f : Facts) (d : Directions) (errors : Array (Nat × Nat)) :
    Option (Array (Nat × Nat)) :=
  if errors.isEmpty then some errors else keepSome? f d errors

theorem at_zeros {items t : Array Nat} {i : Nat} (hi : i < items.size) :
    At (zeros items t) (i / W) (i % W) ↔ rd t (rd items i) = 0 := by
  have hlt : i / W < (items.size + W - 1) / W := by simp only [W]; omega
  rw [zeros, At, testBit_foldl_orAt_if (List.range items.size) (fun i => rd t (rd items i) ≠ 0)
    (fun i => i / W) (fun i => rd pow2 (i % W))]
  simp only [rd_replicate, ite_self, Nat.zero_testBit, Bool.false_eq_true, false_or,
    Array.size_replicate, hlt, true_and, List.mem_range, testBit_bit, Decidable.not_not]
  constructor
  · rintro ⟨i', _, h, hd, hm⟩
    have : i' = i := by rw [← Nat.div_add_mod i W, ← hd, hm, Nat.div_add_mod]
    exact this ▸ h
  · exact fun h => ⟨i, hi, h, rfl, rfl⟩

theorem rd_markAll {l a : Array Nat} {o : Nat} (ho : o < a.size) :
    rd (markAll l a) o = 0 ↔ rd a o = 0 ∧ o ∉ l := by
  have := rd_foldl_mark l.toList (fun _ => False) (fun o => o) a o
  simp only [if_false, not_false_eq_true, true_and, ho, exists_eq_right, Array.foldl_toList,
    Array.mem_toList_iff] at this
  rw [markAll]
  grind

theorem size_markAll (l a : Array Nat) : (markAll l a).size = a.size := by
  rw [markAll, ← Array.foldl_toList]
  exact size_foldl _ (fun a c => size_wr ..) a

theorem rd_unmarkAll {l a : Array Nat} {o : Nat} (ho : o < a.size) :
    rd (unmarkAll l a) o = 0 ↔ rd a o = 0 ∨ o ∈ l := by
  rw [unmarkAll, ← Array.foldl_toList, ← Array.mem_toList_iff]
  generalize l.toList = l
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih (by rwa [size_wr]), rd_wr, List.mem_cons]
    grind

/-- **`graph?` builds the graph of the facts.** -/
theorem graph?_some {us : Array Nat} (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) (hb : ∀ o, o ∈ ks → o < f.nOrigins)
    (hkx : ∀ o i, rd kx o = i + 1 ↔ i < ks.size ∧ rd ks i = o)
    (h : graph? f d cfg us ks kx = some g) : g.Is f d ks := by
  simp only [graph?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨B, hB, live, hlive, stay, hstay, back, hback, rfl⟩ := h
  have hstay := (Rel1.column?_some hstay).1
  have hback := (Rel1.column?_some hback).1
  have hB := (Facts.base?_some hB).1
  have hks : ∀ i, i < ks.size → rd ks i < f.nOrigins := fun i hi => hb _ (mem_iff_rd.2 ⟨i, hi, rfl⟩)
  have table : Table live f.nPoints ks.size fun i p => Spec.OriginLiveOnEntry f (rd ks i) p := by
    refine parts?_some (fun lo hi x hhi hx => ?_) hlive
    have ⟨size, hx⟩ := Live.image?_some hcfg hus hx
    refine ⟨size, fun p b hW hlt _ => ?_⟩
    simp only [At, hx, Filter.testBit_unit, Paths.Member]
    have := hks (lo + b) (by omega)
    grind
  refine ⟨rfl, table.size, table.item, fun i hi => ?_, fun i hi => ?_,
    fun p q => (Edges.mem_adj hcfg).2, fun p q => (Edges.mem_adj hcfg).1, hcfg.bound, ?_⟩
  · rw [at_zeros hi, rd_unmarkAll (by simpa [size_markAll] using hks i hi),
      rd_markAll (by simpa using hks i hi), hstay, hus]
    simp only [rd_replicate, ite_self, true_and]
    grind
  · rw [at_zeros hi, rd_markAll (by simpa [size_markAll] using hks i hi),
      rd_markAll (by simpa using hks i hi), hback, hus]
    simp [rd_replicate]
  · intro i j p hp
    have he := hB.edge i j p hp
    simp only [hkx] at he
    have hall : (∃ r : Nat, B.all.src[r]? = some i ∧ B.all.dst[r]? = some j) ↔ B.all.Edge i j := by
      refine exists_congr fun r => ?_
      have := hB.sizeAll
      simp only [Array.getElem?_eq_some_iff]
      constructor
      · rintro ⟨⟨h₁, e₁⟩, h₂, e₂⟩
        exact ⟨h₁, (rd_eq_getElem h₁).trans e₁, (rd_eq_getElem h₂).trans e₂⟩
      · rintro ⟨h₁, e₁, e₂⟩
        have h₂ : r < B.all.dst.size := by omega
        exact ⟨⟨h₁, (rd_eq_getElem h₁).symm.trans e₁⟩, h₂, (rd_eq_getElem h₂).symm.trans e₂⟩
    simp only [Adj.mem_list_build, hall, Index.mem_rows_build]
    grind

/-- What the readers and `members?` establish. -/
theorem setup {st cfg : Edges} {us : Array Nat} (hst : Filter.StaticIs f st)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u)
    (hub : ∀ u, f.universal_region.Has u → u < f.nOrigins)
    (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hlx : ∀ l j, rd lx l = j + 1 ↔ j < ls.size ∧ rd ls j = l)
    (hks : Exact.members? f st us ls lx #[] = some ks)
    (hg : graph? f d cfg us ks (number ks 0 (Array.replicate f.nOrigins 0)) = some g)
    (hI : Exact.issues? f (number ks 0 (Array.replicate f.nOrigins 0)) lx = some I) :
    Setup g f d ks ls I (Index.build ls.size I.il.size I.il) := by
  have hl : ∀ l, rd lx l ≠ 0 ↔ l ∈ ls := fun l => by
    rw [mem_iff_rd, ← exists_congr (hlx l)]
    exact ⟨Nat.exists_eq_succ_of_ne_zero, fun ⟨_, h⟩ => by omega⟩
  have ⟨hd, hb, hK⟩ := Exact.members?_some hst hus hub hl (by simp) hks
  have hkx := rd_number hd hb
  have hg := graph?_some hcfg hus hb hkx hg
  have hrange := (Rel3.fold?_some hI).2
  have hI := Exact.issues?_some hI
  have hj : ∀ {j}, j < ls.size → rd ls j ∈ ls := fun h => mem_iff_rd.2 ⟨_, h, rfl⟩
  refine ⟨hg, fun j i p hj => ?_, fun o l p h => hg.n ▸ (hrange o l p h).2.2,
    fun j o1 o2 p hlt hr he ho => ?_, fun j o p hlt hr hl => ?_⟩
  · have := hI.mem i j p
    have := hI.sizeL
    simp only [hkx, hlx] at *
    simp only [Index.mem_rows_build]
    grind
  · obtain ⟨_, t, ht, hr'⟩ := (hK o2).1 ho
    exact (hK o1).2 ⟨.inr ⟨_, hj hlt, hr.loanReach⟩, t, ht, .trans (.step .refl ⟨p, he⟩) hr'⟩
  · exact (hK o).2 ⟨.inr ⟨_, hj hlt, hr.loanReach⟩, o, Exact.Target.of_live (hj hlt) hl, .refl⟩

/-- A loan in scope was issued somewhere, and there is an edge to the point. -/
theorem InScope.bound {l p : Nat} (h : InScope f d l p) :
    (∃ o q, f.loan_issued_at.Has o l q) ∧ ∃ q, f.cfg_edge.Has q p := by
  induction h with
  | issue hi _ he _ => exact ⟨⟨_, _, hi⟩, _, he⟩
  | step _ _ he _ ih => exact ⟨ih.1, _, he⟩

/-- **`keep?` keeps exactly the errors that alpha reports.** -/
theorem keep?_some {errors out : Array (Nat × Nat)} (h : keep? f d errors = some out) (l p : Nat) :
    (l, p) ∈ out ↔ (l, p) ∈ errors ∧ LoanError f d l p := by
  unfold keep? at h
  split at h
  · next he =>
    cases h
    simp [Array.isEmpty_iff.1 he]
  unfold keepSome? at h
  extract_lets n ls lx at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨cfg, hcfg, us, hus, st, hst, ks, hks, g, hg, I, hI, bad, hbad, rfl⟩ := h
  have hcfg := Rel2.edges?_some hcfg
  have ⟨hus, hub⟩ := Rel1.column?_some hus
  have hst := Facts.static?_some hst
  -- `ls` lists the loans of `errors`, and `lx` numbers them
  have hmark : ∀ l, l ∈ ls ↔ l < f.nLoans ∧ ∃ p, (l, p) ∈ errors := fun l => by
    have := rd_foldl_mark errors.toList (fun _ => False) (·.1) (Array.replicate f.nLoans 0) l
    simp only [if_false, Array.foldl_toList, rd_replicate] at this
    simp only [ls, mem_support, this]
    simp
  have hlx : ∀ l j, rd lx l = j + 1 ↔ j < ls.size ∧ rd ls j = l :=
    rd_number (nodup_support _) fun l hl => ((hmark l).1 hl).1
  have hs := setup hst hus hub hcfg hlx hks hg hI
  have table : Table bad f.nPoints ls.size fun j p => LoanError f d (rd ls j) p := by
    refine parts?_some (fun lo hi x hhi hx => ?_) hbad
    have ⟨size, hx⟩ := errors?_some hs hcfg hhi hx
    exact ⟨size, fun p b hW hlt _ => by rw [hx]; exact ⟨fun h => h.2.2, fun h => ⟨hW, hlt, h⟩⟩⟩
  rw [Array.mem_filter]
  refine and_congr_right fun he => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, bitAt_eq]
  constructor
  · rintro ⟨⟨hj, hp⟩, hb⟩
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have ⟨hlt, hl⟩ := (hlx l i).1 hi
    rw [hi, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hb
    exact hl ▸ (table.item i p hlt hp).1 hb
  · intro h
    have ⟨⟨o, q, hi⟩, _, hp⟩ := h.2.bound
    have hp := (hcfg.bound _ _ hp).2
    have hl := (hmark l).2 ⟨((Rel3.fold?_some hI).2 _ _ _ hi).2.1, p, he⟩
    obtain ⟨i, hlt, rfl⟩ := mem_iff_rd.1 hl
    have hi := (hlx _ i).2 ⟨hlt, rfl⟩
    rw [hi, Nat.add_sub_cancel]
    exact ⟨⟨Nat.succ_ne_zero i, hp⟩, (table.item i p hlt hp).2 h⟩

/-- A number of 32 bits is below `2 ^ 32`. -/
theorem column?_ne_none {r : Rel1} : r.column? (2 ^ 32) ≠ none := fun h => by
  obtain ⟨_, ⟨i, _, rfl⟩, hn⟩ := Rel1.column?_none h
  exact hn (u32At_lt ..)

/-- `keep?` gives up only on input with an id out of range. -/
theorem keep?_none {errors : Array (Nat × Nat)} (h : keep? f d errors = none) : ¬ f.WF := by
  intro wf
  unfold keep? at h
  split at h
  · cases h
  simp only [keepSome?, Option.bind_eq_bind, Option.pure_def] at h
  obtain h | ⟨cfg, h⟩ := bind_none h
  · obtain ⟨p, q, hr, hn⟩ := Rel2.edges?_none h
    exact hn (wf.cfg_edge p q hr)
  obtain h | ⟨us, h⟩ := bind_none h
  · obtain ⟨u, hu, hn⟩ := Rel1.column?_none h
    exact hn (wf.universal_region u hu)
  obtain h | ⟨st, h⟩ := bind_none h
  · exact Facts.static?_none h wf
  obtain h | ⟨ks, h⟩ := bind_none h
  · exact Exact.members?_none h wf
  obtain h | ⟨g, h⟩ := bind_none h
  · simp only [graph?, Option.bind_eq_bind, Option.pure_def] at h
    obtain h | ⟨B, h⟩ := bind_none h
    · exact Facts.base?_none h wf
    obtain h | ⟨live, h⟩ := bind_none h
    · obtain ⟨_, _, h⟩ := parts?_none h
      exact Live.image?_none h wf
    obtain h | ⟨_, h⟩ := bind_none h
    · exact column?_ne_none h
    obtain h | ⟨_, h⟩ := bind_none h
    · exact column?_ne_none h
    cases h
  obtain h | ⟨I, h⟩ := bind_none h
  · exact Exact.issues?_none h wf
  obtain h | ⟨bad, h⟩ := bind_none h
  · obtain ⟨_, _, h⟩ := parts?_none h
    simp only [errors?, Option.bind_eq_bind, Option.pure_def] at h
    obtain h | ⟨_, h⟩ := bind_none h
    · exact Filter.loan_issued_at_none h wf
    obtain h | ⟨_, h⟩ := bind_none h
    · obtain ⟨l, p, hr, hn⟩ := Rel2.scatter?_none h
      exact hn (wf.loan_killed_at l p hr)
    obtain h | ⟨_, h⟩ := bind_none h
    · obtain ⟨p, l, hr, hn⟩ := Rel2.gather?_none h
      exact hn (wf.loan_invalidated_at p l hr)
    cases h
  cases h

/-! ## The two rule sets together -/

/-- All errors of one function, but only those illegal accesses that alpha reports as well. -/
def checkBoth (f : Facts) (d : Directions) : Option Output := do
  let out ← check f
  return { out with loanErrors := ← keep? f d out.loanErrors }

/-- **An illegal access is reported iff both rule sets report it**; the other errors are those of
full Polonius. -/
theorem checkBoth_correct {out : Output} (h : checkBoth f d = some out) :
    (∀ l p, (l, p) ∈ out.loanErrors ↔ BothError f d l p) ∧
      (∀ o1 o2 p, (o1, o2, p) ∈ out.subsetErrors ↔ Spec.SubsetError f o1 o2 p) ∧
      ∀ m p, (m, p) ∈ out.moveErrors ↔ Spec.MoveError f m p := by
  simp only [checkBoth, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨all, hall, errors, he, rfl⟩ := h
  have c := check_correct hall
  exact ⟨fun l p => by rw [keep?_some he, c.loan, BothError], c.subset, c.move⟩

/-- It gives up only on input with an id out of range. -/
theorem checkBoth_total (h : checkBoth f d = none) : ¬ f.WF := by
  simp only [checkBoth, Option.bind_eq_bind, Option.pure_def] at h
  obtain h | ⟨out, h⟩ := bind_none h
  · exact check_total h
  obtain h | ⟨_, h⟩ := bind_none h
  · exact keep?_none h
  cases h

end VP.Alpha
