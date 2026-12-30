/-
# Initial rows for the solver
-/
import VP.Slots
import VP.Compress

namespace VP.Exact

/-! ## Code -/

/-- Initial rows for the points from `p` on: what holds at a point because of the facts at this
point alone. Row `slot[i]` gets the slots of the other present origins that `ks[i]` reaches through
the edges at the point; row `k + l` those reached from an origin where loan `l` is issued.
`es -> ed` are the edges present everywhere (the first `m`); `g` lists the others by point, `ig`
the issue facts `(io, il)`. `bit[i]` is the bit for `slot[i]`, or 0 if it is not asked for. Between
two points `x` is all zeros. -/
def initRows (B : Base) (g ig : Index) (io il : Array Nat) (zs : Array (Array Nat))
    (slot bit : Array Nat) (m k r n p : Nat) (es ed x T : Array Nat) : Array Nat :=
  if p < n then
    if m = 0 && rd g.head p = 0 && rd ig.head p = 0 ||
        foldPresent (fun v i => v ||| rd bit i) zs p 0 0 = 0 then
      initRows B g ig io il zs slot bit m k r n (p + 1) es ed x T
    else
      let es := g.fold p (fun a i => a.push (rd B.src i)) es
      let ed := g.fold p (fun a i => a.push (rd B.dst i)) ed
      let x := foldPresent (fun x i => wr x i (rd bit i)) zs p 0 x
      let x := (Edges.mk es ed).flowBack (fun v _ _ => v) (by shrinks) x
      let T := foldPresent (fun T i => wr T (p * r + rd slot i) (rd x i ^^^ rd bit i)) zs p 0 T
      let T := ig.fold p (fun T i => orAt T (p * r + k + rd il i) (rd x (rd io i))) T
      -- only present origins and sources of edges have an entry
      let x := es.foldl (fun x i => wr x i 0) (foldPresent (fun x i => wr x i 0) zs p 0 x)
      initRows B g ig io il zs slot bit m k r n (p + 1) (es.shrink m) (ed.shrink m) x T
  else T
termination_by n - p

/-- Issue facts that matter, in new numbers: loan `il[e]` is issued in the origin at position
`io[e]`, at point `ip[e]`. -/
structure Issues where
  io : Array Nat
  il : Array Nat
  ip : Array Nat

/-- `kx`, `lx`: one more than the position of an origin, a loan; 0 for those that do not matter. -/
def issues? (f : Facts) (kx lx : Array Nat) : Option Issues :=
  f.loan_issued_at.fold? f.nOrigins f.nLoans f.nPoints (fun I o l p =>
    if rd lx l = 0 || rd kx o = 0 then I
    else { io := I.io.push (rd kx o - 1), il := I.il.push (rd lx l - 1), ip := I.ip.push p })
    ({ io := #[], il := #[], ip := #[] } : Issues)

/-- The bits for the slots `c * W`, .., `c * W + W - 1`. -/
def Slots.bitsOf (s : Slots) (c : Nat) : Array Nat :=
  s.slot.map fun j => if j / W = c then 1 <<< (j % W) else 0

/-- `T`, then `f c`, `f (c + 1)`, .. (`k` of them). -/
@[specialize] def append (f : Nat → Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, T => T
  | k + 1, c, T => append f k (c + 1) (T ++ f c)

/-- The initial rows in `w` parts, cut like the solver wants them: `split w (initial ..)`. `nk` members
of `K`, `r` rows at each of `n` points. -/
def initialParts (B : Base) (I : Issues) (s : Slots) (nk r n w : Nat) : Array Nat :=
  let g := Index.build n B.src.size B.at_
  let ig := Index.build n I.io.size I.ip
  let part := fun c =>
    initRows B g ig I.io I.il s.zs s.slot (s.bitsOf c) B.all.src.size s.k r n 0 B.all.src B.all.dst
      (.replicate nk 0) (.replicate (n * r) 0)
  append part (w - 1) 1 (part 0)

/-- The bits for all slots. Specification only, like `initial`. -/
def Slots.bits (s : Slots) : Array Nat := s.slot.map (1 <<< ·)

/-- The initial rows, each a single number. -/
def initial (B : Base) (I : Issues) (s : Slots) (nk r n : Nat) : Array Nat :=
  initRows B (Index.build n B.src.size B.at_) (Index.build n I.io.size I.ip) I.io I.il s.zs s.slot
    s.bits B.all.src.size s.k r n 0 B.all.src B.all.dst (.replicate nk 0) (.replicate (n * r) 0)

/-! ## Contracts -/

structure Issues.Is (I : Issues) (f : Facts) (kx lx : Array Nat) : Prop where
  sizeL : I.il.size = I.io.size
  sizeP : I.ip.size = I.io.size
  mem : ∀ i j p, (∃ e, e < I.io.size ∧ rd I.io e = i ∧ rd I.il e = j ∧ rd I.ip e = p) ↔
    ∃ o l, rd kx o = i + 1 ∧ rd lx l = j + 1 ∧ f.loan_issued_at.Has o l p

variable {f : Facts} {kx lx ks ls : Array Nat} {I : Issues} {B : Base} {s : Slots}

/-- Columns that grow together, `a` one of them: after a push there are the old rows and a new one,
number `a.size`. -/
theorem exists_push {a : Array Nat} {v : Nat} {R R' : Nat → Prop}
    (old : ∀ e, e < a.size → (R' e ↔ R e)) :
    (∃ e, e < (a.push v).size ∧ R' e) ↔ (∃ e, e < a.size ∧ R e) ∨ R' a.size := by
  rw [Array.size_push, Nat.exists_lt_succ_right]
  exact or_congr (exists_congr fun e => and_congr_right (old e)) Iff.rfl

/-- `I'` lists what `I` listed, and those of the rows `l` that matter. -/
theorem foldl_issues (l : List (Nat × Nat × Nat)) {I I' : Issues} (hL : I.il.size = I.io.size)
    (hP : I.ip.size = I.io.size)
    (h : I' = l.foldl (fun I c => if rd lx c.2.1 = 0 || rd kx c.1 = 0 then I
      else { io := I.io.push (rd kx c.1 - 1), il := I.il.push (rd lx c.2.1 - 1),
             ip := I.ip.push c.2.2 }) I) :
    I'.il.size = I'.io.size ∧ I'.ip.size = I'.io.size ∧ ∀ i j p,
      (∃ e, e < I'.io.size ∧ rd I'.io e = i ∧ rd I'.il e = j ∧ rd I'.ip e = p) ↔
        (∃ e, e < I.io.size ∧ rd I.io e = i ∧ rd I.il e = j ∧ rd I.ip e = p) ∨
          ∃ o l', rd kx o = i + 1 ∧ rd lx l' = j + 1 ∧ (o, l', p) ∈ l := by
  induction l generalizing I with
  | nil => subst h; simp [hL, hP]
  | cons c l ih =>
    rw [List.foldl_cons] at h
    split at h <;> rename_i hc <;> simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    · have ⟨h₁, h₂, h₃⟩ := ih hL hP h
      refine ⟨h₁, h₂, fun i j p => (h₃ i j p).trans (or_congr Iff.rfl ?_)⟩
      grind
    · have ⟨h₁, h₂, h₃⟩ := ih (by simp [hL]) (by simp [hP]) h
      refine ⟨h₁, h₂, fun i j p => (h₃ i j p).trans ?_⟩
      rw [exists_push (R := fun e => rd I.io e = i ∧ rd I.il e = j ∧ rd I.ip e = p)
        fun e he => by simp only [rd_push, hL, hP, if_neg (Nat.ne_of_lt he)], or_assoc]
      refine or_congr Iff.rfl ?_
      simp only [rd_push, hL, hP, if_true]
      grind

theorem issues?_some (h : issues? f kx lx = some I) : I.Is f kx lx := by
  have ⟨h₁, h₂, h₃⟩ := foldl_issues _ rfl rfl (Rel3.fold?_some h).1
  exact ⟨h₁, h₂, by simpa [Rel3.mem_toList] using h₃⟩

theorem issues?_none (h : issues? f kx lx = none) : ¬ f.WF := by
  obtain ⟨o, l, p, h, hn⟩ := Rel3.fold?_none h
  exact fun wf => hn (wf.loan_issued_at o l p h)

/-- Origin `o` of `ks` is present at `p`. -/
def PresentAt (ks : Array Nat) (s : Slots) (o p : Nat) : Prop :=
  ∃ i, i ∈ presentList s.zs p ∧ rd ks i = o

/-- The slot of origin `o`. -/
def slotOf (kx : Array Nat) (s : Slots) (o : Nat) : Nat := rd s.slot (rd kx o - 1)

/-- The numberings `kx` and `lx` belong to the lists `ks` and `ls`. -/
structure Numbered (f : Facts) (ks ls kx lx : Array Nat) : Prop where
  origin : ∀ o i, rd kx o = i + 1 ↔ i < ks.size ∧ rd ks i = o
  loan : ∀ l j, rd lx l = j + 1 ↔ j < ls.size ∧ rd ls j = l

theorem slotOf_rd (hn : Numbered f ks ls kx lx) {i : Nat} (hi : i < ks.size) :
    slotOf kx s (rd ks i) = rd s.slot i := by
  rw [slotOf, (hn.origin _ i).2 ⟨hi, rfl⟩, Nat.add_sub_cancel]

theorem seating (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks) :
    Compress.Seating f (· ∈ ks) (PresentAt ks s) (slotOf kx s) s.k where
  mem := by
    rintro _ p ⟨i, hi, rfl⟩
    exact mem_iff_rd.2 ⟨i, (hs.range i p hi).1, rfl⟩
  live o p ho hl := by
    obtain ⟨i, hi, rfl⟩ := mem_iff_rd.1 ho
    exact ⟨i, hs.live i p hi hl, rfl⟩
  next o p q ho he hl := by
    obtain ⟨i, hi, rfl⟩ := mem_iff_rd.1 ho
    exact ⟨i, hs.next i p q hi he hl, rfl⟩
  inj := by
    rintro _ _ p ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ h
    rw [slotOf_rd hn (hs.range i p hi).1, slotOf_rd hn (hs.range j p hj).1] at h
    rw [hs.inj i j p hi hj h]
  lt := by
    rintro _ p ⟨i, hi, rfl⟩
    rw [slotOf_rd hn (hs.range i p hi).1]
    exact hs.lt i p hi

/-! ### The edges at one point -/

/-- `subset_base` has a row at `p` from `ks[i]` to `ks[j]`, and `i ≠ j`. -/
def EdgeAt (f : Facts) (ks : Array Nat) (p i j : Nat) : Prop :=
  i ≠ j ∧ i < ks.size ∧ j < ks.size ∧ Spec.SubsetBase f (rd ks i) (rd ks j) p

/-- Pushing an edge `u e -> v e` for every `e` on a list. -/
theorem edge_foldl_push (l : List Nat) (u v : Nat → Nat) {es ed : Array Nat}
    (h : ed.size = es.size) (i j : Nat) :
    (Edges.mk (l.foldl (fun a e => a.push (u e)) es) (l.foldl (fun a e => a.push (v e)) ed)).Edge
      i j ↔ (Edges.mk es ed).Edge i j ∨ ∃ e, e ∈ l ∧ u e = i ∧ v e = j := by
  induction l generalizing es ed with
  | nil => simp
  | cons c l ih =>
    have push : (Edges.mk (es.push (u c)) (ed.push (v c))).Edge i j ↔
        (Edges.mk es ed).Edge i j ∨ u c = i ∧ v c = j := by
      refine (exists_push fun e he => ?_).trans (or_congr Iff.rfl ?_)
      · simp only [rd_push, h, if_neg (Nat.ne_of_lt he)]
      · simp only [rd_push, h, if_true]
    rw [List.foldl_cons, List.foldl_cons, ih (by simp [h]), push, or_assoc]
    simp

/-- The edges `initRows` uses at `p`: those present everywhere and those listed for `p`. -/
theorem edgesAt_is (hn : Numbered f ks ls kx lx) (hB : B.Is (Spec.SubsetBase f) f.nPoints kx) {p : Nat}
    (hp : p < f.nPoints) :
    let g := Index.build f.nPoints B.src.size B.at_
    (Edges.mk (g.fold p (fun a i => a.push (rd B.src i)) B.all.src)
      (g.fold p (fun a i => a.push (rd B.dst i)) B.all.dst)).Is ks.size ks.size
        (EdgeAt f ks p) where
  size := by simp [Index.fold_eq, hB.sizeAll]
  edge i j := by
    rw [Index.fold_eq, Index.fold_eq, edge_foldl_push _ _ _ hB.sizeAll]
    refine Iff.trans ?_ ((hB.edge i j p hp).trans ?_)
    · simp [Index.mem_rows_build, hp, and_assoc, and_comm, and_left_comm]
    · simp only [EdgeAt, hn.origin]
      grind
  bound i j h := ⟨h.2.1, h.2.2.1⟩

/-- `shrink` removes what was pushed. -/
theorem shrink_fold_push (g : Index) (p : Nat) (u : Nat → Nat) (es : Array Nat) :
    (g.fold p (fun a e => a.push (u e)) es).shrink es.size = es := by
  simp [Index.fold_eq]

/-! ### The rows of one point, in terms of positions -/

/-- At `p`, origin `ks[i]` reaches the present origin in slot `b`. -/
def Sees (f : Facts) (ks : Array Nat) (s : Slots) (p i b : Nat) : Prop :=
  ∃ j, j ∈ presentList s.zs p ∧ rd s.slot j = b ∧ Compress.Here f (· ∈ ks) p (rd ks i) (rd ks j)

/-- Row `a` contains `b` at `p` because of the facts at `p` alone: this is `Compress.Init`, with
positions for origins and the list `I` for the issue facts. That an origin contains itself is left
out. -/
def RowAt (f : Facts) (ks : Array Nat) (s : Slots) (I : Issues) (p a b : Nat) : Prop :=
  (∃ i, i ∈ presentList s.zs p ∧ rd s.slot i = a ∧ a ≠ b ∧ Sees f ks s p i b) ∨
    ∃ e, e < I.io.size ∧ rd I.ip e = p ∧ s.k + rd I.il e = a ∧ Sees f ks s p (rd I.io e) b

theorem Sees.lt (hs : s.Ok f ks) {p i b : Nat} (h : Sees f ks s p i b) : b < s.k ∧ p < f.nPoints :=
  have ⟨j, hj, hb, _⟩ := h
  ⟨hb ▸ hs.lt j p hj, (hs.range j p hj).2⟩

theorem RowAt.lt (hs : s.Ok f ks) {p a b : Nat} (h : RowAt f ks s I p a b) :
    b < s.k ∧ p < f.nPoints :=
  h.elim (fun ⟨_, _, _, _, h⟩ => h.lt hs) fun ⟨_, _, _, _, h⟩ => h.lt hs

theorem rowAt_iff (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks) (hI : I.Is f kx lx)
    {a b p : Nat} :
    let init := Compress.Init f (· ∈ ks) (PresentAt ks s) (slotOf kx s) s.k (rd ls) ls.size a b p
    (RowAt f ks s I p a b → init) ∧ (init → RowAt f ks s I p a b ∨ a = b) := by
  have slot : ∀ i, i ∈ presentList s.zs p → slotOf kx s (rd ks i) = rd s.slot i := fun i hi =>
    slotOf_rd hn (hs.range i p hi).1
  constructor
  · rintro (⟨i, hi, rfl, _, j, hj, rfl, h⟩ | ⟨e, he, rfl, rfl, j, hj, rfl, h⟩)
    · rw [← slot i hi, ← slot j hj]
      exact .origin ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ h
    · obtain ⟨o, l, ho, hl, hr⟩ := (hI.mem _ _ _).1 ⟨e, he, rfl, rfl, rfl⟩
      obtain ⟨hio, rfl⟩ := (hn.origin _ _).1 ho
      obtain ⟨hil, rfl⟩ := (hn.loan _ _).1 hl
      rw [← slot j hj]
      exact .loan hil (mem_iff_rd.2 ⟨_, hio, rfl⟩) hr ⟨j, hj, rfl⟩ h
  · rintro (⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, h⟩ | ⟨hl, ho, hr, ⟨j, hj, rfl⟩, h⟩)
    · refine (Decidable.em (slotOf kx s (rd ks i) = slotOf kx s (rd ks j))).elim .inr fun hne => ?_
      exact .inl (.inl ⟨i, hi, (slot i hi).symm, hne, j, hj, (slot j hj).symm, h⟩)
    · obtain ⟨i, hi, rfl⟩ := mem_iff_rd.1 ho
      obtain ⟨e, he, rfl, rfl, rfl⟩ :=
        (hI.mem i _ p).2 ⟨_, _, (hn.origin _ _).2 ⟨hi, rfl⟩, (hn.loan _ _).2 ⟨hl, rfl⟩, hr⟩
      exact .inl (.inr ⟨e, he, rfl, rfl, j, hj, (slot j hj).symm, h⟩)

/-- `Compress.Here` as a search backwards from the positions `S`. -/
theorem reach_iff_here (hn : Numbered f ks ls kx lx) {S : Nat → Prop} (hS : ∀ j, S j → j < ks.size)
    {p i : Nat} (hi : i < ks.size) :
    Reach S (fun j i => EdgeAt f ks p i j) (fun _ => True) (fun _ => True) i ↔
      ∃ j, S j ∧ Compress.Here f (· ∈ ks) p (rd ks i) (rd ks j) := by
  constructor
  · intro h
    clear hi
    induction h with
    | seed h => exact ⟨_, h, .refl⟩
    | step _ _ he _ ih =>
      obtain ⟨j, hj, h⟩ := ih
      exact ⟨j, hj, h.head (mem_iff_rd.2 ⟨_, he.2.2.1, rfl⟩) he.2.2.2⟩
  · rintro ⟨j, hj, h⟩
    -- a search that finds the end of a path goes on to find its start `i`
    have key : ∀ b, Compress.Here f (· ∈ ks) p (rd ks i) b → ∃ j, j < ks.size ∧ rd ks j = b ∧
        (Reach S (fun j i => EdgeAt f ks p i j) (fun _ => True) (fun _ => True) j →
          Reach S (fun j i => EdgeAt f ks p i j) (fun _ => True) (fun _ => True) i) := by
      intro b h
      induction h with
      | refl => exact ⟨i, hi, rfl, id⟩
      | step _ hc he ih =>
        obtain ⟨j, hj, rfl, hr⟩ := ih
        obtain ⟨j', hj', rfl⟩ := mem_iff_rd.1 hc
        refine ⟨j', hj', rfl, fun h => ?_⟩
        by_cases e : j = j'
        · exact hr (e ▸ h)
        · exact hr (.step h trivial ⟨e, hj, hj', he⟩ trivial)
    obtain ⟨j', hj', e, hr⟩ := key _ h
    have h₁ := (hn.origin _ _).2 ⟨hj', e⟩
    have h₂ := (hn.origin _ _).2 ⟨hS j hj, rfl⟩
    obtain rfl : j' = j := by omega
    exact hr (.seed hj)

/-! ### What the turn of one point computes -/

/-- After a series of writes, an entry is what one of them wrote there, or nobody wrote to it. -/
theorem rd_foldl_wr {α : Type} (l : List α) (ix val : α → Nat) (a : Array Nat) (i : Nat) :
    (∃ c, c ∈ l ∧ ix c = i ∧ i < a.size ∧
      rd (l.foldl (fun a c => wr a (ix c) (val c)) a) i = val c) ∨
    (∀ c, c ∈ l → ix c = i → a.size ≤ i) ∧
      rd (l.foldl (fun a c => wr a (ix c) (val c)) a) i = rd a i := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    have := ih (wr a (ix c) (val c))
    simp only [List.foldl_cons, size_wr, rd_wr, List.mem_cons] at this ⊢
    grind

theorem size_foldl_wr {α : Type} (l : List α) (ix val : α → Nat) (a : Array Nat) :
    (l.foldl (fun a c => wr a (ix c) (val c)) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, ih, size_wr]

/-- Bit `b` of `bit[i]` says that the origin at position `i` has the slot `col b`. Only the slots with
`ok b` are asked for. -/
def Asks (s : Slots) (nk : Nat) (bit : Array Nat) (ok : Nat → Prop) (col : Nat → Nat) : Prop :=
  ∀ i b, i < nk → ((rd bit i).testBit b = true ↔ ok b ∧ rd s.slot i = col b)

variable {bit : Array Nat} {ok : Nat → Prop} {col : Nat → Nat}

theorem asks_bits (hs : s.Ok f ks) : Asks s ks.size s.bits (fun _ => True) id := by
  intro i b hi
  rw [Slots.bits, rd_map (hs.sizeSlot.symm ▸ hi), Nat.one_shiftLeft, Nat.testBit_two_pow,
    decide_eq_true_eq, true_and, id]

theorem asks_bitsOf (hs : s.Ok f ks) (c : Nat) :
    Asks s ks.size (s.bitsOf c) (· < W) (c * W + ·) := by
  intro i b hi
  rw [Slots.bitsOf, rd_map (hs.sizeSlot.symm ▸ hi)]
  generalize rd s.slot i = j
  dsimp only
  have := Nat.div_add_mod j W
  have := Nat.mod_lt j (show 0 < W by decide)
  split
  · next h =>
    subst h
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, Nat.mul_comm]
    omega
  · next h =>
    refine ⟨fun h => by simp at h, fun ⟨hb, e⟩ => absurd ?_ h⟩
    subst e
    rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]

/-- The array `x` in `initRows` at `p`, for the edges `g`. Specification only. -/
def reached (s : Slots) (bit : Array Nat) (nk p : Nat) (g : Edges) : Array Nat :=
  g.flowBack (fun v _ _ => v) (by shrinks)
    (foldPresent (fun x i => wr x i (rd bit i)) s.zs p 0 (.replicate nk 0))

theorem size_reached (s : Slots) (bit : Array Nat) (nk p : Nat) (g : Edges) :
    (reached s bit nk p g).size = nk := by
  simp [reached, Edges.size_flowBack, foldPresent_eq, size_foldl_wr]

/-- What `initRows` makes of the table at `p` with this `x`. Specification only. -/
def fillAt (I : Issues) (s : Slots) (bit : Array Nat) (n r p : Nat) (x T : Array Nat) : Array Nat :=
  (Index.build n I.io.size I.ip).fold p
    (fun T e => orAt T (p * r + s.k + rd I.il e) (rd x (rd I.io e)))
    (foldPresent (fun T i => wr T (p * r + rd s.slot i) (rd x i ^^^ rd bit i)) s.zs p 0 T)

/-- `x` before the search: every present origin knows itself. -/
theorem testBit_seeds (hs : s.Ok f ks) (ha : Asks s ks.size bit ok col) {p i b : Nat} :
    (rd (foldPresent (fun x i => wr x i (rd bit i)) s.zs p 0 (.replicate ks.size 0))
      i).testBit b = true ↔ i ∈ presentList s.zs p ∧ ok b ∧ rd s.slot i = col b := by
  rw [foldPresent_eq]
  rcases rd_foldl_wr (presentList s.zs p) (·) (rd bit ·) (.replicate ks.size 0) i
    with ⟨_, hi, rfl, _, h⟩ | ⟨hi, h⟩
  · rw [h, ha _ _ (hs.range _ p hi).1, and_iff_right hi]
  · rw [h, rd_replicate, ite_self, Nat.zero_testBit]
    refine ⟨nofun, fun ⟨h, _⟩ => absurd (hi i h rfl) (Nat.not_le.2 ?_)⟩
    rw [Array.size_replicate]
    exact (hs.range i p h).1

theorem testBit_reached (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (ha : Asks s ks.size bit ok col) {g : Edges} {p i b : Nat}
    (hg : g.Is ks.size ks.size (EdgeAt f ks p)) (hi : i < ks.size) :
    (rd (reached s bit ks.size p g) i).testBit b = true ↔ ok b ∧ Sees f ks s p i (col b) := by
  rw [reached, Edges.flowBack_spec (ok := fun _ _ _ => True) hg
    (by simp [foldPresent_eq, size_foldl_wr]) (by simp)]
  simp only [and_true, testBit_seeds hs ha]
  rw [reach_iff_here hn (fun j hj => (hs.range j p hj.1).1) hi]
  constructor
  · exact fun ⟨j, ⟨hj, ho, hc⟩, h⟩ => ⟨ho, j, hj, hc, h⟩
  · exact fun ⟨ho, j, hj, hc, h⟩ => ⟨j, ⟨hj, ho, hc⟩, h⟩

/-- An origin that reaches another one at `p` is the source of an edge there. So this leaves only
zeros. -/
theorem reached_clear (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (ha : Asks s ks.size bit ok col) {g : Edges} {p : Nat}
    (hg : g.Is ks.size ks.size (EdgeAt f ks p)) :
    g.src.foldl (fun x i => wr x i 0) (foldPresent (fun x i => wr x i 0) s.zs p 0
      (reached s bit ks.size p g)) = .replicate ks.size 0 := by
  rw [foldPresent_eq, ← Array.foldl_toList, ← List.foldl_append]
  have hsize := (size_foldl_wr (presentList s.zs p ++ g.src.toList) (·) (fun _ => 0) _).trans
    (size_reached s bit ks.size p g)
  refine Array.ext (by rw [hsize, Array.size_replicate]) fun i h _ => ?_
  rw [← rd_eq_getElem h, Array.getElem_replicate]
  rw [hsize] at h
  rcases rd_foldl_wr (presentList s.zs p ++ g.src.toList) (·) (fun _ => 0)
    (reached s bit ks.size p g) i with ⟨_, _, _, _, e⟩ | ⟨hno, e⟩
  · exact e
  · refine e.trans (eq_zero_iff_bits.2 fun b => Bool.eq_false_iff.2 fun hb => ?_)
    have hno : i ∉ presentList s.zs p ++ g.src.toList := fun hi => by
      have := hno i hi rfl
      rw [size_reached] at this
      omega
    rw [List.mem_append, not_or] at hno
    obtain ⟨_, j, hj, _, hr⟩ := (testBit_reached hn hs ha hg h).1 hb
    rcases (reach_iff_here hn (S := (· = j)) (fun _ e => e ▸ (hs.range j p hj).1) h).2
      ⟨j, rfl, hr⟩ with rfl | ⟨_, _, he, _⟩
    · exact hno.1 hj
    · obtain ⟨c, hc, rfl, _⟩ := (hg.edge ..).2 he
      exact hno.2 (Array.mem_toList_iff.2 (mem_iff_rd.2 ⟨c, hc, rfl⟩))

theorem size_fillAt {n r p : Nat} {x T : Array Nat} : (fillAt I s bit n r p x T).size = T.size := by
  simp [fillAt, foldPresent_eq, Index.fold_eq, size_foldl_wr, size_foldl_orAt]

/-- The turn of `p` fills the rows of `p`, which were empty, and leaves the others alone. -/
theorem testBit_fillAt (hs : s.Ok f ks) (hbit : Asks s ks.size bit ok col) {n r p q a b : Nat}
    {x T : Array Nat} (hk : s.k ≤ r)
    (hi : ∀ e, e < I.io.size → rd I.io e < ks.size ∧ s.k + rd I.il e < r)
    (hx : ∀ i, i < ks.size → ((rd x i).testBit b = true ↔ ok b ∧ Sees f ks s p i (col b)))
    (hT : T.size = n * r) (hp : p < n) (h0 : rd T (p * r + a) = 0) (ha : a < r) :
    (rd (fillAt I s bit n r p x T) (q * r + a)).testBit b = true ↔
      (rd T (q * r + a)).testBit b = true ∨ q = p ∧ ok b ∧ RowAt f ks s I p a (col b) := by
  have hslot : ∀ i, i ∈ presentList s.zs p → rd s.slot i < r := fun i hi =>
    Nat.lt_of_lt_of_le (hs.lt i p hi) hk
  -- the row of a present origin loses its own bit, which was there
  have own : ∀ i, i ∈ presentList s.zs p → ((rd x i ^^^ rd bit i).testBit b = true ↔
      ok b ∧ rd s.slot i ≠ col b ∧ Sees f ks s p i (col b)) := by
    intro i hi
    have hin := (hs.range i p hi).1
    have self : rd s.slot i = col b → Sees f ks s p i (col b) := fun h => ⟨i, hi, h, .refl⟩
    have := hx i hin
    have := hbit i b hin
    rw [Nat.testBit_xor]
    grind
  rw [fillAt, Index.fold_eq, foldPresent_eq, testBit_foldl_orAt, size_foldl_wr, hT, RowAt,
    and_or_left, and_or_left, ← or_assoc]
  refine or_congr ?_ ⟨?_, ?_⟩
  · rcases rd_foldl_wr (presentList s.zs p) (p * r + rd s.slot ·) (fun i => rd x i ^^^ rd bit i)
      T (q * r + a) with ⟨i, hi, hix, _, e⟩ | ⟨hno, e⟩
    · obtain ⟨rfl, rfl⟩ := (row_inj (hslot i hi) ha).1 hix
      rw [e, h0, Nat.zero_testBit, own i hi]
      refine ⟨fun h => .inr ⟨rfl, h.1, i, hi, rfl, h.2⟩, ?_⟩
      rintro (h | ⟨_, ho, j, hj, hji, h⟩)
      · cases h
      · exact ⟨ho, hs.inj _ _ _ hj hi hji ▸ h⟩
    · rw [e]
      refine ⟨.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨rfl, _, i, hi, rfl, _⟩
      exact Nat.not_lt.2 (hT ▸ hno i hi rfl) (row_lt hp ha)
  · rintro ⟨_, e, he, hix, h⟩
    have he := (Index.mem_rows_build ..).1 he
    obtain ⟨rfl, hea⟩ := (row_inj (hi e he.2.1).2 ha).1 (by rw [← hix, Nat.add_assoc])
    have ⟨ho, h⟩ := (hx _ (hi e he.2.1).1).1 h
    exact ⟨rfl, ho, e, he.2.1, he.2.2, hea, h⟩
  · rintro ⟨rfl, ho, e, he, hep, rfl, h⟩
    exact ⟨row_lt hp ha, e, (Index.mem_rows_build ..).2 ⟨hp, he, hep⟩, Nat.add_assoc ..,
      (hx _ (hi e he).1).2 ⟨ho, h⟩⟩

/-! ### All points -/

/-- The rows of the points before `p0` are finished, all others are empty. -/
structure Upto (f : Facts) (ks : Array Nat) (s : Slots) (I : Issues) (ok : Nat → Prop)
    (col : Nat → Nat) (r p0 : Nat) (T : Array Nat) : Prop where
  size : T.size = f.nPoints * r
  row : ∀ {p a b}, p < f.nPoints → a < r →
    ((rd T (p * r + a)).testBit b = true ↔ p < p0 ∧ ok b ∧ RowAt f ks s I p a (col b))

/-- A point that gets rows. -/
theorem Upto.fill (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks) (hbit : Asks s ks.size bit ok col)
    {r : Nat} (hk : s.k ≤ r) (hi : ∀ e, e < I.io.size → rd I.io e < ks.size ∧ s.k + rd I.il e < r)
    {g : Edges} {p : Nat} {T : Array Nat} (h : Upto f ks s I ok col r p T) (hp : p < f.nPoints)
    (hg : g.Is ks.size ks.size (EdgeAt f ks p)) :
    Upto f ks s I ok col r (p + 1)
      (fillAt I s bit f.nPoints r p (reached s bit ks.size p g) T) := by
  refine ⟨size_fillAt.trans h.size, fun {q a b} hq ha => ?_⟩
  have h0 := eq_zero_iff_bits.2 fun b => Bool.eq_false_iff.2 fun hb =>
    Nat.lt_irrefl _ ((h.row hp ha).1 hb).1
  rw [testBit_fillAt hs hbit hk hi (fun i => testBit_reached hn hs hbit hg) h.size hp h0 ha,
    h.row hq ha, Nat.lt_succ_iff_lt_or_eq, or_and_right]
  exact or_congr_right (and_congr_right (· ▸ Iff.rfl))

/-- A point where every row is empty. -/
theorem Upto.skip {r p : Nat} {T : Array Nat} (h : Upto f ks s I ok col r p T)
    (hno : ∀ a b, ok b → ¬ RowAt f ks s I p a (col b)) : Upto f ks s I ok col r (p + 1) T := by
  refine ⟨h.size, fun {q a b} hq ha => ?_⟩
  rw [h.row hq ha, Nat.lt_succ_iff_lt_or_eq, or_and_right, or_iff_left]
  rintro ⟨rfl, ho, h⟩
  exact hno a b ho h

/-- Without edges and issue facts, every origin reaches only itself. -/
theorem not_rowAt (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks) {p : Nat}
    (hg : ∀ i j, ¬ EdgeAt f ks p i j) (hi : ∀ e, e < I.io.size → rd I.ip e ≠ p) (a b : Nat) :
    ¬ RowAt f ks s I p a b := by
  rintro (⟨i, hi, rfl, hne, j, hj, rfl, h⟩ | ⟨e, he, hep, _⟩)
  · rcases (reach_iff_here hn (S := (· = j)) (fun _ e => e ▸ (hs.range j _ hj).1)
      (hs.range i _ hi).1).2 ⟨j, rfl, h⟩ with rfl | ⟨_, _, he, _⟩
    · exact hne rfl
    · exact hg _ _ he
  · exact hi e he hep

/-- Nor is there a row if nothing present has a slot that is asked for. -/
theorem not_rowAt_of_bits (hs : s.Ok f ks) (hbit : Asks s ks.size bit ok col) {p : Nat}
    (h0 : foldPresent (fun v i => v ||| rd bit i) s.zs p 0 0 = 0) (a b : Nat) (ho : ok b) :
    ¬ RowAt f ks s I p a (col b) := by
  have none : ∀ j, j ∈ presentList s.zs p → rd s.slot j ≠ col b := by
    intro j hj e
    have h := (hbit j b (hs.range j p hj).1).2 ⟨ho, e⟩
    rw [foldPresent_eq] at h0
    have key : ∀ (l : List Nat) (v : Nat), (v.testBit b = true ∨ j ∈ l) →
        (l.foldl (fun v i => v ||| rd bit i) v).testBit b = true := by
      intro l
      induction l with
      | nil => exact fun v h => h.resolve_right (by simp)
      | cons c l ih =>
        intro v hv
        rw [List.foldl_cons]
        refine ih _ ?_
        rw [Nat.testBit_or, Bool.or_eq_true, List.mem_cons] at *
        rcases hv with hv | rfl | hv
        · exact .inl (.inl hv)
        · exact .inl (.inr h)
        · exact .inr hv
    have := key _ 0 (.inr hj)
    rw [h0, Nat.zero_testBit] at this
    cases this
  rintro (⟨_, _, _, _, j, hj, e, _⟩ | ⟨_, _, _, _, j, hj, e, _⟩) <;> exact none j hj e

theorem initRows_upto (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (hbit : Asks s ks.size bit ok col) (hB : B.Is (Spec.SubsetBase f) f.nPoints kx) {r : Nat}
    (hk : s.k ≤ r) (hi : ∀ e, e < I.io.size → rd I.io e < ks.size ∧ s.k + rd I.il e < r)
    {p : Nat} {es ed x T : Array Nat} (hes : es = B.all.src) (hed : ed = B.all.dst)
    (hx : x = .replicate ks.size 0) (hle : p ≤ f.nPoints) (h : Upto f ks s I ok col r p T) :
    Upto f ks s I ok col r f.nPoints (initRows B (Index.build f.nPoints B.src.size B.at_)
      (Index.build f.nPoints I.io.size I.ip) I.io I.il s.zs s.slot bit B.all.src.size s.k r
      f.nPoints p es ed x T) := by
  have rows {g : Index} {p} (h : rd g.head p = 0) : g.rows p = [] := by
    rw [Index.rows, h, Index.rowsFrom_zero]
  fun_induction initRows with
  | case1 p es ed x T hp h0 ih =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h0
    subst hes hed
    refine ih rfl rfl hx hp (h.skip fun a b ho => ?_)
    rcases h0 with h0 | h0
    · refine not_rowAt hn hs (fun i j he => ?_) (fun e he hep => ?_) a _
      · obtain ⟨e, he, _⟩ := ((edgesAt_is hn hB hp).edge i j).2 he
        simp [Index.fold_eq, rows h0.1.2, h0.1.1] at he
      · have := (Index.mem_rows_build f.nPoints _ _ _ _).2 ⟨hp, he, hep⟩
        simp [rows h0.2] at this
    · exact not_rowAt_of_bits hs hbit h0 a b ho
  | case2 p es ed x T hp _ _ _ _ _ _ _ _ ih =>
    subst hes hed hx
    have hg := edgesAt_is hn hB hp
    exact ih (shrink_fold_push ..) (hB.sizeAll ▸ shrink_fold_push ..) (reached_clear hn hs hbit hg)
      hp (h.fill hn hs hbit hk hi hp hg)
  | case3 p es ed x T hp => exact Nat.le_antisymm hle (Nat.not_lt.1 hp) ▸ h

theorem initRows_all (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (hbit : Asks s ks.size bit ok col) (hB : B.Is (Spec.SubsetBase f) f.nPoints kx)
    (hI : I.Is f kx lx) :
    Upto f ks s I ok col (s.k + ls.size) f.nPoints
      (initRows B (Index.build f.nPoints B.src.size B.at_) (Index.build f.nPoints I.io.size I.ip)
        I.io I.il s.zs s.slot bit B.all.src.size s.k (s.k + ls.size) f.nPoints 0 B.all.src B.all.dst
        (.replicate ks.size 0) (.replicate (f.nPoints * (s.k + ls.size)) 0)) := by
  refine initRows_upto hn hs hbit hB (Nat.le_add_right ..) (fun e he => ?_) rfl rfl rfl
    (Nat.zero_le _) ⟨by simp, by simp [rd_replicate]⟩
  obtain ⟨o, l, ho, hl, _⟩ := (hI.mem _ _ _).1 ⟨e, he, rfl, rfl, rfl⟩
  exact ⟨((hn.origin _ _).1 ho).1, Nat.add_lt_add_left ((hn.loan _ _).1 hl).1 _⟩

/-- The finished table, each row a single number. -/
abbrev Finished (f : Facts) (ks : Array Nat) (s : Slots) (I : Issues) (r : Nat) (T : Array Nat) : Prop :=
  Upto f ks s I (fun _ => True) id r f.nPoints T

theorem initial_upto (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (hB : B.Is (Spec.SubsetBase f) f.nPoints kx) (hI : I.Is f kx lx) :
    Finished f ks s I (s.k + ls.size) (initial B I s ks.size (s.k + ls.size) f.nPoints) :=
  initRows_all hn hs (asks_bits hs) hB hI

/-- Every bit is the number of a slot. -/
theorem Upto.bit_lt (hs : s.Ok f ks) {r : Nat} {T : Array Nat} (h : Finished f ks s I r T)
    (i b : Nat) (hb : (rd T i).testBit b = true) : b < s.k := by
  have hi : i < f.nPoints * r := h.size ▸ Nat.lt_of_not_le fun hle => by simp [rd_of_ge hle] at hb
  have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  rw [← Nat.div_add_mod' i r] at hb
  exact (((h.row (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hi)) (Nat.mod_lt i hr)).1 hb).2.2.lt hs).1

theorem initial_starts (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks) (hI : I.Is f kx lx)
    {T : Array Nat} (h : Finished f ks s I (s.k + ls.size) T) :
    Compress.Starts f (· ∈ ks) (PresentAt ks s) (slotOf kx s) s.k (rd ls) ls.size
      (fun a b p => a < s.k + ls.size ∧ p < f.nPoints ∧
        (rd T (p * (s.k + ls.size) + a)).testBit b = true) := by
  refine ⟨fun a b p ⟨ha, hp, hb⟩ => (rowAt_iff hn hs hI).1 ((h.row hp ha).1 hb).2.2,
    fun a b p hab => ((rowAt_iff hn hs hI).2 hab).imp_left fun hr => ?_⟩
  have ha : a < s.k + ls.size := by
    cases hab with
    | origin ha => exact Nat.lt_add_right _ ((seating hn hs).lt _ _ ha)
    | loan hl => exact Nat.add_lt_add_left hl _
  exact ⟨ha, (hr.lt hs).2, (h.row (hr.lt hs).2 ha).2 ⟨(hr.lt hs).2, trivial, hr⟩⟩

/-! ### The same rows in parts -/

/-- Entry `e` of table number `c` is `F c e`; tables of `m` entries follow each other. -/
def Tables (F : Nat → Nat → Nat) (m c : Nat) (T : Array Nat) : Prop :=
  T.size = c * m ∧ ∀ e, e < c * m → rd T e = F (e / m) (e % m)

theorem append_tables {F : Nat → Nat → Nat} {part : Nat → Array Nat} {m : Nat}
    (hp : ∀ c, (part c).size = m ∧ ∀ e, e < m → rd (part c) e = F c e) (k c : Nat) {T : Array Nat}
    (h : Tables F m c T) : Tables F m (c + k) (append part k c T) := by
  induction k generalizing c T with
  | zero => exact h
  | succ k ih =>
    rw [append, Nat.add_comm k 1, ← Nat.add_assoc]
    refine ih _ ⟨by rw [Array.size_append, h.1, (hp c).1, Nat.succ_mul], fun e he => ?_⟩
    rw [rd, Array.getD_eq_getD_getElem?, Array.getElem?_append, h.1]
    split
    · next hlt => rw [← Array.getD_eq_getD_getElem?, ← rd, h.2 e hlt]
    · next hge =>
      have hge := Nat.not_lt.1 hge
      rw [Nat.succ_mul] at he
      have hd : e / m = c := Nat.div_eq_of_lt_le hge (by rw [Nat.succ_mul]; exact he)
      have hr : e % m = e - c * m := by
        have := Nat.div_add_mod e m
        rw [hd, Nat.mul_comm] at this
        omega
      rw [← Array.getD_eq_getD_getElem?, ← rd, (hp c).2 _ (by omega), hd, hr]

/-- The parts are the initial rows, cut like the solver wants them. -/
theorem initialParts_eq (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (hB : B.Is (Spec.SubsetBase f) f.nPoints kx) (hI : I.Is f kx lx) {w : Nat} (hw : s.k ≤ w * W) :
    initialParts B I s ks.size (s.k + ls.size) f.nPoints w =
      split w (initial B I s ks.size (s.k + ls.size) f.nPoints) := by
  have full := initial_upto hn hs hB hI
  generalize initial B I s ks.size (s.k + ls.size) f.nPoints = x at full ⊢
  have part := fun c => initRows_all hn hs (asks_bitsOf hs c) hB hI
  -- an entry of part `c` has the bits `c * W`, .., `c * W + W - 1` of the full row
  have entry : ∀ (T : Nat → Array Nat), (∀ c, Upto f ks s I (· < W) (c * W + ·) (s.k + ls.size)
      f.nPoints (T c)) → ∀ c, (T c).size = f.nPoints * (s.k + ls.size) ∧
        ∀ e, e < f.nPoints * (s.k + ls.size) → rd (T c) e = (rd x e >>> (c * W)) % 2 ^ W := by
    intro T hT c
    refine ⟨(hT c).size, fun e he => Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.2 ?_⟩
    have hr : 0 < s.k + ls.size := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt he)
    have hp := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ he)
    have ha := Nat.mod_lt e hr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq,
      ← Nat.div_add_mod' e (s.k + ls.size), (hT c).row hp ha, full.row hp ha]
    simp only [id, true_and]
    exact and_left_comm
  have tables := append_tables (entry _ part) (w - 1) 1 (T := _)
    ⟨by rw [Nat.one_mul]; exact (entry _ part 0).1, fun e he => by
      rw [Nat.one_mul] at he
      rw [Nat.div_eq_of_lt he, Nat.mod_eq_of_lt he]
      exact (entry _ part 0).2 e he⟩
  change Tables _ _ _ (initialParts B I s ks.size (s.k + ls.size) f.nPoints w) at tables
  generalize initialParts B I s ks.size (s.k + ls.size) f.nPoints w = T at tables ⊢
  rw [← full.size] at tables
  by_cases h1 : w ≤ 1
  · rw [split, if_pos h1]
    rw [show 1 + (w - 1) = 1 by omega, Tables, Nat.one_mul] at tables
    refine Array.ext tables.1 fun i hi hi' => ?_
    rw [← rd_eq_getElem hi, ← rd_eq_getElem hi', tables.2 i hi', Nat.div_eq_of_lt hi',
      Nat.mod_eq_of_lt hi', Nat.zero_mul, Nat.shiftRight_zero, Nat.mod_eq_of_lt]
    refine Nat.lt_pow_two_of_testBit _ fun b hb => Bool.eq_false_iff.2 fun h => ?_
    have := full.bit_lt hs i b h
    have := Nat.mul_le_mul_right W h1
    omega
  · rw [show 1 + (w - 1) = w by omega] at tables
    have size : (split w x).size = w * x.size := by rw [split, if_neg h1, Array.size_ofFn]
    refine Array.ext (tables.1.trans size.symm) fun i hi hi' => ?_
    rw [← rd_eq_getElem hi, ← rd_eq_getElem hi', rd_split h1, tables.2 i (size ▸ hi'),
      if_pos (size ▸ hi')]

end VP.Exact
