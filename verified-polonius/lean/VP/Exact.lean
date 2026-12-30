/-
# The exact stage

The original rules, restricted to the origins that can matter for what the filters listed.
-/
import VP.Filter
import VP.Init
import VP.Subsets

namespace VP.Exact

/-! ## Code -/

/-- `(u1, u2, p)` for every point `p` whose row `a` contains column `b`. -/
def readPair (T : Array Nat) (r a b u1 u2 : Nat) :
    Nat → Array (Nat × Nat × Nat) → Array (Nat × Nat × Nat)
  | 0, out => out
  | p + 1, out =>
    readPair T r a b u1 u2 p (if bitAt (rd T (p * r + a)) b then out.push (u1, u2, p) else out)

/-- Have `x[i * m + e]` and `y[i * n + p]` a bit in common for some `i < w`? -/
def meet (x y : Array Nat) (m e n p : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => if rd x (i * m + e) &&& rd y (i * n + p) = 0 then meet x y m e n p i else true

/-- `K`: every origin on a static path from a source to a target. -/
def members? (f : Facts) (st : Edges) (us ls lx : Array Nat) (pairs : Array (Nat × Nat)) :
    Option (Array Nat) := do
  let nO := f.nOrigins
  let s := pairs.foldl (fun a r => wr a r.1 1) (Array.replicate nO 0)
  let s ← f.loan_issued_at.fold? nO f.nLoans f.nPoints
    (fun a o l _ => if rd lx l = 0 then a else wr a o 1) s
  let s := st.flow (fun v _ _ => v) (by shrinks) s
  let t := pairs.foldl (fun a r => wr a r.2 1) (Array.replicate nO 0)
  let t ← if ls.isEmpty then some t else do
    -- any origin that can be live
    let t := us.foldl (fun a u => wr a u 1) t
    let t ← f.use_of_var_derefs_origin.fold? f.nVars nO (fun a _ o => wr a o 1) t
    f.drop_of_var_derefs_origin.fold? f.nVars nO (fun a _ o => wr a o 1) t
  -- backwards from the targets, inside what the sources reach
  let t := st.flowBack (fun v _ a => v &&& rd s a) (by shrinks) (t.mapIdx fun o v => v &&& rd s o)
  return support t 0 #[]

/-- `pairs`: suspicious `(u1, u2)`; `rows`: suspicious `(point, loan)`. The result lists the
errors among them: `(loan, point)` and `(u1, u2, point)`. -/
def run? (f : Facts) (cfg st : Edges) (us : Array Nat) (pairs rows : Array (Nat × Nat)) :
    Option (Array (Nat × Nat) × Array (Nat × Nat × Nat)) := do
  let n := f.nPoints
  let ls := support (rows.foldl (fun a r => wr a r.2 1) (Array.replicate f.nLoans 0)) 0 #[]
  let lx := number ls 0 (Array.replicate f.nLoans 0)
  let ks ← members? f st us ls lx pairs
  let kx := number ks 0 (Array.replicate f.nOrigins 0)
  let s ← slots? f cfg us ks 0 (Slots.start n)
  let r := s.k + ls.size
  let B ← f.base? kx
  let I ← issues? f kx lx
  -- bit `j` of `kill[p]`: loan `ls[j]` is killed at `p`
  let kill ← f.loan_killed_at.fold? f.nLoans n
    (fun a l p => if rd lx l = 0 then a else orAt a p (1 <<< (rd lx l - 1))) (Array.replicate n 0)
  -- the solver wants words: `w` for `s.k` slots
  let w := (s.k + W - 1) / W
  let live := split w s.live
  let T := solve (Adj.build n cfg.dst cfg.src) (Adj.build n cfg.src cfg.dst) n r s.k w live
    (initialParts B I s ks.size r n w) fun a p q =>
      if a < s.k then bitAt (rd live (a / W * n + q)) (a % W) else !bitAt (rd kill p) (a - s.k)
  let S := pairs.foldl (fun out c =>
    let b := rd s.slot (rd kx c.2 - 1)
    readPair T r (b / W * (n * r) + rd s.slot (rd kx c.1 - 1)) (b % W) c.1 c.2 n out) #[]
  let E := rows.foldl (fun out c =>
    if meet T live (n * r) (c.1 * r + (s.k + (rd lx c.2 - 1))) n c.1 w = false then out
    else out.push (c.2, c.1)) #[]
  return (E, S)

/-! ## Contracts -/

variable {f : Facts} {cfg st : Edges} {us ls lx ks : Array Nat} {pairs rows : Array (Nat × Nat)}
  {E : Array (Nat × Nat)} {S : Array (Nat × Nat × Nat)}

/-- Reached from the first origin of a pair, or from where a listed loan is issued. -/
def Source (f : Facts) (ls : Array Nat) (pairs : Array (Nat × Nat)) (o : Nat) : Prop :=
  (∃ a b, (a, b) ∈ pairs ∧ Theory.StaticReach f a o) ∨ ∃ l, l ∈ ls ∧ Theory.LoanReach f l o

/-- The second origin of a pair or, if there are loans to decide, any origin that may be live. -/
def Target (f : Facts) (ls : Array Nat) (pairs : Array (Nat × Nat)) (o : Nat) : Prop :=
  (∃ a, (a, o) ∈ pairs) ∨ ((∃ l, l ∈ ls) ∧ (f.universal_region.Has o ∨
    (∃ v, f.use_of_var_derefs_origin.Has v o) ∨ ∃ v, f.drop_of_var_derefs_origin.Has v o))

/-! ### Tables of marks

`members?` works on tables of 0s and 1s. -/

/-- `a` marks the numbers with `P`: entry `i` is 1 if `P i`, else 0. -/
structure Marks (a : Array Nat) (n : Nat) (P : Nat → Prop) : Prop where
  size : a.size = n
  bit : ∀ i b, (rd a i).testBit b = true ↔ b = 0 ∧ P i

namespace Marks
variable {a a' : Array Nat} {n : Nat} {P Q : Nat → Prop}

theorem empty (n : Nat) : Marks (Array.replicate n 0) n fun _ => False :=
  ⟨by simp, fun i b => by simp [rd_replicate]⟩

theorem congr (h : Marks a n P) (e : ∀ i, P i ↔ Q i) : Marks a n Q :=
  ⟨h.size, fun i b => by rw [h.bit, e]⟩

theorem mem_support (h : Marks a n P) {i : Nat} : i ∈ support a 0 #[] ↔ P i := by
  simp [VP.mem_support, ne_zero_iff_bit, h.bit]

theorem lt (h : Marks a n P) {i : Nat} (hi : P i) : i < n := by
  rw [← h.size]
  exact Nat.lt_of_not_le fun hle => VP.mem_support.1 (h.mem_support.2 hi) (rd_of_ge hle)

theorem write (h : Marks a n P) {i : Nat} (hi : i < n) :
    Marks (wr a i 1) n fun j => P j ∨ i = j where
  size := by rw [size_wr, h.size]
  bit j b := by
    rw [rd_wr, h.size]
    split
    · next hj => simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hj.1]
    · next hj => rw [h.bit]; grind

/-- Mark after mark: item `c` marks the numbers with `R c`. -/
theorem foldl {α : Type} {step : Array Nat → α → Array Nat} {R : α → Nat → Prop}
    (h : Marks a n P) (l : List α)
    (hstep : ∀ a P c, c ∈ l → Marks a n P → Marks (step a c) n fun i => P i ∨ R c i) :
    Marks (l.foldl step a) n fun i => P i ∨ ∃ c, c ∈ l ∧ R c i := by
  induction l generalizing a P with
  | nil => exact h.congr fun i => by simp
  | cons c l ih =>
    exact (ih (hstep a P c (by simp) h) fun a P d hd => hstep a P d (by simp [hd])).congr
      fun i => by simp [or_assoc]

/-- Mark `ix c` for every item `c` of an array. -/
theorem array {α : Type} (h : Marks a n P) {l : Array α} (ix : α → Nat)
    (hl : ∀ c, c ∈ l → ix c < n) :
    Marks (l.foldl (fun a c => wr a (ix c) 1) a) n fun i => P i ∨ ∃ c, c ∈ l ∧ ix c = i := by
  rw [← Array.foldl_toList]
  exact (h.foldl (R := (ix · = ·)) l.toList fun a P c hc h =>
    h.write (hl c (Array.mem_toList_iff.1 hc))).congr fun i => by simp

/-- Mark the second column of a relation. -/
theorem rel2 {m : Nat} {r : Rel2} (h : Marks a n P)
    (hr : r.fold? m n (fun a _ y => wr a y 1) a = some a') :
    Marks a' n fun i => P i ∨ ∃ x, r.Has x i := by
  obtain ⟨rfl, hb⟩ := Rel2.fold?_some hr
  exact (h.foldl (R := fun c i => c.2 = i) r.toList fun a P c hc h =>
    h.write (hb _ _ (Rel2.mem_toList.1 hc)).2).congr fun i => by simp [Rel2.mem_toList]

/-- Mark the first column of the rows whose second entry passes a test. -/
theorem rel3 {m k : Nat} {r : Rel3} {no : Nat → Prop} [DecidablePred no] (h : Marks a n P)
    (hr : r.fold? n m k (fun a x y _ => if no y then a else wr a x 1) a = some a') :
    Marks a' n fun i => P i ∨ ∃ y z, ¬ no y ∧ r.Has i y z := by
  obtain ⟨rfl, hb⟩ := Rel3.fold?_some hr
  refine (h.foldl (R := fun c i => ¬ no c.2.1 ∧ c.1 = i) r.toList fun a P c hc h => ?_).congr
    fun i => by simp only [Prod.exists, Rel3.mem_toList]; grind
  dsimp only
  split
  · exact h.congr fun i => by simp [*]
  · exact (h.write (hb _ _ _ (Rel3.mem_toList.1 hc)).1).congr fun i => by simp [*]

/-- The marks of `a` that are also in `a'`. -/
theorem inter (h : Marks a n P) (h' : Marks a' n Q) :
    Marks (a.mapIdx fun i v => v &&& rd a' i) n fun i => Q i ∧ P i where
  size := by simp [h.size]
  bit i b := by
    have e : rd (a.mapIdx fun i v => v &&& rd a' i) i = rd a i &&& rd a' i := by
      simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
      cases a[i]? <;> simp
    rw [e, Nat.testBit_and, Bool.and_eq_true, h.bit, h'.bit]
    grind

/-- A search from the marks of `a`. Only bit 0 is in play, and self-loops add nothing. -/
theorem search {en : Nat → Prop} {adj : Nat → Nat → Prop} {r : Nat → Nat → Nat → Prop}
    (h : Marks a n P) (hsize : a'.size = n)
    (hbit : ∀ p b, (rd a' p).testBit b = true ↔ Reach (fun p => (rd a p).testBit b = true)
      (fun p q => r p q b) (fun _ => True) (fun _ => True) p)
    (hr : ∀ p q, r p q 0 ↔ p ≠ q ∧ adj p q ∧ en q) :
    Marks a' n (Reach P adj (fun _ => True) en) where
  size := hsize
  bit p b := by
    rw [hbit]
    constructor
    · intro hp
      induction hp with
      | seed hp => exact ⟨((h.bit ..).1 hp).1, .seed ((h.bit ..).1 hp).2⟩
      | step _ _ hpq _ ih =>
        obtain ⟨rfl, ih⟩ := ih
        have ⟨_, hpq, hq⟩ := (hr ..).1 hpq
        exact ⟨rfl, .step ih trivial hpq hq⟩
    · rintro ⟨rfl, hp⟩
      induction hp with
      | seed hp => exact .seed ((h.bit ..).2 ⟨rfl, hp⟩)
      | @step x y _ _ hxy hy ih =>
        by_cases e : x = y
        · exact e ▸ ih
        · exact .step ih trivial ((hr ..).2 ⟨e, hxy, hy⟩) trivial

/-- Forwards along the static graph. -/
theorem flow (hst : Filter.StaticIs f st) (h : Marks a f.nOrigins P)
    (htr : Shrinks fun v _ _ => v) : Marks (st.flow (fun v _ _ => v) htr a) f.nOrigins
      (Reach P (Theory.StaticEdge f) (fun _ => True) fun _ => True) :=
  h.search (by rw [Edges.size_flow, h.size])
    (Edges.flow_spec (ok := fun _ _ _ => True) hst h.size fun _ _ _ _ => by simp)
    fun _ _ => by simp [Theory.StaticEdge]

/-- Backwards along the static graph, never leaving the marks of `a'`. -/
theorem flowBack (hst : Filter.StaticIs f st) (h : Marks a f.nOrigins P)
    (h' : Marks a' f.nOrigins Q) (htr : Shrinks fun v _ p => v &&& rd a' p) :
    Marks (st.flowBack (fun v _ p => v &&& rd a' p) htr a) f.nOrigins
      (Reach P (fun x y => Theory.StaticEdge f y x) (fun _ => True) Q) :=
  h.search (by rw [Edges.size_flowBack, h.size])
    (Edges.flowBack_spec (ok := fun _ p b => (rd a' p).testBit b = true) hst h.size
      fun _ _ _ _ => by simp [Nat.testBit_and])
    fun p q => by simp only [h'.bit, Theory.StaticEdge, ne_eq, true_and, and_assoc, eq_comm]

end Marks

/-! ### Which origins matter -/

/-- Sources are closed under static edges. -/
theorem Source.step {a b : Nat} (h : Source f ls pairs a) (he : Theory.StaticEdge f a b) :
    Source f ls pairs b := by
  rcases h with ⟨a', b', hp, hr⟩ | ⟨l, hl, hr⟩
  · exact .inl ⟨a', b', hp, .step hr he⟩
  · exact .inr ⟨l, hl, hr.trans (.step .refl he)⟩

/-- One search finds all sources. -/
theorem Source.iff_reach {o : Nat} : Source f ls pairs o ↔
    Reach (fun a => (∃ b, (a, b) ∈ pairs) ∨ ∃ l p, l ∈ ls ∧ f.loan_issued_at.Has a l p)
      (Theory.StaticEdge f) (fun _ => True) (fun _ => True) o := by
  constructor
  · rintro (⟨a, b, hp, hr⟩ | ⟨l, hl, a, p, hi, hr⟩)
    · exact Theory.reach_of_seeds (fun _ h => .seed (h ▸ .inl ⟨b, hp⟩))
        ((Theory.staticReach_iff_reach f).1 hr)
    · exact Theory.reach_of_seeds (fun _ h => .seed (h ▸ .inr ⟨l, p, hl, hi⟩))
        ((Theory.staticReach_iff_reach f).1 hr)
  · intro h
    induction h with
    | seed h =>
      rcases h with ⟨b, hp⟩ | ⟨l, p, hl, hi⟩
      · exact .inl ⟨_, b, hp, .refl⟩
      · exact .inr ⟨l, hl, _, p, hi, .refl⟩
    | step _ _ he _ ih => exact ih.step he

/-- If there are loans to decide, whatever is live is a target. -/
theorem Target.of_live {l o p : Nat} (hl : l ∈ ls) (h : Spec.OriginLiveOnEntry f o p) :
    Target f ls pairs o := by
  rcases h with ⟨v, _, h⟩ | ⟨v, _, h⟩ | ⟨h, _⟩
  · exact .inr ⟨⟨l, hl⟩, .inr (.inr ⟨v, h⟩)⟩
  · exact .inr ⟨⟨l, hl⟩, .inr (.inl ⟨v, h⟩)⟩
  · exact .inr ⟨⟨l, hl⟩, .inl h⟩

/-- The last step of `members?`: from tables of the sources `s` and the targets `t` to `K`. -/
theorem Marks.members {s t : Array Nat} (hst : Filter.StaticIs f st)
    (hs : Marks s f.nOrigins (Source f ls pairs)) (ht : Marks t f.nOrigins (Target f ls pairs))
    {htr : Shrinks fun v _ a => v &&& rd s a}
    (h : support (st.flowBack (fun v _ a => v &&& rd s a) htr (t.mapIdx fun o v => v &&& rd s o))
      0 #[] = ks) :
    ks.toList.Nodup ∧ (∀ o, o ∈ ks → o < f.nOrigins) ∧
      ∀ o, o ∈ ks ↔ Source f ls pairs o ∧ Theory.CanReach f (Target f ls pairs) o := by
  subst h
  have h := ((ht.inter hs).flowBack hst hs htr).congr fun _ =>
    (Theory.inter_canReach_iff_reach f fun _ _ => Source.step).symm
  exact ⟨nodup_support _, fun _ ho => h.lt (h.mem_support.1 ho), fun _ => h.mem_support⟩

/-- `members?` lists, once each, the origins on a static path from a source to a target. -/
theorem members?_some (hst : Filter.StaticIs f st) (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u)
    (hub : ∀ u, f.universal_region.Has u → u < f.nOrigins)
    (hlx : ∀ l, rd lx l ≠ 0 ↔ l ∈ ls) (hp : ∀ a b, (a, b) ∈ pairs → a < f.nOrigins ∧ b < f.nOrigins)
    (h : members? f st us ls lx pairs = some ks) :
    ks.toList.Nodup ∧ (∀ o, o ∈ ks → o < f.nOrigins) ∧
      ∀ o, o ∈ ks ↔ Source f ls pairs o ∧ Theory.CanReach f (Target f ls pairs) o := by
  simp only [members?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨s, hs, h⟩ := h
  have hS := (((Marks.empty _).array Prod.fst fun c hc => (hp c.1 c.2 hc).1).rel3 hs).congr
    (Q := fun a => (∃ b, (a, b) ∈ pairs) ∨ ∃ l p, l ∈ ls ∧ f.loan_issued_at.Has a l p)
    fun a => by simp [hlx]
  have hS := (hS.flow hst (by shrinks)).congr fun _ => Source.iff_reach.symm
  have hT := (Marks.empty f.nOrigins).array Prod.snd fun c hc => (hp c.1 c.2 hc).2
  split at h
  · next hls =>
    refine hS.members hst (hT.congr fun o => ?_) (Option.some.inj h)
    simp [Target, Array.isEmpty_iff.1 hls]
  · next hls =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨t, hu, t', hd, h⟩ := h
    have hT := ((hT.array id fun u hu => hub u ((hus u).1 hu)).rel2 hu).rel2 hd
    refine hS.members hst (hT.congr fun o => ?_) (Option.some.inj h)
    have ⟨l, hl⟩ : ∃ l, l ∈ ls := Array.exists_mem_of_ne_empty _ (mt Array.isEmpty_iff.2 hls)
    simp only [Target, id, hus]
    grind

theorem members?_none (h : members? f st us ls lx pairs = none) : ¬ f.WF := by
  intro wf
  simp only [members?, Option.bind_eq_bind, Option.pure_def] at h
  obtain h | ⟨s, h⟩ := bind_none h
  · obtain ⟨o, l, p, hr, hn⟩ := Rel3.fold?_none h
    exact hn (wf.loan_issued_at o l p hr)
  split at h
  · cases h
  obtain h | ⟨t, h⟩ := bind_none h
  · obtain ⟨v, o, hr, hn⟩ := Rel2.fold?_none h
    exact hn (wf.use_of_var_derefs_origin v o hr)
  obtain h | ⟨t, h⟩ := bind_none h
  · obtain ⟨v, o, hr, hn⟩ := Rel2.fold?_none h
    exact hn (wf.drop_of_var_derefs_origin v o hr)
  cases h

/-! ### From slots back to origins

`Compress` relates slots to origins, `solve_spec` says what the solver computes on slots. What is
left is to match the two: that the solver gets the edges, the live slots and the kills it needs. -/

namespace Run
variable {kx kill T : Array Nat} {s : Slots} {B : Base} {I : Issues}

theorem live_iff (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks) {q b : Nat} :
    (rd s.live q).testBit b = true ↔ Compress.SlotLive f (· ∈ ks) (slotOf kx s) b q := by
  rw [hs.liveBit]
  constructor
  · rintro ⟨i, hi, hl, hb⟩
    exact ⟨_, mem_iff_rd.2 ⟨i, hi, rfl⟩, hl, (slotOf_rd hn hi).trans hb⟩
  · rintro ⟨o, ho, hl, hb⟩
    obtain ⟨i, hi, rfl⟩ := mem_iff_rd.1 ho
    exact ⟨i, hi, hl, (slotOf_rd hn hi).symm.trans hb⟩

/-- Bit `j` of `kill[p]`: the loan `ls[j]` is killed at `p`. -/
theorem kill_iff (hn : Numbered f ks ls kx lx)
    (h : f.loan_killed_at.fold? f.nLoans f.nPoints
      (fun a l p => if rd lx l = 0 then a else orAt a p (1 <<< (rd lx l - 1)))
      (Array.replicate f.nPoints 0) = some kill) (j p : Nat) (hj : j < ls.size) :
    (rd kill p).testBit j = true ↔ f.loan_killed_at.Has (rd ls j) p := by
  obtain ⟨rfl, hb⟩ := Rel2.fold?_some h
  rw [testBit_foldl_orAt_if (no := fun c : Nat × Nat => rd lx c.1 = 0) (ix := fun c => c.2)
    (val := fun c => 1 <<< (rd lx c.1 - 1))]
  simp only [rd_replicate, ite_self, Nat.zero_testBit, Bool.false_eq_true, false_or,
    Array.size_replicate, Prod.exists, Rel2.mem_toList, Nat.one_shiftLeft, Nat.testBit_two_pow,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, l, _, hk, h0, rfl, hl⟩
    rw [((hn.loan l j).1 (by omega)).2]
    exact hk
  · intro hk
    have := (hn.loan _ j).2 ⟨hj, rfl⟩
    exact ⟨(hb _ _ hk).2, _, _, hk, by omega, rfl, by omega⟩

/-- Slots are the only columns that are live. -/
theorem live_lt (hs : s.Ok f ks) (q b : Nat) (h : (rd s.live q).testBit b = true) : b < s.k := by
  obtain ⟨i, hi, hl, rfl⟩ := (hs.liveBit q b).1 h
  exact hs.lt i q (hs.live i q hi hl)

/-- Enough words for all slots. -/
theorem le_words (k : Nat) : k ≤ (k + W - 1) / W * W := by simp only [W]; omega

theorem live_split (hs : s.Ok f ks) {q b : Nat} (hq : q < f.nPoints) :
    (rd (split ((s.k + W - 1) / W) s.live) (b / W * f.nPoints + q)).testBit (b % W) = true ↔
      (rd s.live q).testBit b = true := by
  have := testBit_split (le_words s.k) (live_lt hs) (b := b) (hs.sizeLive.symm ▸ hq)
  rwa [hs.sizeLive] at this

/-- The test that `run?` gives to the solver, for a row and a point that exist. -/
theorem keep_iff (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (hkill : ∀ j p, j < ls.size →
      ((rd kill p).testBit j = true ↔ f.loan_killed_at.Has (rd ls j) p))
    {a : Nat} (ha : a < s.k + ls.size) (p : Nat) {q : Nat} (hq : q < f.nPoints) :
    (if a < s.k then
      bitAt (rd (split ((s.k + W - 1) / W) s.live) (a / W * f.nPoints + q)) (a % W)
    else !bitAt (rd kill p) (a - s.k)) = true ↔
      Compress.Keep f (· ∈ ks) (slotOf kx s) s.k (rd ls) a p q := by
  unfold Compress.Keep
  split
  · next h =>
    rw [bitAt_eq, live_split hs hq, live_iff hn hs]
    exact ⟨fun hl => ⟨fun _ => hl, fun i hi => by omega⟩, fun hk => hk.1 h⟩
  · next h =>
    rw [bitAt_eq, Bool.not_eq_true', ← Bool.not_eq_true, hkill _ _ (by omega)]
    constructor
    · intro hk
      refine ⟨fun h' => absurd h' h, fun i hi => ?_⟩
      rwa [hi, Nat.add_sub_cancel_left] at hk
    · exact fun hk => hk.2 _ (by omega)

/-- The solver is given lists of predecessors and lists of successors. -/
theorem mem_adj {g : Edges} {n : Nat} {R : Nat → Nat → Prop} (hg : g.Is n n R) {p q : Nat} :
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

/-- `Flow` never changes the row, so `keep` only matters for the rows that `init` has. -/
theorem flow_mono {init init' keep keep' : Nat → Nat → Nat → Prop} {edge edge' : Nat → Nat → Prop}
    {live live' : Nat → Nat → Prop} {r : Nat} (hi : ∀ a b p, init a b p → a < r ∧ init' a b p)
    (hs : ∀ a b p q, a < r → edge p q → keep a p q → live b q →
      edge' p q ∧ keep' a p q ∧ live' b q) {a b p : Nat} (h : Flow init edge keep live a b p) :
    a < r ∧ Flow init' edge' keep' live' a b p := by
  induction h with
  | init h => exact (hi _ _ _ h).imp_right .init
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, .trans ih₁.2 ih₂.2⟩
  | step _ he hk hl ih =>
    have ⟨he, hk, hl⟩ := hs _ _ _ _ ih.1 he hk hl
    exact ⟨ih.1, .step ih.2 he hk hl⟩

/-- `solve_spec` for tables cut into words, and relations that agree with what the solver gets. -/
theorem solve_iff {preds succs : Adj} {n r k w : Nat} {live T : Array Nat}
    {keep : Nat → Nat → Nat → Bool} {edge live' : Nat → Nat → Prop}
    {keep' : Nat → Nat → Nat → Prop} (hsize : T.size = n * r) (hlsize : live.size = n) (hk : k ≤ r)
    (hw : k ≤ w * W) (hT : ∀ i b, (rd T i).testBit b = true → b < k)
    (hL : ∀ q b, (rd live q).testBit b = true → b < k)
    (hpreds : ∀ p q, p ∈ preds.list q ↔ edge p q) (hsuccs : ∀ p q, q ∈ succs.list p ↔ edge p q)
    (hedge : ∀ p q, edge p q → p < n ∧ q < n)
    (hkeep : ∀ a p q, a < r → q < n → (keep a p q = true ↔ keep' a p q))
    (hlive : ∀ b q, (rd live q).testBit b = true ↔ live' b q)
    {a b p : Nat} (ha : a < r) (hp : p < n) :
    Cell n r (solve preds succs n r k w (split w live) (split w T) keep) p a b ↔
      Flow (fun a b p => a < r ∧ p < n ∧ (rd T (p * r + a)).testBit b = true) edge keep' live'
        a b p := by
  have hcell {p a b} (hp : p < n) (ha : a < r) :
      Cell n r (split w T) p a b ↔ (rd T (p * r + a)).testBit b = true := by
    have := testBit_split hw hT (b := b) (hsize.symm ▸ row_lt hp ha)
    rwa [hsize] at this
  have hl {b q} (hq : q < n) :
      (rd (split w live) (b / W * n + q)).testBit (b % W) = true ↔ live' b q := by
    have := testBit_split hw hL (b := b) (hlsize.symm ▸ hq)
    rwa [hlsize, hlive] at this
  rw [solve_spec preds succs n r k w _ _ keep hk hw (split_word hw hL) (split_word hw hT)
    (fun p a b hp ha h => hT _ _ ((hcell hp ha).1 h))
    (fun q p h => (hedge p q ((hpreds p q).1 h)).1)
    (fun q p h => (hsuccs p q).2 ((hpreds p q).1 h)) ha hp]
  constructor <;> intro h <;> refine (flow_mono (r := r) (fun a b p h => ?_)
    (fun a b p q ha he hk hl' => ?_) h).2
  · exact ⟨h.2.1, h.2.1, h.1, (hcell h.1 h.2.1).1 h.2.2⟩
  · exact ⟨(hpreds p q).1 he.2, (hkeep a p q ha he.1).1 hk, (hl he.1).1 hl'⟩
  · exact ⟨h.1, h.2.1, h.1, (hcell h.2.1 h.1).2 h.2.2⟩
  · have hq := (hedge p q he).2
    exact ⟨⟨hq, (hpreds p q).2 he⟩, (hkeep a p q ha hq).2 hk, (hl hq).2 hl'⟩

/-- What the solver's table `T` says about origins: at point `p`, row `slot a` holds the slots of
the supersets of `a`, and row `s.k + j` those of the origins that contain the loan `ls[j]`. -/
structure TableOk (f : Facts) (ks ls kx : Array Nat) (s : Slots) (T : Array Nat) : Prop where
  subset : ∀ {a b p}, PresentAt ks s a p → PresentAt ks s b p → a ≠ b →
    (Cell f.nPoints (s.k + ls.size) T p (slotOf kx s a) (slotOf kx s b) ↔ Spec.Subset f a b p)
  contains : ∀ {j o p}, j < ls.size → PresentAt ks s o p →
    (Cell f.nPoints (s.k + ls.size) T p (s.k + j) (slotOf kx s o) ↔
      Spec.OriginContainsLoanOnEntry f o (rd ls j) p)

theorem solve_ok (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    (hkill : ∀ j p, j < ls.size →
      ((rd kill p).testBit j = true ↔ f.loan_killed_at.Has (rd ls j) p))
    (hB : B.Is (Spec.SubsetBase f) f.nPoints kx) (hI : I.Is f kx lx) (hK : Theory.Convex f (· ∈ ks))
    (hL : ∀ l, l ∈ ls → ∀ a c, Theory.LoanReach f l a → c ∈ ks → Theory.StaticReach f a c →
      a ∈ ks)
    (hT : solve (Adj.build f.nPoints cfg.dst cfg.src) (Adj.build f.nPoints cfg.src cfg.dst)
      f.nPoints (s.k + ls.size) s.k ((s.k + W - 1) / W) (split ((s.k + W - 1) / W) s.live)
      (split ((s.k + W - 1) / W) (initial B I s ks.size (s.k + ls.size) f.nPoints))
      (fun a p q => if a < s.k then
        bitAt (rd (split ((s.k + W - 1) / W) s.live) (a / W * f.nPoints + q)) (a % W)
        else !bitAt (rd kill p) (a - s.k)) = T) :
    TableOk f ks ls kx s T := by
  have hseat := seating hn hs
  have hstart := initial_upto hn hs hB hI
  have hinit := initial_starts hn hs hI hstart
  have key := fun {a b p : Nat} => solve_iff (a := a) (b := b) (p := p)
    hstart.size hs.sizeLive (Nat.le_add_right ..) (le_words s.k) (hstart.bit_lt hs) (live_lt hs)
    (fun _ _ => (mem_adj hcfg).1) (fun _ _ => (mem_adj hcfg).2) hcfg.bound
    (fun _ p _ ha => keep_iff hn hs hkill ha p) fun _ _ => live_iff hn hs
  rw [hT] at key
  constructor
  · intro a b p ha hb hne
    have ⟨i, hi, _⟩ := ha
    rw [key (Nat.lt_add_right _ (hseat.lt _ _ ha)) (hs.range i p hi).2]
    exact Compress.subset_iff hK hseat hinit ha hb hne
  · intro j o p hj ho
    have ⟨i, hi, _⟩ := ho
    rw [key (Nat.add_lt_add_left hj _) (hs.range i p hi).2]
    exact Compress.contains_iff hj (hL _ (mem_iff_rd.2 ⟨j, hj, rfl⟩)) hseat hinit ho

/-! ### Reading off the errors -/

theorem meet_iff {x y : Array Nat} {m e n p w : Nat} : meet x y m e n p w = true ↔
    ∃ i j, i < w ∧ (rd x (i * m + e)).testBit j = true ∧ (rd y (i * n + p)).testBit j = true := by
  induction w with
  | zero => simp [meet]
  | succ w ih =>
    unfold meet
    split
    · next h =>
      rw [ih]
      simp only [eq_zero_iff_bits, Nat.testBit_and] at h
      constructor
      · exact fun ⟨i, j, hi, h⟩ => ⟨i, j, by omega, h⟩
      · rintro ⟨i, j, hi, hx, hy⟩
        refine ⟨i, j, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) ?_, hx, hy⟩
        rintro rfl
        simpa [hx, hy] using h j
    · next h =>
      obtain ⟨j, h⟩ := ne_zero_iff_bit.1 h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      exact iff_of_true rfl ⟨w, j, Nat.lt_succ_self _, h⟩

/-- Row `s.k + j` meets the live slots at `p` iff something live at `p` contains the loan
`ls[j]`. -/
theorem loan_iff (hT : TableOk f ks ls kx s T) (hn : Numbered f ks ls kx lx) (hs : s.Ok f ks)
    {j p : Nat} (hj : j < ls.size) (hp : p < f.nPoints)
    (hK : ∀ o, Theory.LoanReach f (rd ls j) o → Spec.OriginLiveOnEntry f o p → o ∈ ks) :
    meet T (split ((s.k + W - 1) / W) s.live) (f.nPoints * (s.k + ls.size))
      (p * (s.k + ls.size) + (s.k + j)) f.nPoints p ((s.k + W - 1) / W) = true ↔
      Spec.LoanLiveAt f (rd ls j) p := by
  rw [meet_iff]
  constructor
  · rintro ⟨i, b, _, hc, hl⟩
    have e := Solve.column (i := i) (split_word (le_words s.k) (live_lt hs) _ _ hl)
    have hl := (live_split hs hp (b := i * W + b)).1 (by rw [e.1, e.2]; exact hl)
    have hc : Cell f.nPoints (s.k + ls.size) T p (s.k + j) (i * W + b) := by
      rw [Cell, e.1, e.2]; exact hc
    obtain ⟨o, ho, hl, hb⟩ := (live_iff hn hs).1 hl
    exact ⟨o, (hT.contains hj ((seating hn hs).live o p ho hl)).1 (hb ▸ hc), hl⟩
  · rintro ⟨o, hc, hl⟩
    have ho := hK o (Theory.contains_loanReach f hc) hl
    have hb := (live_iff hn hs).2 ⟨o, ho, hl, rfl⟩
    exact ⟨_, _, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (live_lt hs _ _ hb)
      (Nat.mul_comm .. ▸ le_words s.k)), (hT.contains hj ((seating hn hs).live o p ho hl)).2 hc,
      (live_split hs hp).2 hb⟩

/-- Nothing holds at a point that the input does not mention. -/
theorem subset_lt (hb : ∀ a b p, Spec.SubsetBase f a b p → p < f.nPoints)
    (he : ∀ p q, f.cfg_edge.Has p q → q < f.nPoints) {a b p : Nat} (h : Spec.Subset f a b p) :
    p < f.nPoints := by
  induction h with
  | base h => exact hb _ _ _ h
  | trans _ _ ih _ => exact ih
  | step _ h _ _ _ => exact he _ _ h

theorem mem_readPair {r a b u1 u2 n : Nat} {out : Array (Nat × Nat × Nat)} {x : Nat × Nat × Nat} :
    x ∈ readPair T r a b u1 u2 n out ↔
      x ∈ out ∨ ∃ p, p < n ∧ (rd T (p * r + a)).testBit b = true ∧ x = (u1, u2, p) := by
  induction n generalizing out with
  | zero => simp [readPair]
  | succ p ih =>
    rw [readPair, ih, bitAt_eq]
    split <;> grind

theorem mem_readPairs {r n : Nat} (row : Nat → Nat) (l : List (Nat × Nat))
    {out : Array (Nat × Nat × Nat)} {a b p : Nat} :
    (a, b, p) ∈ l.foldl (fun out c => readPair T r (row c.2 / W * (n * r) + row c.1) (row c.2 % W)
      c.1 c.2 n out) out ↔ (a, b, p) ∈ out ∨ (a, b) ∈ l ∧ p < n ∧ Cell n r T p (row a) (row b) := by
  induction l generalizing out with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih, mem_readPair]
    simp only [Nat.add_left_comm _ (_ / W * _), Cell]
    grind

end Run

/-- Of what is listed, `run?` confirms exactly the errors. -/
theorem run?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (hst : Filter.StaticIs f st)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u)
    (hub : ∀ u, f.universal_region.Has u → u < f.nOrigins)
    (hpairs : ∀ a b, (a, b) ∈ pairs → f.universal_region.Has a ∧ f.universal_region.Has b ∧
      a ≠ b ∧ Theory.StaticReach f a b)
    (hrows : ∀ p l, (p, l) ∈ rows → p < f.nPoints ∧ l < f.nLoans)
    (h : run? f cfg st us pairs rows = some (E, S)) :
    (∀ l p, (l, p) ∈ E ↔ (p, l) ∈ rows ∧ Spec.LoanLiveAt f l p) ∧
      ∀ a b p, (a, b, p) ∈ S ↔ (a, b) ∈ pairs ∧ Spec.Subset f a b p := by
  unfold run? at h
  extract_lets n ls lx at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨ks, hks, s, hs, B, hB, I, hI, kill, hkill, rfl, rfl⟩ := h
  -- `ls` lists the loans of `rows`, and `lx` numbers them
  have hmark := (Marks.empty f.nLoans).array Prod.snd fun c hc => (hrows c.1 c.2 hc).2
  have hls : ∀ {p l}, (p, l) ∈ rows → l ∈ ls := fun h => hmark.mem_support.2 (.inr ⟨_, h, rfl⟩)
  have hloan : ∀ l j, rd lx l = j + 1 ↔ j < ls.size ∧ rd ls j = l :=
    rd_number (nodup_support _) fun l hl => hmark.lt (hmark.mem_support.1 hl)
  have hlx : ∀ l, rd lx l ≠ 0 ↔ l ∈ ls := fun l => by
    rw [mem_iff_rd, ← exists_congr (hloan l)]
    exact ⟨Nat.exists_eq_succ_of_ne_zero, fun ⟨_, h⟩ => by omega⟩
  -- `ks` lists the origins that matter
  have ⟨hd, hb, hK⟩ := members?_some hst hus hub hlx
    (fun a b h => ⟨hub a (hpairs a b h).1, hub b (hpairs a b h).2.1⟩) hks
  have hconv : Theory.Convex f (· ∈ ks) := fun a b c ha hc hab hbc =>
    (hK b).2 (Theory.convex_inter_canReach f (fun _ _ => Source.step) a b c ((hK a).1 ha)
      ((hK c).1 hc) hab hbc)
  have hclosed := fun l (hl : l ∈ ls) a c ha (hc : c ∈ ks) hac =>
    (hK a).2 (Theory.loanClosed_inter_canReach f (fun _ ho => .inr ⟨l, hl, ho⟩) a c ha
      ((hK c).1 hc) hac)
  -- so the table is right
  have hn : Numbered f ks ls _ lx := ⟨rd_number hd hb, hloan⟩
  have hs := slots?_some hcfg hus hb hs
  have ⟨hB, hsub⟩ := Facts.base?_some hB
  have parts : initialParts B I s ks.size (s.k + ls.size) n _ = split _ (initial B I s _ _ n) :=
    initialParts_eq hn hs hB (issues?_some hI) (Run.le_words s.k)
  rw [parts]
  have hT := Run.solve_ok hcfg hn hs (Run.kill_iff hn hkill) hB (issues?_some hI) hconv hclosed rfl
  generalize solve _ _ _ _ _ _ _ _ _ = T at hT ⊢
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  constructor
  · have hrow : ∀ {p l}, (p, l) ∈ rows →
        (¬ meet T (split ((s.k + W - 1) / W) s.live) (f.nPoints * (s.k + ls.size))
          (p * (s.k + ls.size) + (s.k + (rd lx l - 1))) f.nPoints p ((s.k + W - 1) / W) = false ↔
          Spec.LoanLiveAt f l p) := by
      intro p l h
      obtain ⟨j, hj, rfl⟩ := mem_iff_rd.1 (hls h)
      rw [(hloan _ j).2 ⟨hj, rfl⟩, Nat.add_sub_cancel, Bool.not_eq_false]
      exact Run.loan_iff hT hn hs hj (hrows p _ h).1 fun o hr hl =>
        (hK o).2 ⟨.inr ⟨_, hls h, hr⟩, o, .of_live (hls h) hl, .refl⟩
    intro l p
    rw [mem_foldl_push rows.toList
      (fun c => meet T _ _ (c.1 * (s.k + ls.size) + (s.k + (rd lx c.2 - 1))) _ c.1 _ = false)
      (fun c => (c.2, c.1))]
    constructor
    · rintro (h | ⟨c, hc, hw, h⟩)
      · simp at h
      · cases h
        have hc := Array.mem_toList_iff.1 hc
        exact ⟨hc, (hrow hc).1 hw⟩
    · exact fun ⟨h, hl⟩ => .inr ⟨(p, l), Array.mem_toList_iff.2 h, (hrow h).2 hl, rfl⟩
  · intro a b p
    refine (Run.mem_readPairs (slotOf _ s) pairs.toList).trans ?_
    simp only [Array.not_mem_empty, false_or, Array.mem_toList_iff]
    refine and_congr_right fun h => ?_
    -- both origins are universal, hence present everywhere
    have pres : ∀ {u}, u ∈ ks → f.universal_region.Has u → p < f.nPoints → PresentAt ks s u p := by
      intro u hu hr hp
      obtain ⟨i, hi, rfl⟩ := mem_iff_rd.1 hu
      exact ⟨i, hs.universal i p hi hr hp, rfl⟩
    have ⟨ha, hb, hne, hab⟩ := hpairs a b h
    have ha := pres ((hK a).2 ⟨.inl ⟨a, b, h, .refl⟩, b, .inl ⟨a, h⟩, hab⟩) ha
    have hb := pres ((hK b).2 ⟨.inl ⟨a, b, h, hab⟩, b, .inl ⟨a, h⟩, .refl⟩) hb
    refine ⟨fun ⟨hp, hw⟩ => (hT.subset (ha hp) (hb hp) hne).1 hw, fun hw => ?_⟩
    have hp := Run.subset_lt hsub (fun _ _ h => (hcfg.bound _ _ h).2) hw
    exact ⟨hp, (hT.subset (ha hp) (hb hp) hne).2 hw⟩

/-- `run?` gives up only on input with an id out of range. -/
theorem run?_none (h : run? f cfg st us pairs rows = none) : ¬ f.WF := by
  intro wf
  simp only [run?, Option.bind_eq_bind, Option.pure_def] at h
  obtain h | ⟨ks, h⟩ := bind_none h
  · exact members?_none h wf
  obtain h | ⟨s, h⟩ := bind_none h
  · exact slots?_none h wf
  obtain h | ⟨B, h⟩ := bind_none h
  · exact Facts.base?_none h wf
  obtain h | ⟨I, h⟩ := bind_none h
  · exact issues?_none h wf
  obtain h | ⟨kill, h⟩ := bind_none h
  · obtain ⟨l, p, hr, hn⟩ := Rel2.fold?_none h
    exact hn (wf.loan_killed_at l p hr)
  cases h

end VP.Exact
