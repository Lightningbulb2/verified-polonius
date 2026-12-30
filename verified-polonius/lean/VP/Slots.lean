/-
# Slots

The exact stage keeps one bit per pair of origins at every point. Hundreds of origins may matter
in a function, but only a handful at any one point. So origins get *slots*, the way a compiler
assigns registers: two origins share a slot only if they are never present at the same point.
-/
import VP.Live

namespace VP.Exact

/-! ## Code -/

/-- Bit `j` of `x[p]`, for all `p`, as a relation: `(j, p)` is a row `(js[i], ps[i])`. -/
def bitRows (x : Array Nat) (p : Nat) (js ps : Array Nat) : Array Nat × Array Nat :=
  if h : p < x.size then
    let w := x[p]
    if w = 0 then bitRows x (p + 1) js ps
    else bitRows x (p + 1) (foldBits (fun a j => a.push j) 0 w js)
      (foldBits (fun a _ => a.push p) 0 w ps)
  else (js, ps)
termination_by x.size - p

/-- `i` plus the number of low bits set in `w`: the first bit that is free. -/
def freeBit (w i : Nat) : Nat :=
  if h : w &&& 1 = 1 then freeBit (w >>> 1) (i + 1) else i
termination_by w
decreasing_by exact shift_lt (by rintro rfl; simp at h)

/-- Give each of the origins at positions `j ..< m` of this group the first slot that is free at
all points where the origin is present. `g` lists these points; `occ[p]` holds the slots taken
at `p`; `k` is one more than the largest slot. -/
def colorAll (g : Adj) (m j : Nat) (slot occ : Array Nat) (k : Nat) :
    Array Nat × Array Nat × Nat :=
  if j < m then
    let c := freeBit (g.toIndex.fold j (fun acc i => acc ||| rd occ (rd g.val i)) 0) 0
    let v := 1 <<< c
    colorAll g m (j + 1) (slot.push c) (g.toIndex.fold j (fun a i => orAt a (rd g.val i) v) occ)
      (max k (c + 1))
  else (slot, occ, k)
termination_by m - j

/-- `2 ^ slot[i], ..` for the positions `i ..< hi`. -/
def slotBits (slot : Array Nat) (i hi : Nat) (out : Array Nat) : Array Nat :=
  if i < hi then slotBits slot (i + 1) hi (out.push (1 <<< rd slot i)) else out
termination_by hi - i

/-- `z[p] |= y[q]` for every edge `p -> q`. -/
def stepBack (g : Edges) (y : Array Nat) (i : Nat) (z : Array Nat) : Array Nat :=
  if h : i < g.src.size then stepBack g y (i + 1) (orAt z g.src[i] (rd y (rd g.dst i))) else z
termination_by g.src.size - i

/-- The members of `K` are known by their positions in the array `ks`. An origin is *present* at a
point where it is live or about to be; universal origins are present everywhere. Origins that
are present at the same point have different slots. -/
structure Slots where
  /-- slot of each position -/
  slot : Array Nat
  /-- slots taken at each point -/
  occ : Array Nat
  /-- number of slots -/
  k : Nat
  /-- bit `j` of `zs[c][p]`: position `63 * c + j` is present at `p` -/
  zs : Array (Array Nat)
  /-- slots of the live origins, by point -/
  live : Array Nat

/-- No member of `K` seated yet. -/
def Slots.start (n : Nat) : Slots :=
  { slot := #[], occ := Array.replicate n 0, k := 0, zs := #[], live := Array.replicate n 0 }

/-- Seat the members of `K` from position `lo` on, 63 at a time. -/
def slots? (f : Facts) (cfg : Edges) (us ks : Array Nat) (lo : Nat) (s : Slots) :
    Option Slots := do
  if lo < ks.size then
    let hi := min (lo + W) ks.size
    let unit := unitBits ks lo hi 0 (Array.replicate f.nOrigins 0)
    let y ← Live.image? f cfg us unit
    let ub := us.foldl (fun acc u => acc ||| rd unit u) 0
    let z := stepBack cfg y 0 (y.map (· ||| ub))
    let (js, ps) := bitRows z 0 #[] #[]
    let ⟨slot, occ, k, zs, live⟩ := s
    let (slot, occ, k) := colorAll (Adj.build W js ps) (hi - lo) 0 slot occ k
    let live := orImage (slotBits slot lo hi #[]) y 0 0 0 live
    slots? f cfg us ks (lo + W) { slot, occ, k, zs := zs.push z, live }
  else return s
termination_by ks.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- `step` once for every position present at `p`. -/
@[specialize] def foldPresent {σ : Type} (step : σ → Nat → σ) (zs : Array (Array Nat)) (p c : Nat)
    (s : σ) : σ :=
  if h : c < zs.size then foldPresent step zs p (c + 1) (foldBits step (W * c) (rd zs[c] p) s)
  else s
termination_by zs.size - c

/-! ## Contracts -/

/-- The positions present at `p`. Specification only. -/
def presentList (zs : Array (Array Nat)) (p : Nat) : List Nat :=
  foldPresent (fun l i => l ++ [i]) zs p 0 []

/-- Collecting the positions first and folding over them later is the same. -/
private theorem foldl_foldPresent {σ : Type} (step : σ → Nat → σ) (zs : Array (Array Nat))
    (p c : Nat) (l : List Nat) (s : σ) :
    (foldPresent (fun l i => l ++ [i]) zs p c l).foldl step s =
      foldPresent step zs p c (l.foldl step s) := by
  fun_induction foldPresent (fun l i => l ++ [i]) zs p c l with
  | case1 c l h ih =>
    rw [ih, foldPresent.eq_def step zs p c, dif_pos h, foldBits_eq, foldBits_eq]
    simp [List.foldl_append, ← List.flatMap_def]
  | case2 c l h => rw [foldPresent, dif_neg h]

/-- `foldPresent` is the fold over `presentList`. -/
theorem foldPresent_eq {σ : Type} (step : σ → Nat → σ) (zs : Array (Array Nat)) (p : Nat) (s : σ) :
    foldPresent step zs p 0 s = (presentList zs p).foldl step s :=
  (foldl_foldPresent step zs p 0 [] s).symm

/-- What `slots?` guarantees about the origins `ks`. -/
structure Slots.Ok (f : Facts) (ks : Array Nat) (s : Slots) : Prop where
  sizeSlot : s.slot.size = ks.size
  sizeLive : s.live.size = f.nPoints
  range : ∀ i p, i ∈ presentList s.zs p → i < ks.size ∧ p < f.nPoints
  /-- live origins are present -/
  live : ∀ i p, i < ks.size → Spec.OriginLiveOnEntry f (rd ks i) p → i ∈ presentList s.zs p
  /-- so are those about to be live -/
  next : ∀ i p q, i < ks.size → f.cfg_edge.Has p q → Spec.OriginLiveOnEntry f (rd ks i) q →
    i ∈ presentList s.zs p
  /-- and universal ones, everywhere -/
  universal : ∀ i p, i < ks.size → f.universal_region.Has (rd ks i) → p < f.nPoints →
    i ∈ presentList s.zs p
  /-- origins present at the same point have different slots -/
  inj : ∀ i j p, i ∈ presentList s.zs p → j ∈ presentList s.zs p → rd s.slot i = rd s.slot j →
    i = j
  lt : ∀ i p, i ∈ presentList s.zs p → rd s.slot i < s.k
  /-- `s.live[p]`: the slots of the origins live at `p` -/
  liveBit : ∀ p b, (rd s.live p).testBit b = true ↔
    ∃ i, i < ks.size ∧ Spec.OriginLiveOnEntry f (rd ks i) p ∧ rd s.slot i = b

variable {f : Facts} {cfg : Edges} {us ks : Array Nat} {s : Slots}

/-! ### The parts of a round -/

/-- `bitRows` appends the pairs `(j, q)`, `q ≥ p`, with bit `j` of `x[q]` set, as two columns. -/
private theorem bitRows_eq (x : Array Nat) (p : Nat) (js ps : Array Nat) : ∃ l : List (Nat × Nat),
    bitRows x p js ps = (js ++ (l.map (·.1)).toArray, ps ++ (l.map (·.2)).toArray) ∧
      ∀ j q, (j, q) ∈ l ↔ p ≤ q ∧ (rd x q).testBit j = true := by
  fun_induction bitRows x p js ps with
  | case1 p js ps h w hw ih =>
    obtain ⟨l, e, hl⟩ := ih
    have : rd x p = 0 := (rd_eq_getElem h).trans hw
    exact ⟨l, e, by grind⟩
  | case2 p js ps h w hw ih =>
    obtain ⟨l, e, hl⟩ := ih
    have : rd x p = w := rd_eq_getElem h
    refine ⟨(bitsFrom 0 w).map (·, p) ++ l, ?_, fun j q => ?_⟩
    · rw [e, foldBits_eq, foldBits_eq]; simp [Function.comp_def]
    · simp only [List.mem_append, List.mem_map, mem_bitsFrom, hl]; grind
  | case3 p js ps h =>
    refine ⟨[], by simp, fun j q => ?_⟩
    have : p ≤ q → rd x q = 0 := fun _ => rd_of_ge (by omega)
    grind

/-- What `colorAll` is given: under `j`, the points `p` with bit `j` of `x[p]` set. -/
private theorem mem_list_bitRows (x : Array Nat) (j p : Nat) :
    p ∈ (Adj.build W (bitRows x 0 #[] #[]).1 (bitRows x 0 #[] #[]).2).list j ↔
      j < W ∧ (rd x p).testBit j = true := by
  obtain ⟨l, e, hl⟩ := bitRows_eq x 0 #[] #[]
  have := hl j p
  rw [List.mem_iff_getElem?] at this
  simp only [Adj.mem_list_build, e, Array.empty_append, List.getElem?_toArray, List.getElem?_map,
    Option.map_eq_some_iff]
  grind

/-- The bit that `freeBit` finds is not set. -/
private theorem testBit_freeBit (w i : Nat) :
    i ≤ freeBit w i ∧ w.testBit (freeBit w i - i) = false := by
  fun_induction freeBit w i with
  | case1 w i h ih =>
    rw [Nat.testBit_shiftRight, ← Nat.add_sub_assoc ih.1, Nat.add_comm 1,
      Nat.add_sub_add_right] at ih
    exact ⟨by omega, ih.2⟩
  | case2 w i h => simpa using h

private theorem testBit_one_shiftLeft (c b : Nat) : (1 <<< c).testBit b = true ↔ b = c := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [eq_comm]

private theorem rd_slotBits (slot : Array Nat) (i hi : Nat) (out : Array Nat) (j : Nat) :
    rd (slotBits slot i hi out) j = if j < out.size then rd out j
      else if i + (j - out.size) < hi then 1 <<< rd slot (i + (j - out.size)) else 0 := by
  fun_induction slotBits slot i hi out with
  | case1 i out h ih => rw [ih, rd_push, Array.size_push]; grind
  | case2 i out h => have := @rd_of_ge out j; grind

private theorem stepBack_eq (g : Edges) (y : Array Nat) (i : Nat) (z : Array Nat) :
    stepBack g y i z = (List.range' i (g.src.size - i)).foldl
      (fun z e => orAt z (rd g.src e) (rd y (rd g.dst e))) z := by
  fun_induction stepBack g y i z with
  | case1 i z h ih =>
    rw [ih, ← rd_eq_getElem h, show g.src.size - i = g.src.size - (i + 1) + 1 by omega]
    rfl
  | case2 i z h => simp [show g.src.size - i = 0 by omega]

/-- `stepBack` adds what `y` says about the successors. -/
private theorem testBit_stepBack {n m : Nat} {R : Nat → Nat → Prop} (hg : cfg.Is n m R)
    (y z : Array Nat) (p b : Nat) :
    (rd (stepBack cfg y 0 z) p).testBit b = true ↔ (rd z p).testBit b = true ∨
      p < z.size ∧ ∃ q, R p q ∧ (rd y q).testBit b = true := by
  rw [stepBack_eq, testBit_foldl_orAt]
  refine or_congr_right (and_congr_right fun _ => ?_)
  simp only [← hg.edge, Edges.Edge, List.mem_range'_1]
  constructor
  · rintro ⟨e, he, hp, hb⟩
    exact ⟨_, ⟨e, by omega, hp, rfl⟩, hb⟩
  · rintro ⟨_, ⟨e, he, hp, rfl⟩, hb⟩
    exact ⟨e, by omega, hp, hb⟩

/-! ### Seating -/

/-- Origin `o` is *present* at `p`: it is live there or at a successor, or it is universal. -/
private def Present (f : Facts) (o p : Nat) : Prop :=
  p < f.nPoints ∧ (Spec.OriginLiveOnEntry f o p ∨
    (∃ q, f.cfg_edge.Has p q ∧ Spec.OriginLiveOnEntry f o q) ∨ f.universal_region.Has o)

/-- The first `n` origins have slots, and `occ` says which slots are taken where. -/
private structure Seated (f : Facts) (ks : Array Nat) (n : Nat) (slot occ : Array Nat) (k : Nat) :
    Prop where
  sizeSlot : slot.size = n
  sizeOcc : occ.size = f.nPoints
  occ : ∀ p b, (rd occ p).testBit b = true ↔
    ∃ i, i < n ∧ Present f (rd ks i) p ∧ rd slot i = b
  inj : ∀ i j p, i < n → j < n → Present f (rd ks i) p → Present f (rd ks j) p →
    rd slot i = rd slot j → i = j
  lt : ∀ i, i < n → rd slot i < k

/-- The origin at position `n` may take slot `c` if `c` is free wherever that origin is present.
These points are `val i` for the `i` in `l`. -/
private theorem Seated.push {n k c : Nat} {slot occ : Array Nat} {l : List Nat} {val : Nat → Nat}
    (h : Seated f ks n slot occ k) (hl : ∀ p, (∃ i, i ∈ l ∧ val i = p) ↔ Present f (rd ks n) p)
    (hc : ∀ i, i ∈ l → (rd occ (val i)).testBit c = false) :
    Seated f ks (n + 1) (slot.push c) (l.foldl (fun a i => orAt a (val i) (1 <<< c)) occ)
      (max k (c + 1)) := by
  have hrd : ∀ i, rd (slot.push c) i = if i = n then c else rd slot i := by
    intro i; rw [rd_push, h.sizeSlot]
  have hfree : ∀ i p, i < n → Present f (rd ks i) p → Present f (rd ks n) p → rd slot i ≠ c := by
    intro i p hi hp hq e
    obtain ⟨r, hr, rfl⟩ := (hl p).2 hq
    have := (h.occ _ _).2 ⟨i, hi, hp, e⟩
    simp [hc r hr] at this
  constructor
  · simp [h.sizeSlot]
  · rw [size_foldl_orAt, h.sizeOcc]
  · intro p b
    rw [testBit_foldl_orAt, h.occ, h.sizeOcc]
    simp only [testBit_one_shiftLeft, hrd]
    constructor
    · rintro (⟨i, hi, hp, hb⟩ | ⟨-, i, hi, hp, hb⟩)
      · exact ⟨i, by omega, hp, by rw [if_neg (by omega), hb]⟩
      · exact ⟨n, by omega, (hl p).1 ⟨i, hi, hp⟩, by rw [if_pos rfl, hb]⟩
    · rintro ⟨i, hi, hp, hb⟩
      split at hb
      · next e =>
        subst e
        obtain ⟨r, hr, e⟩ := (hl p).2 hp
        exact .inr ⟨hp.1, r, hr, e, hb.symm⟩
      · exact .inl ⟨i, by omega, hp, hb⟩
  · intro i j p hi hj hpi hpj
    have := h.inj i j p
    have := hfree i p
    have := hfree j p
    simp only [hrd]
    grind
  · intro i hi
    have := h.lt i
    rw [hrd]
    split <;> omega

/-- `colorAll` seats the origins at positions `lo + j` for `j < m`, and nobody moves. -/
private theorem colorAll_seated {g : Adj} {lo m j k : Nat} {slot occ : Array Nat}
    (hg : ∀ j p, j < m → (p ∈ g.list j ↔ Present f (rd ks (lo + j)) p)) (hj : j ≤ m)
    (h : Seated f ks (lo + j) slot occ k) :
    Seated f ks (lo + m) (colorAll g m j slot occ k).1 (colorAll g m j slot occ k).2.1
        (colorAll g m j slot occ k).2.2 ∧
      ∀ i, i < lo + j → rd (colorAll g m j slot occ k).1 i = rd slot i := by
  fun_induction colorAll g m j slot occ k with
  | case1 j slot occ k hm c v ih =>
    have hc : ∀ i, i ∈ g.toIndex.rows j → (rd occ (rd g.val i)).testBit c = false := by
      intro i hi
      have := (testBit_freeBit (g.toIndex.fold j (fun acc i => acc ||| rd occ (rd g.val i)) 0) 0).2
      rw [← Bool.not_eq_true, Index.fold_eq, testBit_foldl_or] at this
      rw [← Bool.not_eq_true]
      exact fun h => this (.inr ⟨i, hi, by simpa only [c, Index.fold_eq] using h⟩)
    simp only [Index.fold_eq] at ih ⊢
    obtain ⟨h₁, h₂⟩ := ih (by omega) (h.push (fun p => by rw [← hg j p hm, Adj.mem_list]) hc)
    refine ⟨h₁, fun i hi => ?_⟩
    rw [h₂ i (by omega), rd_push, if_neg (by have := h.sizeSlot; omega)]
  | case2 j slot occ k hm =>
    obtain rfl : j = m := by omega
    exact ⟨h, fun _ _ => rfl⟩

/-! ### Rounds -/

/-- Bit `b` of a word stands for the origin at position `lo + b`: `x[p]` says which origins `o` at
positions `lo ..< hi` satisfy `P o p`. -/
private def GroupBits (ks : Array Nat) (lo hi : Nat) (P : Nat → Nat → Prop) (x : Array Nat) :
    Prop :=
  ∀ p b, (rd x p).testBit b = true ↔ lo + b < hi ∧ P (rd ks (lo + b)) p

private theorem groupBits_unit {lo hi : Nat} (hks : ∀ o, o ∈ ks → o < f.nOrigins) (hW : hi ≤ lo + W)
    (hhi : hi ≤ ks.size) :
    GroupBits ks lo hi (· = ·) (unitBits ks lo hi 0 (Array.replicate f.nOrigins 0)) := by
  intro o b
  rw [testBit_unitBits, rd_replicate, ite_self, Nat.zero_testBit, Array.size_replicate]
  constructor
  · rintro (h | ⟨-, hb, e, -⟩)
    · cases h
    · exact ⟨hb, e⟩
  · rintro ⟨hb, rfl⟩
    refine .inr ⟨by omega, hb, rfl, hks _ ?_⟩
    rw [rd_eq_getElem (by omega)]
    exact Array.getElem_mem _

private theorem groupBits_live (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) {lo hi : Nat} {unit y : Array Nat}
    (hu : GroupBits ks lo hi (· = ·) unit) (h : Live.image? f cfg us unit = some y) :
    y.size = f.nPoints ∧ GroupBits ks lo hi (Spec.OriginLiveOnEntry f) y := by
  obtain ⟨hn, hy⟩ := Live.image?_some hcfg hus h
  refine ⟨hn, fun p b => ?_⟩
  rw [hy]
  constructor
  · rintro ⟨o, hl, ho⟩
    obtain ⟨hb, rfl⟩ := (hu o b).1 ho
    exact ⟨hb, hl⟩
  · rintro ⟨hb, hl⟩
    exact ⟨_, hl, (hu _ b).2 ⟨hb, rfl⟩⟩

private theorem groupBits_present (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) {lo hi : Nat} {unit y : Array Nat}
    (hu : GroupBits ks lo hi (· = ·) unit) (hn : y.size = f.nPoints)
    (hy : GroupBits ks lo hi (Spec.OriginLiveOnEntry f) y) :
    GroupBits ks lo hi (Present f)
      (stepBack cfg y 0 (y.map (· ||| us.foldl (fun acc u => acc ||| rd unit u) 0))) := by
  intro p b
  have hub : (us.foldl (fun acc u => acc ||| rd unit u) 0).testBit b = true ↔
      lo + b < hi ∧ f.universal_region.Has (rd ks (lo + b)) := by
    rw [← Array.foldl_toList, testBit_foldl_or, Nat.zero_testBit]
    constructor
    · rintro (h | ⟨u, hm, h⟩)
      · cases h
      · obtain ⟨hb, rfl⟩ := (hu u b).1 h
        exact ⟨hb, (hus _).1 (Array.mem_toList_iff.1 hm)⟩
    · rintro ⟨hb, h⟩
      exact .inr ⟨_, Array.mem_toList_iff.2 ((hus _).2 h), (hu _ b).2 ⟨hb, rfl⟩⟩
  have hmap : ∀ v, rd (y.map (· ||| v)) p = if p < f.nPoints then rd y p ||| v else 0 := by
    intro v
    simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    grind
  rw [testBit_stepBack hcfg, hmap, Array.size_map, hn]
  simp only [hy _ b, Present]
  by_cases hp : p < f.nPoints
  · rw [if_pos hp, Nat.testBit_or, Bool.or_eq_true, hy p b, hub]
    grind
  · simp [hp]

/-- The invariant of `slots?`: the origins at positions below `n` are done. -/
private structure Slots.Upto (f : Facts) (ks : Array Nat) (n : Nat) (s : Slots) : Prop where
  seated : Seated f ks n s.slot s.occ s.k
  sizeLive : s.live.size = f.nPoints
  present : ∀ i p, i ∈ presentList s.zs p ↔ i < n ∧ Present f (rd ks i) p
  liveBit : ∀ p b, (rd s.live p).testBit b = true ↔
    ∃ i, i < n ∧ Spec.OriginLiveOnEntry f (rd ks i) p ∧ rd s.slot i = b

private theorem Slots.Upto.start (f : Facts) (ks : Array Nat) :
    (Slots.start f.nPoints).Upto f ks 0 := by
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [Slots.start, rd_replicate, presentList, foldPresent]

private theorem lt_size_of_testBit {a : Array Nat} {i b : Nat} (h : (rd a i).testBit b = true) :
    i < a.size := by
  refine Nat.lt_of_not_le fun hi => ?_
  simp [rd_of_ge hi] at h

private theorem Slots.Upto.ok (h : s.Upto f ks ks.size)
    (hcfg : ∀ p q, f.cfg_edge.Has p q → p < f.nPoints) : s.Ok f ks where
  sizeSlot := h.seated.sizeSlot
  sizeLive := h.sizeLive
  range i p hi := ⟨((h.present i p).1 hi).1, ((h.present i p).1 hi).2.1⟩
  live i p hi hl :=
    have hp := lt_size_of_testBit ((h.liveBit p _).2 ⟨i, hi, hl, rfl⟩)
    (h.present i p).2 ⟨hi, h.sizeLive ▸ hp, .inl hl⟩
  next i p q hi he hl := (h.present i p).2 ⟨hi, hcfg p q he, .inr (.inl ⟨q, he, hl⟩)⟩
  universal i p hi hu hp := (h.present i p).2 ⟨hi, hp, .inr (.inr hu)⟩
  inj i j p hi hj :=
    have hi := (h.present i p).1 hi
    have hj := (h.present j p).1 hj
    h.seated.inj i j p hi.1 hj.1 hi.2 hj.2
  lt i p hi := h.seated.lt i ((h.present i p).1 hi).1
  liveBit := h.liveBit

/-- One more group at the end is folded over last. -/
private theorem foldPresent_push {σ : Type} (step : σ → Nat → σ) (zs : Array (Array Nat))
    (z : Array Nat) (p c : Nat) (s : σ) (hc : c ≤ zs.size) :
    foldPresent step (zs.push z) p c s =
      foldBits step (W * zs.size) (rd z p) (foldPresent step zs p c s) := by
  fun_induction foldPresent step zs p c s with
  | case1 c s h ih =>
    rw [foldPresent, dif_pos (by rw [Array.size_push]; omega), Array.getElem_push_lt h, ih h]
  | case2 c s h =>
    obtain rfl : c = zs.size := by omega
    rw [foldPresent, dif_pos (by simp), Array.getElem_push_eq, foldPresent, dif_neg (by simp)]

private theorem mem_presentList_push {zs : Array (Array Nat)} {z : Array Nat} {i p : Nat} :
    i ∈ presentList (zs.push z) p ↔
      i ∈ presentList zs p ∨ ∃ j, i = W * zs.size + j ∧ (rd z p).testBit j = true := by
  rw [presentList, foldPresent_push _ _ _ _ _ _ (Nat.zero_le _), foldBits_eq]
  simp [presentList, ← List.flatMap_def, mem_bitsFrom]

/-- One round of `slots?`: the origins at positions `lo ..< hi` join. -/
private theorem Slots.Upto.round {lo hi k : Nat} {y z slot occ : Array Nat}
    (h : s.Upto f ks lo) (hlo : lo = W * s.zs.size) (hle : lo ≤ hi) (hW : hi ≤ lo + W)
    (hn : y.size = f.nPoints) (hy : GroupBits ks lo hi (Spec.OriginLiveOnEntry f) y)
    (hz : GroupBits ks lo hi (Present f) z)
    (hc : colorAll (Adj.build W (bitRows z 0 #[] #[]).1 (bitRows z 0 #[] #[]).2) (hi - lo) 0
      s.slot s.occ s.k = (slot, occ, k)) :
    Slots.Upto f ks hi { slot, occ, k, zs := s.zs.push z,
                         live := orImage (slotBits slot lo hi #[]) y 0 0 0 s.live } := by
  have hg : ∀ j p, j < hi - lo →
      (p ∈ (Adj.build W (bitRows z 0 #[] #[]).1 (bitRows z 0 #[] #[]).2).list j ↔
        Present f (rd ks (lo + j)) p) := by
    intro j p hj
    rw [mem_list_bitRows, hz p j]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  obtain ⟨h₁, h₂⟩ := colorAll_seated hg (Nat.zero_le _) h.seated
  rw [hc] at h₁ h₂
  rw [show lo + (hi - lo) = hi by omega] at h₁
  refine ⟨h₁, by rw [size_orImage, h.sizeLive], fun i p => ?_, fun p b => ?_⟩
  · rw [mem_presentList_push, h.present, ← hlo]
    simp only [hz p _]
    constructor
    · rintro (⟨hi, hp⟩ | ⟨j, rfl, hj⟩)
      · exact ⟨by omega, hp⟩
      · exact hj
    · rintro ⟨hi, hp⟩
      by_cases hl : i < lo
      · exact .inl ⟨hl, hp⟩
      · exact .inr ⟨i - lo, by omega, by rw [show lo + (i - lo) = i by omega]; exact ⟨hi, hp⟩⟩
  · simp only [testBit_orImage, h.liveBit, rd_slotBits, Array.size_empty, Nat.not_lt_zero,
      if_false, Nat.sub_zero]
    constructor
    · rintro (⟨i, hi, hl, rfl⟩ | ⟨-, j, hj, hb⟩)
      · exact ⟨i, by omega, hl, h₂ i hi⟩
      · obtain ⟨hj, hl⟩ := (hy p j).1 hj
        rw [if_pos hj, testBit_one_shiftLeft] at hb
        exact ⟨lo + j, hj, hl, hb.symm⟩
    · rintro ⟨i, hi, hl, rfl⟩
      by_cases hil : i < lo
      · exact .inl ⟨i, hil, hl, (h₂ i hil).symm⟩
      · have e : lo + (i - lo) = i := by omega
        have hj := (hy p (i - lo)).2 (by rw [e]; exact ⟨hi, hl⟩)
        exact .inr ⟨h.sizeLive ▸ hn ▸ lt_size_of_testBit hj, i - lo, hj,
          by rw [e, if_pos hi, testBit_one_shiftLeft]⟩

/-- The loop, from any round on. -/
private theorem slots?_upto (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) (hks : ∀ o, o ∈ ks → o < f.nOrigins)
    {lo : Nat} {s s' : Slots} (hs : s.Upto f ks (min lo ks.size)) (hlo : lo = W * s.zs.size)
    (h : slots? f cfg us ks lo s = some s') : s'.Upto f ks ks.size := by
  rw [slots?] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    have hW := Nat.min_le_left (lo + W) ks.size
    have hu := groupBits_unit hks hW (Nat.min_le_right ..)
    obtain ⟨hn, hy⟩ := groupBits_live hcfg hus hu hy
    rw [Nat.min_eq_left (by omega)] at hs
    have hs := hs.round hlo (by omega) hW hn hy (groupBits_present hcfg hus hu hn hy) rfl
    exact slots?_upto hcfg hus hks hs (by rw [hlo, Array.size_push, Nat.mul_add_one]) h
  · rw [Nat.min_eq_right (by omega)] at hs
    cases h
    exact hs
termination_by ks.size - lo
decreasing_by simp only [W]; omega

/-- `slots?` seats every origin of `ks`. -/
theorem slots?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) (hks : ∀ o, o ∈ ks → o < f.nOrigins)
    (h : slots? f cfg us ks 0 (Slots.start f.nPoints) = some s) : s.Ok f ks := by
  have hs := Slots.Upto.start f ks
  rw [← Nat.zero_min ks.size] at hs
  exact (slots?_upto hcfg hus hks hs rfl h).ok fun p q he => (hcfg.bound p q he).1

/-- Only `image?` can fail. -/
private theorem slots?_fail {lo : Nat} {s : Slots} (h : slots? f cfg us ks lo s = none) :
    ¬ f.WF := by
  rw [slots?] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_none_iff] at h
    cases hy : Live.image? f cfg us
        (unitBits ks lo (min (lo + W) ks.size) 0 (Array.replicate f.nOrigins 0)) with
    | none => exact Live.image?_none hy
    | some y => exact slots?_fail (h y hy)
  · cases h
termination_by ks.size - lo
decreasing_by simp only [W]; omega

/-- `slots?` fails only if an id is out of range. -/
theorem slots?_none (h : slots? f cfg us ks 0 (Slots.start f.nPoints) = none) : ¬ f.WF :=
  slots?_fail h

end VP.Exact
