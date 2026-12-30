/-
# Stages S and L: what could be an error at all

Both ignore part of the control flow. They never miss an error, but what they list still has to
be confirmed by the exact stage. In code that compiles they usually list nothing.
-/
import VP.Live

namespace VP.Filter

/-- For every `u` of `us`: the origins `us[lo + j]` in `x[u]` but not in `no[u]`. -/
def pairsOf (us : Array Nat) (lo : Nat) (x no : Array Nat) (i : Nat) (out : Array (Nat × Nat)) :
    Array (Nat × Nat) :=
  if h : i < us.size then
    pairsOf us lo x no (i + 1)
      (foldBits (fun out j => out.push (rd us j, us[i])) lo (andNot (rd x us[i]) (rd no us[i])) out)
  else out
termination_by us.size - i

/-- Does some `x[u]` have a bit that `no[u]` has not? -/
def anyPair (us x no : Array Nat) (i : Nat) : Bool :=
  if h : i < us.size then
    if andNot (rd x us[i]) (rd no us[i]) = 0 then anyPair us x no (i + 1) else true
  else false
termination_by us.size - i

/-- Undeclared pairs of universal origins `(u1, u2)`, `u1 ≠ u2`, with a static path between
them, `u1` among `us[lo ..< hi]`. -/
def subsetChunk? (f : Facts) (st : Edges) (us : Array Nat) (lo hi : Nat)
    (out : Array (Nat × Nat)) : Option (Array (Nat × Nat)) := do
  let unit := unitBits us lo hi 0 (Array.replicate f.nOrigins 0)
  let x := st.spread (fun v _ _ => v) (by shrinks)
    (unitBits us lo hi 0 (Array.replicate f.nOrigins 0))
  if anyPair us x unit 0 then
    let known ← f.known_placeholder_subset.edges? f.nOrigins f.nOrigins
    let no := known.spread (fun v _ _ => v) (by shrinks) unit
    return pairsOf us lo x no 0 out
  else return out

/-- `subsetChunk?` for `us[lo], us[lo + 1], ..`, up to 63 at a time. -/
def subsetChunks? (f : Facts) (st : Edges) (us : Array Nat) (lo : Nat) (out : Array (Nat × Nat)) :
    Option (Array (Nat × Nat)) := do
  if lo < us.size then
    let out ← subsetChunk? f st us lo (min (lo + W) us.size) out
    subsetChunks? f st us (lo + W) out
  else return out
termination_by us.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- Pairs of different universal origins connected in the static graph but not declared. -/
def subsets? (f : Facts) (st : Edges) (us : Array Nat) : Option (Array (Nat × Nat)) :=
  if us.size ≤ 1 then some #[] else subsetChunks? f st us 0 #[]

/-! Stage L asks for every group of loans where they are invalidated. If there are many groups,
tables for several of them are made in one scan of `loan_invalidated_at`; else every group reads
the rows. -/

/-- `g` tables, one after the other, or none if `g ≤ 1`: bit `j` of entry `p` of table `k` says that
the loan `inv[base + k * W + j]` is invalidated at `p`. `num[inv[i]]` is `i + 1`. -/
def tables? (f : Facts) (num : Array Nat) (base g : Nat) : Option (Array Nat) :=
  if g ≤ 1 then some #[] else
    let start := num.map fun i => (i - 1 - base) / W * f.nPoints
    let bit := num.map fun i => if base < i then rd pow2 ((i - 1 - base) % W) else 0
    f.loan_invalidated_at.fold? f.nPoints f.nLoans (fun t p l => orAt t (rd start l + p) (rd bit l))
      (Array.replicate (g * f.nPoints) 0)

/-- The union of `x[p] &&& t[off + p]` for `p < n`. -/
def common (x t : Array Nat) (off : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | p + 1, acc => common x t off p (acc ||| (rd x p &&& rd t (off + p)))

/-- `(p, inv[lo + j])` for `p < n` and every bit `j` of `sc[p] &&& x[p] &&& t[off + p]`. -/
def pointsOf (inv sc x t : Array Nat) (off lo : Nat) : Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, out => out
  | p + 1, out => pointsOf inv sc x t off lo p (foldBits (fun out i => out.push (p, rd inv i)) lo
      (rd sc p &&& rd x p &&& rd t (off + p)) out)

/-- The loans of a group that are invalidated where they are in `live`. The group has the bits `bit`
and the table that starts at `t[off]`, if there are tables. -/
def suspects? (f : Facts) (bit live t : Array Nat) (off : Nat) : Option Nat :=
  if t.size = 0 then f.loan_invalidated_at.fold? f.nPoints f.nLoans
    (fun acc p l => acc ||| (rd live p &&& rd bit l)) 0
  else some (common live t off f.nPoints 0)

/-- The invalidations `(point, loan)` of a group, as in `suspects?`, that are in `sc` and `live`.
The group starts at `inv[lo]`. -/
def confirmed? (f : Facts) (bit sc live inv t : Array Nat) (off lo : Nat)
    (out : Array (Nat × Nat)) : Option (Array (Nat × Nat)) :=
  if t.size = 0 then f.loan_invalidated_at.fold? f.nPoints f.nLoans
    (fun out p l => if rd sc p &&& rd live p &&& rd bit l = 0 then out else out.push (p, l)) out
  else some (pointsOf inv sc live t off lo f.nPoints out)

/-- Invalidations `(point, loan)` of the loans `inv[lo ..< hi]` that may be errors. -/
def loanChunk? (f : Facts) (cfg st : Edges) (us inv t : Array Nat) (off lo hi : Nat)
    (out : Array (Nat × Nat)) : Option (Array (Nat × Nat)) := do
  let n := f.nPoints
  let bit := unitBits inv lo hi 0 (Array.replicate f.nLoans 0)
  let x ← f.loan_issued_at.fold? f.nOrigins f.nLoans n (fun a o l _ => orAt a o (rd bit l))
    (Array.replicate f.nOrigins 0)
  let x := st.spread (fun v _ _ => v) (by shrinks) x
  -- loans that may be held by something live, by point
  let live ← Live.image? f cfg us x
  let sus ← suspects? f bit live t off
  if sus = 0 then return out
  let sc ← f.loan_issued_at.fold? f.nOrigins f.nLoans n
    (fun a _ l p => orAt a p (rd bit l &&& sus)) (Array.replicate n 0)
  let kill ← f.loan_killed_at.scatter? f.nLoans n bit (Array.replicate n 0)
  let sc := cfg.flow (fun v p q => andNot (v &&& rd live q) (rd kill p)) (by shrinks) sc
  confirmed? f bit sc live inv t off lo out

/-- `loanChunk?` for `inv[lo], inv[lo + 1], ..`, up to 63 at a time. `t` holds the tables for the
`g` groups from `inv[base]` on. After those, the next `g` tables are made. -/
def loanChunks? (f : Facts) (cfg st : Edges) (us inv num : Array Nat) (g lo base : Nat)
    (t : Array Nat) (out : Array (Nat × Nat)) : Option (Array (Nat × Nat)) := do
  if lo < inv.size then
    if g * W ≤ lo - base then
      let t ← tables? f num lo g
      let out ← loanChunk? f cfg st us inv t 0 lo (min (lo + W) inv.size) out
      loanChunks? f cfg st us inv num g (lo + W) lo t out
    else
      let off := (lo - base) / W * f.nPoints
      let out ← loanChunk? f cfg st us inv t off lo (min (lo + W) inv.size) out
      loanChunks? f cfg st us inv num g (lo + W) base t out
  else return out
termination_by inv.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- Invalidations `(point, loan)` that may be errors: the loan can get to the point without being
killed, and something live there may hold it. -/
def loans? (f : Facts) (cfg st : Edges) (us : Array Nat) : Option (Array (Nat × Nat)) := do
  if f.loan_invalidated_at.isEmpty || f.loan_issued_at.isEmpty then return #[]
  let mark ← f.loan_invalidated_at.fold? f.nPoints f.nLoans (fun a _ l => wr a l 1)
    (Array.replicate f.nLoans 0)
  let inv := support mark 0 #[]
  -- a table for every group, but no more than twice the memory of the rows
  let g := min ((inv.size + W - 1) / W) (2 * f.loan_invalidated_at.rows / f.nPoints)
  let num := if g ≤ 1 then #[] else number inv 0 (Array.replicate f.nLoans 0)
  let t ← tables? f num 0 g
  loanChunks? f cfg st us inv num g 0 0 t #[]

/-! ## Contracts -/

variable {f : Facts} {cfg st : Edges} {us : Array Nat} {out : Array (Nat × Nat)}

/-- The static graph: `subset_base` without its points and without self-loops. -/
abbrev StaticIs (f : Facts) (st : Edges) : Prop :=
  st.Is f.nOrigins f.nOrigins (fun a b => a ≠ b ∧ ∃ p, Spec.SubsetBase f a b p)

/-! ### Loops over items

Both stages take their items in order, up to 63 at a time. -/

/-- `o` is one of `items[i], items[i + 1], ..`: still to come for a loop that has reached `i`. -/
def From (items : Array Nat) (i o : Nat) : Prop := ∃ k, i ≤ k ∧ k < items.size ∧ rd items k = o

theorem from_zero {items : Array Nat} {o : Nat} : From items 0 o ↔ o ∈ items := by
  simp [From, mem_iff_rd]

theorem not_from {items : Array Nat} {i o : Nat} (h : ¬ i < items.size) : ¬ From items i o := by
  rintro ⟨k, hk, hs, -⟩
  omega

theorem from_next {items : Array Nat} {i o : Nat} (h : i < items.size) :
    From items i o ↔ o = items[i] ∨ From items (i + 1) o := by
  rw [← rd_eq_getElem h]
  unfold From
  grind

theorem from_chunk {items : Array Nat} {lo o : Nat} : From items lo o ↔
    (∃ j, Paths.Member items lo (min (lo + W) items.size) j o) ∨ From items (lo + W) o := by
  simp only [From, Paths.Member]
  constructor
  · rintro ⟨k, hk, hs, rfl⟩
    by_cases hlt : k < lo + W
    · exact .inl ⟨k - lo, by omega, by omega, by rw [Nat.add_sub_cancel' hk]⟩
    · exact .inr ⟨k, by omega, hs, rfl⟩
  · rintro (⟨j, hj, hs, rfl⟩ | ⟨k, hk, hs, rfl⟩)
    · exact ⟨lo + j, by omega, by omega, rfl⟩
    · exact ⟨k, by omega, hs, rfl⟩

/-- `loop lo` runs `chunk lo`, `chunk (lo + W)`, .. as long as there are items. -/
def Chunked {α : Type} (items : Array Nat) (chunk loop : Nat → Array α → Option (Array α)) : Prop :=
  ∀ lo out, loop lo out = if lo < items.size then (chunk lo out).bind (loop (lo + W)) else some out

/-- If a chunk adds `x` exactly when `o` is one of its items and `P` holds, then the loop adds `x`
exactly when `o` is one of the items still to come and `P` holds. -/
theorem mem_chunks {α : Type} {items : Array Nat} {chunk loop : Nat → Array α → Option (Array α)}
    (hl : Chunked items chunk loop) {x : α} {o : Nat} {P : Prop}
    (hc : ∀ {lo out out'}, chunk lo out = some out' → (x ∈ out' ↔
      x ∈ out ∨ (∃ j, Paths.Member items lo (min (lo + W) items.size) j o) ∧ P))
    {lo : Nat} {out out' : Array α} (h : loop lo out = some out') :
    x ∈ out' ↔ x ∈ out ∨ From items lo o ∧ P := by
  rw [hl] at h
  split at h
  · obtain ⟨mid, hm, h⟩ := Option.bind_eq_some_iff.1 h
    rw [mem_chunks hl hc h, hc hm, from_chunk (lo := lo), or_and_right, or_assoc]
  · next hlo =>
    cases h
    simp only [not_from hlo, false_and, or_false]
termination_by items.size - lo
decreasing_by simp only [W]; omega

/-- The loop gives up only if a chunk does. -/
theorem chunks_none {α : Type} {items : Array Nat} {chunk loop : Nat → Array α → Option (Array α)}
    (hl : Chunked items chunk loop) {lo : Nat} {out : Array α} (h : loop lo out = none) :
    ∃ lo out, chunk lo out = none := by
  rw [hl] at h
  split at h
  · obtain h | ⟨mid, h⟩ := bind_none h
    · exact ⟨lo, out, h⟩
    · exact chunks_none hl h
  · cases h
termination_by items.size - lo
decreasing_by simp only [W]; omega

/-! ### Tables used by both stages -/

/-- In the table that numbers the items `items[lo ..< hi]`, bit `j` marks item `j`. -/
theorem testBit_unit {items : Array Nat} {lo hi n o j : Nat} :
    (rd (unitBits items lo hi 0 (Array.replicate n 0)) o).testBit j = true ↔
      Paths.Member items lo hi j o ∧ o < n := by
  simp [testBit_unitBits, rd_replicate, Paths.Member, and_assoc]

/-- Spreading along the static graph gives an origin the bits of all origins with a path to it. -/
theorem testBit_flow_static (hst : StaticIs f st) {x : Array Nat} (hx : x.size = f.nOrigins)
    {htr : Shrinks fun v _ _ => v} {o j : Nat} :
    (rd (st.spread (fun v _ _ => v) htr x) o).testBit j = true ↔
      ∃ a, (rd x a).testBit j = true ∧ Theory.StaticReach f a o := by
  rw [Edges.spread_spec (ok := fun _ _ _ => True) hst hx (by simp)]
  constructor
  · intro h
    induction h with
    | seed h => exact ⟨_, h, .refl⟩
    | step _ _ he _ ih => obtain ⟨a, h, hr⟩ := ih; exact ⟨a, h, .step hr he.1.2⟩
  · rintro ⟨a, h, hr⟩
    induction hr with
    | refl => exact .seed h
    | @step b c _ he ih =>
      -- `st` has no self-loops, but they lead nowhere new
      by_cases hbc : b = c
      · exact hbc ▸ ih
      · exact .step ih trivial ⟨⟨hbc, he⟩, trivial⟩ trivial

/-! ### Stage S -/

/-- Spreading along the declared relations gives an origin its own bits and those of all origins
declared to be subsets of it, directly or not. -/
theorem testBit_flow_known {g : Edges}
    (hg : g.Is f.nOrigins f.nOrigins f.known_placeholder_subset.Has) {x : Array Nat}
    (hx : x.size = f.nOrigins) {htr : Shrinks fun v _ _ => v} {o j : Nat} :
    (rd (g.spread (fun v _ _ => v) htr x) o).testBit j = true ↔
      ∃ a, (rd x a).testBit j = true ∧ (a = o ∨ Spec.KnownPlaceholderSubset f a o) := by
  rw [Edges.spread_spec (ok := fun _ _ _ => True) hg hx (by simp)]
  constructor
  · intro h
    induction h with
    | seed h => exact ⟨_, h, .inl rfl⟩
    | step _ _ he _ ih =>
      obtain ⟨a, h, rfl | hk⟩ := ih
      · exact ⟨a, h, .inr (.base he.1)⟩
      · exact ⟨a, h, .inr (.step hk he.1)⟩
  · rintro ⟨a, h, rfl | hk⟩
    · exact .seed h
    · induction hk with
      | base he => exact .step (.seed h) trivial ⟨he, trivial⟩ trivial
      | step _ he ih => exact .step ih trivial ⟨he, trivial⟩ trivial

/-- Pushing `g (i + j)` for every bit `j` of `w`. -/
theorem mem_foldBits_push {α : Type} {g : Nat → α} {i w : Nat} {out : Array α} {x : α} :
    x ∈ foldBits (fun out k => out.push (g k)) i w out ↔
      x ∈ out ∨ ∃ j, w.testBit j = true ∧ g (i + j) = x := by
  have h := mem_foldl_push (bitsFrom i w) (fun _ => False) g out x
  simp only [if_false, not_false_eq_true, true_and] at h
  rw [foldBits_eq, h]
  simp only [mem_bitsFrom]
  grind

/-- What `pairsOf` adds: `(us[lo + j], b)` for every bit `j` of `x[b]` that `no[b]` lacks. -/
theorem mem_pairsOf {us x no : Array Nat} {lo i a b : Nat} {out : Array (Nat × Nat)} :
    (a, b) ∈ pairsOf us lo x no i out ↔ (a, b) ∈ out ∨ From us i b ∧
      ∃ j, rd us (lo + j) = a ∧ (rd x b).testBit j = true ∧ ¬ (rd no b).testBit j = true := by
  fun_induction pairsOf us lo x no i out with
  | case1 i out h ih =>
    rw [ih, mem_foldBits_push, from_next h]
    simp only [testBit_andNot]
    grind
  | case2 i out h => simp only [not_from h, false_and, or_false]

/-- If there is no such pair, `x[u]` has only bits of `no[u]`. -/
theorem anyPair_false {us x no : Array Nat} {i u j : Nat} (h : anyPair us x no i = false)
    (hu : From us i u) (hj : (rd x u).testBit j = true) : (rd no u).testBit j = true := by
  fun_induction anyPair us x no i with
  | case1 i hi h0 ih =>
    obtain rfl | hu := (from_next hi).1 hu
    · have := eq_zero_iff_bits.1 h0 j
      simpa [testBit_andNot, hj] using this
    · exact ih h hu
  | case2 => cases h
  | case3 i hi => exact absurd hu (not_from hi)

/-- A chunk adds the undeclared pairs with a static path that start at one of its origins. -/
theorem mem_subsetChunk? (hst : StaticIs f st) (hub : ∀ u, u ∈ us → u < f.nOrigins) {lo hi : Nat}
    (hhi : hi ≤ us.size) {out out' : Array (Nat × Nat)}
    (h : subsetChunk? f st us lo hi out = some out') {a b : Nat} :
    (a, b) ∈ out' ↔ (a, b) ∈ out ∨ (∃ j, Paths.Member us lo hi j a) ∧
      b ∈ us ∧ a ≠ b ∧ ¬ Spec.KnownPlaceholderSubset f a b ∧ Theory.StaticReach f a b := by
  have hunit : ∀ o j, (rd (unitBits us lo hi 0 (Array.replicate f.nOrigins 0)) o).testBit j = true ↔
      Paths.Member us lo hi j o := by
    intro o j
    refine testBit_unit.trans (and_iff_left_of_imp ?_)
    rintro ⟨-, hj, rfl⟩
    exact hub _ (from_zero.1 ⟨lo + j, Nat.zero_le _, Nat.lt_of_lt_of_le hj hhi, rfl⟩)
  have hsize : (unitBits us lo hi 0 (Array.replicate f.nOrigins 0)).size = f.nOrigins := by
    rw [size_unitBits, Array.size_replicate]
  simp only [subsetChunk?, Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨known, hk, rfl⟩ := h
    simp only [mem_pairsOf, from_zero, testBit_flow_static hst hsize,
      testBit_flow_known (Rel2.edges?_some hk) hsize, hunit, Paths.Member]
    grind
  · next hany =>
    cases h
    refine (or_iff_left ?_).symm
    rintro ⟨⟨j, hj⟩, hb, hne, -, hr⟩
    -- `x[b]` has bit `j`; as `anyPair` found nothing, `b` itself is item `j`, and so is `a`
    have hbj := anyPair_false (Bool.eq_false_iff.2 hany) (from_zero.2 hb)
      ((testBit_flow_static hst hsize).2 ⟨a, (hunit a j).2 hj, hr⟩)
    exact hne (hj.2.2.symm.trans ((hunit b j).1 hbj).2.2)

theorem subsetChunks?_chunked : Chunked us
    (fun lo => subsetChunk? f st us lo (min (lo + W) us.size)) (subsetChunks? f st us) :=
  fun lo out => by rw [subsetChunks?]; rfl

/-- Listed are exactly the undeclared pairs of different universal origins with a static path. -/
theorem subsets?_some (hst : StaticIs f st) (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u)
    (hub : ∀ u, f.universal_region.Has u → u < f.nOrigins)
    (h : subsets? f st us = some out) (a b : Nat) : (a, b) ∈ out ↔
      f.universal_region.Has a ∧ f.universal_region.Has b ∧ a ≠ b ∧
        ¬ Spec.KnownPlaceholderSubset f a b ∧ Theory.StaticReach f a b := by
  simp only [← hus] at hub ⊢
  unfold subsets? at h
  split at h
  · -- at most one origin: there is no pair
    cases h
    simp only [Array.not_mem_empty, false_iff]
    rintro ⟨ha, hb, hne, -⟩
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hb
    obtain rfl : i = j := by omega
    exact hne rfl
  · rw [mem_chunks subsetChunks?_chunked
      (fun h => mem_subsetChunk? hst hub (Nat.min_le_right _ _) h) h, from_zero]
    simp only [Array.not_mem_empty, false_or]

/-- Stage S gives up only on input with an id out of range. -/
theorem subsets?_none (h : subsets? f st us = none) : ¬ f.WF := by
  unfold subsets? at h
  split at h
  · cases h
  obtain ⟨lo, out, h⟩ := chunks_none subsetChunks?_chunked h
  simp only [subsetChunk?, Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · obtain h | ⟨_, h⟩ := bind_none h
    · obtain ⟨a, b, hr, hn⟩ := Rel2.edges?_none h
      exact fun wf => hn (wf.known_placeholder_subset a b hr)
    · cases h
  · cases h

/-! ### Stage L -/

/-- Or-ing `val x y z` into entry `ix x y z` for every row of a ternary relation. -/
theorem fold?_orAt_some {r : Rel3} {n m k s : Nat} {ix val : Nat → Nat → Nat → Nat}
    {a : Array Nat} (h : r.fold? n m k (fun a x y z => orAt a (ix x y z) (val x y z))
      (Array.replicate s 0) = some a) :
    a.size = s ∧ (∀ x y z, r.Has x y z → x < n ∧ y < m ∧ z < k) ∧
      ∀ i b, (rd a i).testBit b = true ↔
        i < s ∧ ∃ x y z, r.Has x y z ∧ ix x y z = i ∧ (val x y z).testBit b = true := by
  obtain ⟨rfl, hr⟩ := Rel3.fold?_some h
  refine ⟨?_, hr, fun i b => ?_⟩
  · rw [size_foldl_orAt r.toList (fun c => ix c.1 c.2.1 c.2.2) fun c => val c.1 c.2.1 c.2.2,
      Array.size_replicate]
  · rw [testBit_foldl_orAt r.toList (fun c => ix c.1 c.2.1 c.2.2) fun c => val c.1 c.2.1 c.2.2]
    simp only [rd_replicate, ite_self, Nat.zero_testBit, Bool.false_eq_true, false_or,
      Array.size_replicate, Prod.exists, Rel3.mem_toList]

/-- The table `live`: if bit `j` of `bit` marks loan `l`, bit `j` at `p` says that `l` may be live
at `p`. -/
theorem testBit_live (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (hst : StaticIs f st)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) {bit x live : Array Nat} {j l : Nat}
    (hbit : ∀ l', (rd bit l').testBit j = true ↔ l' = l ∧ l' < f.nLoans)
    (hx : f.loan_issued_at.fold? f.nOrigins f.nLoans f.nPoints (fun a o l _ => orAt a o (rd bit l))
      (Array.replicate f.nOrigins 0) = some x) {htr : Shrinks fun v _ _ => v}
    (hlive : Live.image? f cfg us (st.spread (fun v _ _ => v) htr x) = some live) (p : Nat) :
    (rd live p).testBit j = true ↔ Theory.LoanMaybeLive f l p := by
  obtain ⟨hsize, hr, hx⟩ := fold?_orAt_some hx
  simp only [(Live.image?_some hcfg hus hlive).2, testBit_flow_static hst hsize, hx, hbit]
  constructor
  · rintro ⟨o, ho, a, ⟨-, a, l, p₀, hi, rfl, rfl, -⟩, hao⟩
    exact ⟨o, ⟨a, p₀, hi, hao⟩, ho⟩
  · rintro ⟨o, ⟨a, p₀, hi, hao⟩, ho⟩
    have := hr a l p₀ hi
    exact ⟨o, ho, a, ⟨this.1, a, l, p₀, hi, rfl, rfl, this.2.1⟩, hao⟩

/-- The table `sc` after the flow: if bit `j` of `bit` marks loan `l` and `l` is in `sus`, bit `j`
at `p` says that `p` is in the scope of `l`. -/
theorem testBit_scope (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    {bit live sc kill : Array Nat} {sus j l : Nat} (hsus : sus.testBit j = true)
    (hbit : ∀ l', (rd bit l').testBit j = true ↔ l' = l ∧ l' < f.nLoans)
    (hlive : ∀ p, (rd live p).testBit j = true ↔ Theory.LoanMaybeLive f l p)
    (hsc : f.loan_issued_at.fold? f.nOrigins f.nLoans f.nPoints
      (fun a _ l p => orAt a p (rd bit l &&& sus)) (Array.replicate f.nPoints 0) = some sc)
    (hkill : f.loan_killed_at.scatter? f.nLoans f.nPoints bit (Array.replicate f.nPoints 0) =
      some kill) {htr : Shrinks fun v p q => andNot (v &&& rd live q) (rd kill p)} {p : Nat} :
    (rd (cfg.flow (fun v p q => andNot (v &&& rd live q) (rd kill p)) htr sc) p).testBit j = true ↔
      Theory.Scope f l p := by
  obtain ⟨hsize, hr, hsc⟩ := fold?_orAt_some hsc
  obtain ⟨-, hkr, hkill⟩ := Rel2.scatter?_some hkill
  rw [Edges.flow_spec hcfg hsize
      (ok := fun p q b => ¬ (rd kill p).testBit b = true ∧ (rd live q).testBit b = true)
      (fun v p q b => by simp [testBit_andNot, and_assoc, and_comm]),
    reach_and (ex := fun p => ¬ (rd kill p).testBit j = true)
      (en := fun q => (rd live q).testBit j = true), Theory.scope_iff_reach]
  refine Theory.reach_congr (fun p => ?_) (fun _ _ => .rfl) (fun p q _ => ?_) fun _ q _ => hlive q
  · simp only [hsc, Nat.testBit_and, hbit, hsus, Bool.and_eq_true]
    grind
  · simp only [hkill, rd_replicate, ite_self, Nat.zero_testBit, Array.size_replicate, hbit]
    grind

/-- If there are tables, `t[off]` starts the one that says where the loans `inv[lo ..< hi]` are
invalidated. -/
def TableFor (f : Facts) (inv t : Array Nat) (off lo hi : Nat) : Prop :=
  t.size = 0 ∨ ∀ p j, p < f.nPoints → ((rd t (off + p)).testBit j = true ↔
    ∃ l, Paths.Member inv lo hi j l ∧ f.loan_invalidated_at.Has p l)

/-- `t` holds the tables for the `g` groups (at least one) from `inv[base]` on. -/
def TablesFor (f : Facts) (inv t : Array Nat) (g base : Nat) : Prop :=
  ∀ k, k ≤ g - 1 → TableFor f inv t (k * f.nPoints) (base + k * W) (min (base + k * W + W) inv.size)

/-- One scan makes the tables for `g` groups. -/
theorem tables?_some {inv num t : Array Nat} {g base : Nat}
    (hnum : 1 < g → ∀ l i, rd num l = i + 1 ↔ i < inv.size ∧ rd inv i = l)
    (hinv : ∀ p l, f.loan_invalidated_at.Has p l → l ∈ inv)
    (h : tables? f num base g = some t) : TablesFor f inv t g base := by
  intro k hk
  unfold tables? at h
  split at h
  · cases h; exact .inl rfl
  · next hg =>
    replace hnum := hnum (by omega)
    obtain ⟨rfl, hr⟩ := Rel2.fold?_some h
    refine .inr fun p j hp => ?_
    have hlt : k * f.nPoints + p < g * f.nPoints := row_lt (by omega) hp
    -- the entries for item `i`
    have hget : ∀ {i}, i < inv.size → rd inv i < num.size ∧ rd num (rd inv i) = i + 1 := by
      intro i hi
      have := (hnum (rd inv i) i).2 ⟨hi, rfl⟩
      exact ⟨Nat.lt_of_not_le fun hle => by simp [rd_of_ge hle] at this, this⟩
    rw [testBit_foldl_orAt f.loan_invalidated_at.toList (fun c => rd _ c.2 + c.1) fun c => rd _ c.2]
    simp only [rd_replicate, ite_self, Nat.zero_testBit, Bool.false_eq_true, false_or,
      Array.size_replicate, hlt, true_and, Prod.exists, Rel2.mem_toList]
    constructor
    · rintro ⟨q, l, hi, he, hb⟩
      obtain ⟨i, hs, rfl⟩ := mem_iff_rd.1 (hinv q l hi)
      obtain ⟨hn, hi'⟩ := hget hs
      rw [rd_map hn, hi'] at he hb
      split at hb
      · obtain ⟨hj, rfl⟩ := testBit_pow2 .. |>.1 hb
        obtain ⟨hk', rfl⟩ := (row_inj (hr _ _ hi).1 hp).1 he
        have hi' : base + k * W + (i + 1 - 1 - base) % W = i := by
          rw [← hk']; simp only [W] at *; omega
        exact ⟨_, ⟨hj, by simp only [W] at *; omega, by rw [hi']⟩, hi⟩
      · simp at hb
    · rintro ⟨l, ⟨hj, hs, rfl⟩, hi⟩
      obtain ⟨hn, hi'⟩ := hget (i := base + k * W + j) (by omega)
      have e : base + k * W + j + 1 - 1 - base = W * k + j := by rw [Nat.mul_comm]; omega
      refine ⟨p, _, hi, ?_, ?_⟩
      · rw [rd_map hn, hi', e, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hj, Nat.add_zero]
      · rw [rd_map hn, hi', e, if_pos (by omega), testBit_pow2, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hj]
        exact ⟨hj, rfl⟩

theorem testBit_common {x t : Array Nat} {off n acc b : Nat} :
    (common x t off n acc).testBit b = true ↔ acc.testBit b = true ∨
      ∃ p, p < n ∧ (rd x p).testBit b = true ∧ (rd t (off + p)).testBit b = true := by
  induction n generalizing acc with
  | zero => simp [common]
  | succ n ih =>
    rw [common, ih]
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    grind

theorem mem_pointsOf {inv sc x t : Array Nat} {off lo n p l : Nat} {out : Array (Nat × Nat)} :
    (p, l) ∈ pointsOf inv sc x t off lo n out ↔ (p, l) ∈ out ∨ p < n ∧ ∃ j, rd inv (lo + j) = l ∧
      (rd sc p).testBit j = true ∧ (rd x p).testBit j = true ∧
        (rd t (off + p)).testBit j = true := by
  induction n generalizing out with
  | zero => simp [pointsOf]
  | succ n ih =>
    rw [pointsOf, ih, mem_foldBits_push]
    simp only [Nat.testBit_and, Bool.and_eq_true, Prod.mk.injEq]
    grind

/-- No loan is missed that is invalidated where it is in `live`. -/
theorem suspects?_some {inv bit live t : Array Nat} {off lo hi sus : Nat}
    (ht : TableFor f inv t off lo hi)
    (hr : ∀ p l, f.loan_invalidated_at.Has p l → p < f.nPoints ∧ l < f.nLoans)
    (hbit : ∀ l j, (rd bit l).testBit j = true ↔ Paths.Member inv lo hi j l ∧ l < f.nLoans)
    (h : suspects? f bit live t off = some sus) {j l p : Nat} (hj : Paths.Member inv lo hi j l)
    (hi : f.loan_invalidated_at.Has p l) (hl : (rd live p).testBit j = true) :
    sus.testBit j = true := by
  unfold suspects? at h
  split at h
  · rw [(Rel2.fold?_some h).1,
      testBit_foldl_or f.loan_invalidated_at.toList fun c => rd live c.1 &&& rd bit c.2]
    exact .inr ⟨(p, l), Rel2.mem_toList.2 hi, by simp [hl, (hbit l j).2 ⟨hj, (hr p l hi).2⟩]⟩
  · next h0 =>
    cases h
    have hp := (hr p l hi).1
    exact testBit_common.2 (.inr ⟨p, hp, hl, ((ht.resolve_left h0) p j hp).2 ⟨l, hj, hi⟩⟩)

/-- Exactly the invalidations are added that are in `sc` and `live`. -/
theorem mem_confirmed? {inv bit sc live t : Array Nat} {off lo hi : Nat}
    {out out' : Array (Nat × Nat)} (ht : TableFor f inv t off lo hi)
    (hr : ∀ p l, f.loan_invalidated_at.Has p l → p < f.nPoints ∧ l < f.nLoans)
    (hbit : ∀ l j, (rd bit l).testBit j = true ↔ Paths.Member inv lo hi j l ∧ l < f.nLoans)
    (h : confirmed? f bit sc live inv t off lo out = some out') {p l : Nat} :
    (p, l) ∈ out' ↔ (p, l) ∈ out ∨ f.loan_invalidated_at.Has p l ∧ ∃ j, Paths.Member inv lo hi j l ∧
      (rd sc p).testBit j = true ∧ (rd live p).testBit j = true := by
  unfold confirmed? at h
  split at h
  · rw [(Rel2.fold?_some h).1, mem_foldl_push f.loan_invalidated_at.toList
      (fun c => rd sc c.1 &&& rd live c.1 &&& rd bit c.2 = 0) fun c => (c.1, c.2)]
    simp only [Prod.exists, Prod.mk.injEq, Rel2.mem_toList, ← ne_eq, ne_zero_iff_bit,
      Nat.testBit_and, Bool.and_eq_true, hbit]
    grind
  · next h0 =>
    cases h
    rw [mem_pointsOf]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨hp, j, rfl, hs, hl, hj⟩
      obtain ⟨l, hj, hi⟩ := ((ht.resolve_left h0) p j hp).1 hj
      exact hj.2.2 ▸ ⟨hi, j, hj, hs, hl⟩
    · rintro ⟨hi, j, hj, hs, hl⟩
      have hp := (hr p l hi).1
      exact ⟨hp, j, hj.2.2, hs, hl, ((ht.resolve_left h0) p j hp).2 ⟨l, hj, hi⟩⟩

/-- A chunk adds the invalidations of its loans at points where the loan may be live and that are
in its scope. -/
theorem mem_loanChunk? (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (hst : StaticIs f st)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) {inv t : Array Nat} {off lo hi : Nat}
    (ht : TableFor f inv t off lo hi)
    (hr : ∀ p l, f.loan_invalidated_at.Has p l → p < f.nPoints ∧ l < f.nLoans)
    {out out' : Array (Nat × Nat)} (h : loanChunk? f cfg st us inv t off lo hi out = some out')
    {p l : Nat} : (p, l) ∈ out' ↔ (p, l) ∈ out ∨ (∃ j, Paths.Member inv lo hi j l) ∧
      f.loan_invalidated_at.Has p l ∧ Theory.LoanMaybeLive f l p ∧ Theory.Scope f l p := by
  have hunit : ∀ l j, (rd (unitBits inv lo hi 0 (Array.replicate f.nLoans 0)) l).testBit j = true ↔
      Paths.Member inv lo hi j l ∧ l < f.nLoans := fun _ _ => testBit_unit
  simp only [loanChunk?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  generalize unitBits inv lo hi 0 (Array.replicate f.nLoans 0) = bit at h hunit
  obtain ⟨x, hx, live, hlive, sus, hsus, h⟩ := h
  -- what bit `j` says when loan `l` has number `j`
  have hbit : ∀ {j l}, Paths.Member inv lo hi j l →
      ∀ l', (rd bit l').testBit j = true ↔ l' = l ∧ l' < f.nLoans := by
    rintro j l ⟨hj, hs, rfl⟩ l'
    simp only [hunit, Paths.Member, hj, hs, true_and, eq_comm]
  replace hlive := fun {j l} (hj : Paths.Member inv lo hi j l) =>
    testBit_live hcfg hst hus (hbit hj) hx hlive
  replace hsus := fun {j l p} (hj : Paths.Member inv lo hi j l) hi hl =>
    suspects?_some ht hr hunit hsus hj hi ((hlive hj p).2 hl)
  split at h
  · next h0 =>
    cases h
    refine (or_iff_left ?_).symm
    rintro ⟨⟨j, hj⟩, hi, hl, -⟩
    simpa [h0] using hsus hj hi hl
  · simp only [Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨sc, hsc, kill, hkill, h⟩ := h
    rw [mem_confirmed? ht hr hunit h]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨hi, j, hj, hs, hl⟩
      have hl := (hlive hj p).1 hl
      exact ⟨⟨j, hj⟩, hi, hl,
        (testBit_scope hcfg (hsus hj hi hl) (hbit hj) (hlive hj) hsc hkill).1 hs⟩
    · rintro ⟨⟨j, hj⟩, hi, hl, hs⟩
      exact ⟨hi, j, hj, (testBit_scope hcfg (hsus hj hi hl) (hbit hj) (hlive hj) hsc hkill).2 hs,
        (hlive hj p).2 hl⟩

/-- The loop adds the same for all loans still to come. -/
theorem mem_loanChunks? (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (hst : StaticIs f st)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) {inv num t : Array Nat} {g lo base m : Nat}
    (hnum : 1 < g → ∀ l i, rd num l = i + 1 ↔ i < inv.size ∧ rd inv i = l)
    (hinv : ∀ p l, f.loan_invalidated_at.Has p l → l ∈ inv)
    (hr : ∀ p l, f.loan_invalidated_at.Has p l → p < f.nPoints ∧ l < f.nLoans)
    (hlo : lo = base + m * W) (ht : TablesFor f inv t g base) {out out' : Array (Nat × Nat)}
    (h : loanChunks? f cfg st us inv num g lo base t out = some out') {p l : Nat} :
    (p, l) ∈ out' ↔ (p, l) ∈ out ∨ From inv lo l ∧
      f.loan_invalidated_at.Has p l ∧ Theory.LoanMaybeLive f l p ∧ Theory.Scope f l p := by
  rw [loanChunks?] at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · split at h
    · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨mid, hm, h⟩ := Option.bind_eq_some_iff.1 h
      replace ht := tables?_some hnum hinv ht
      rw [mem_loanChunks? hcfg hst hus hnum hinv hr (m := 1) (by simp) ht h,
        mem_loanChunk? hcfg hst hus (by simpa using ht 0 (Nat.zero_le _)) hr hm,
        from_chunk (lo := lo), or_and_right, or_assoc]
    · next hg =>
      obtain ⟨mid, hm, h⟩ := Option.bind_eq_some_iff.1 h
      have hk : (lo - base) / W = m := by simp only [W] at *; omega
      rw [mem_loanChunks? hcfg hst hus hnum hinv hr (m := m + 1) (by simp only [W] at *; omega) ht
          h, mem_loanChunk? hcfg hst hus (hk ▸ hlo ▸ ht m (by simp only [W] at *; omega)) hr hm,
        from_chunk (lo := lo), or_and_right, or_assoc]
  · next hlo =>
    cases h
    simp only [not_from hlo, false_and, or_false]
termination_by inv.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- No loan error is missed, and everything listed is an invalidation with ids in range. -/
theorem loans?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (hst : StaticIs f st)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) (h : loans? f cfg st us = some out) :
    (∀ l p, Spec.LoanError f l p → (p, l) ∈ out) ∧
      ∀ p l, (p, l) ∈ out → f.loan_invalidated_at.Has p l ∧ p < f.nPoints ∧ l < f.nLoans := by
  simp only [loans?, Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · next hempty =>
    -- no loan is invalidated, or there is no loan
    cases h
    refine ⟨fun l p he => ?_, fun p l h => absurd h (Array.not_mem_empty _)⟩
    obtain ⟨hi, ⟨_, ⟨o, p₀, ho, -⟩, -⟩, -⟩ := Theory.loanError_filter f he
    simp only [Bool.or_eq_true, Rel2.isEmpty_iff, Rel3.isEmpty_iff] at hempty
    exact (hempty.elim (fun h => h p l hi) fun h => h o l p₀ ho).elim
  · simp only [Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨mark, hmark, h⟩ := h
    obtain ⟨hmark, hr⟩ := Rel2.fold?_some hmark
    obtain ⟨t, ht, h⟩ := h
    have hinv : ∀ l, l ∈ support mark 0 #[] ↔ ∃ p, f.loan_invalidated_at.Has p l := by
      intro l
      have := rd_foldl_mark f.loan_invalidated_at.toList (fun _ => False) (fun c => c.2)
        (Array.replicate f.nLoans 0) l
      simp only [if_false, ← hmark, rd_replicate, ite_self, Array.size_replicate, Prod.exists,
        Rel2.mem_toList] at this
      rw [mem_support, this]
      grind
    generalize (min _ _ : Nat) = g at ht h
    -- what `num` says if it is used
    have hnum : 1 < g → ∀ l i, rd (if g ≤ 1 then #[] else number (support mark 0 #[]) 0
        (Array.replicate f.nLoans 0)) l = i + 1 ↔
          i < (support mark 0 #[]).size ∧ rd (support mark 0 #[]) i = l := by
      intro hg
      rw [if_neg (Nat.not_le.2 hg)]
      exact rd_number (nodup_support _) fun l hl => by
        obtain ⟨p, hp⟩ := (hinv l).1 hl
        exact (hr p l hp).2
    have hall : ∀ p l, f.loan_invalidated_at.Has p l → l ∈ support mark 0 #[] :=
      fun p l h => (hinv l).2 ⟨p, h⟩
    have hmem : ∀ p l, (p, l) ∈ out ↔ f.loan_invalidated_at.Has p l ∧
        Theory.LoanMaybeLive f l p ∧ Theory.Scope f l p := by
      intro p l
      rw [mem_loanChunks? hcfg hst hus hnum hall hr (m := 0) (by simp) (tables?_some hnum hall ht)
        h, from_zero, hinv]
      simp only [Array.not_mem_empty, false_or, and_iff_right_iff_imp]
      exact fun h => ⟨p, h.1⟩
    refine ⟨fun l p he => (hmem p l).2 (Theory.loanError_filter f he), fun p l h => ?_⟩
    have hi := ((hmem p l).1 h).1
    exact ⟨hi, hr p l hi⟩

/-- Reading `loan_issued_at` fails only on an id out of range. -/
theorem loan_issued_at_none {σ : Type} {step : σ → Nat → Nat → Nat → σ} {s : σ}
    (h : f.loan_issued_at.fold? f.nOrigins f.nLoans f.nPoints step s = none) : ¬ f.WF := by
  obtain ⟨o, l, p, hr, hn⟩ := Rel3.fold?_none h
  exact fun wf => hn (wf.loan_issued_at o l p hr)

/-- Reading `loan_invalidated_at` fails only on an id out of range. -/
theorem loan_invalidated_at_none {σ : Type} {step : σ → Nat → Nat → σ} {s : σ}
    (h : f.loan_invalidated_at.fold? f.nPoints f.nLoans step s = none) : ¬ f.WF := by
  obtain ⟨p, l, hr, hn⟩ := Rel2.fold?_none h
  exact fun wf => hn (wf.loan_invalidated_at p l hr)

theorem tables?_none {num : Array Nat} {base g : Nat} (h : tables? f num base g = none) :
    ¬ f.WF := by
  unfold tables? at h
  split at h
  · cases h
  · exact loan_invalidated_at_none h

theorem loanChunk?_none {inv t : Array Nat} {off lo hi : Nat}
    (h : loanChunk? f cfg st us inv t off lo hi out = none) : ¬ f.WF := by
  simp only [loanChunk?, Option.bind_eq_bind, Option.pure_def] at h
  obtain h | ⟨x, h⟩ := bind_none h
  · exact loan_issued_at_none h
  obtain h | ⟨live, h⟩ := bind_none h
  · exact Live.image?_none h
  obtain h | ⟨sus, h⟩ := bind_none h
  · unfold suspects? at h
    split at h
    · exact loan_invalidated_at_none h
    · cases h
  split at h
  · cases h
  rw [Option.bind_some] at h
  obtain h | ⟨sc, h⟩ := bind_none h
  · exact loan_issued_at_none h
  obtain h | ⟨kill, h⟩ := bind_none h
  · obtain ⟨l, p, hr, hn⟩ := Rel2.scatter?_none h
    exact fun wf => hn (wf.loan_killed_at l p hr)
  unfold confirmed? at h
  split at h
  · exact loan_invalidated_at_none h
  · cases h

theorem loanChunks?_none {inv num t : Array Nat} {g lo base : Nat} {out : Array (Nat × Nat)}
    (h : loanChunks? f cfg st us inv num g lo base t out = none) : ¬ f.WF := by
  rw [loanChunks?] at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · split at h
    · obtain h | ⟨t, h⟩ := bind_none h
      · exact tables?_none h
      obtain h | ⟨out, h⟩ := bind_none h
      · exact loanChunk?_none h
      · exact loanChunks?_none h
    · obtain h | ⟨out, h⟩ := bind_none h
      · exact loanChunk?_none h
      · exact loanChunks?_none h
  · cases h
termination_by inv.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- Stage L gives up only on input with an id out of range. -/
theorem loans?_none (h : loans? f cfg st us = none) : ¬ f.WF := by
  simp only [loans?, Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · cases h
  rw [Option.bind_some] at h
  obtain h | ⟨mark, h⟩ := bind_none h
  · exact loan_invalidated_at_none h
  · obtain h | ⟨t, h⟩ := bind_none h
    · exact tables?_none h
    · exact loanChunks?_none h

end VP.Filter
