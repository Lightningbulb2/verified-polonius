/-
# Where origins are live

Liveness is only ever asked for in the form "which of these up to 63 things belong to an origin
that is live here?": `image?` pushes a table of bit sets, one per origin, through liveness. The
things are loans in stage L and slots or origins in the exact stage.
-/
import VP.Paths

namespace VP.Live

/-- `a[p] |= t[v]` for every variable `v` of `items[lo ..< hi]` that is use-live at `p`. -/
def useChunk? (f : Facts) (cfg : Edges) (t items : Array Nat) (lo hi : Nat) (a : Array Nat) :
    Option (Array Nat) := do
  let n := f.nPoints
  let vb := unitBits items lo hi 0 (Array.replicate f.nVars 0)
  let x ← f.var_used_at.scatter? f.nVars n vb (Array.replicate n 0)
  let d ← f.var_defined_at.scatter? f.nVars n vb (Array.replicate n 0)
  let x := cfg.flowBack (fun v _ p => andNot v (rd d p)) (by shrinks) x
  return orImage (pick t items lo hi #[]) x 0 0 0 a

/-- Bit `j` of the result at `p`: the variable `v` with `vb[v] = 2 ^ j` is maybe partly
initialized on exit from `p`. -/
def initChunk? (f : Facts) (cfg child : Edges) (own items : Array Nat) (lo hi : Nat)
    (a : Array Nat) : Option (Array Nat) := do
  let n := f.nPoints
  let np := f.nPaths
  let cover := Paths.cover child np items lo hi
  let x ← f.path_assigned_at_base.scatter? np n cover (Array.replicate n 0)
  let m ← f.path_moved_at_base.scatter? np n cover (Array.replicate n 0)
  let x := cfg.flow (fun v _ q => andNot v (rd m q)) (by shrinks) x
  return orImage (pick own items lo hi #[]) x 0 0 0 a

def initChunks? (f : Facts) (cfg child : Edges) (own items : Array Nat) (lo : Nat)
    (a : Array Nat) : Option (Array Nat) := do
  if lo < items.size then
    let a ← initChunk? f cfg child own items lo (min (lo + W) items.size) a
    initChunks? f cfg child own items (lo + W) a
  else return a
termination_by items.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- `b[q] |= a[p]` for every edge. -/
def step (g : Edges) (a : Array Nat) (i : Nat) (b : Array Nat) : Array Nat :=
  if h : i < g.src.size then step g a (i + 1) (orAt b (rd g.dst i) (rd a g.src[i])) else b
termination_by g.src.size - i

/-- `a[p] |= t[v]` for every variable `v` of `items[lo ..< hi]` that is drop-live at `p`. -/
def dropChunk? (f : Facts) (cfg : Edges) (t items : Array Nat) (lo hi : Nat) (a : Array Nat) :
    Option (Array Nat) := do
  let n := f.nPoints
  let np := f.nPaths
  let vb := unitBits items lo hi 0 (Array.replicate f.nVars 0)
  let child ← f.child_path.edges? np np
  let own ← f.path_is_var.gather? np f.nVars vb (Array.replicate np 0)
  let own := child.flowBack (fun v _ _ => v) (by shrinks) own
  let exit ← initChunks? f cfg child own (support own 0 #[]) 0 (Array.replicate n 0)
  let entry := step cfg exit 0 (Array.replicate n 0)
  let x ← f.var_dropped_at.fold? f.nVars n (fun a v p => orAt a p (rd vb v &&& rd entry p))
    (Array.replicate n 0)
  let d ← f.var_defined_at.scatter? f.nVars n vb (Array.replicate n 0)
  let x := cfg.flowBack (fun v _ p => andNot (v &&& rd exit p) (rd d p)) (by shrinks) x
  return orImage (pick t items lo hi #[]) x 0 0 0 a

def useChunks? (f : Facts) (cfg : Edges) (t items : Array Nat) (lo : Nat) (a : Array Nat) :
    Option (Array Nat) := do
  if lo < items.size then
    let a ← useChunk? f cfg t items lo (min (lo + W) items.size) a
    useChunks? f cfg t items (lo + W) a
  else return a
termination_by items.size - lo
decreasing_by all_goals (simp only [W]; omega)

def dropChunks? (f : Facts) (cfg : Edges) (t items : Array Nat) (lo : Nat) (a : Array Nat) :
    Option (Array Nat) := do
  if lo < items.size then
    let a ← dropChunk? f cfg t items lo (min (lo + W) items.size) a
    dropChunks? f cfg t items (lo + W) a
  else return a
termination_by items.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- `a[p] |= v`, `a[q] |= v` for every edge `p -> q`. -/
def orNodes (g : Edges) (v i : Nat) (a : Array Nat) : Array Nat :=
  if h : i < g.src.size then orNodes g v (i + 1) (orAt (orAt a g.src[i] v) (rd g.dst i) v) else a
termination_by g.src.size - i

/-- The union of `t[o]` over the origins `o` live at `p`, for every point `p`. -/
def image? (f : Facts) (cfg : Edges) (us t : Array Nat) : Option (Array Nat) := do
  let lv ← f.use_of_var_derefs_origin.gather? f.nVars f.nOrigins t (Array.replicate f.nVars 0)
  let a ← useChunks? f cfg lv (support lv 0 #[]) 0 (Array.replicate f.nPoints 0)
  let a ← if f.drop_of_var_derefs_origin.isEmpty || f.var_dropped_at.isEmpty then some a else do
    let ld ← f.drop_of_var_derefs_origin.gather? f.nVars f.nOrigins t (Array.replicate f.nVars 0)
    dropChunks? f cfg ld (support ld 0 #[]) 0 a
  let u := us.foldl (fun acc u => acc ||| rd t u) 0
  return if u = 0 then a else orNodes cfg u 0 a

/-! ## Groups

The loops above work on a group `items[lo ..< hi]` of up to 63 variables or paths. Member `j` of the
group is `items[lo + j]`, and bit `j` of a word is about member `j`. -/

/-- Bit `j` of `x[p]` says whether `L v p` holds for member `j`, `v = items[lo + j]`. -/
def Marks (items : Array Nat) (lo hi : Nat) (L : Nat → Nat → Prop) (x : Array Nat) : Prop :=
  ∀ p j, (rd x p).testBit j = true ↔ (j < W ∧ lo + j < hi) ∧ L (rd items (lo + j)) p

/-- `a'[p]` is `a[p]` together with `t[v]` for every `v` of `items[lo ..< hi]` with `L v p`. -/
def Adds (t items : Array Nat) (L : Nat → Nat → Prop) (lo hi : Nat) (a a' : Array Nat) : Prop :=
  a'.size = a.size ∧ ∀ p b, (rd a' p).testBit b = true ↔ (rd a p).testBit b = true ∨
    ∃ i, lo ≤ i ∧ i < hi ∧ L (rd items i) p ∧ (rd t (rd items i)).testBit b = true

section
variable {f : Facts} {g child : Edges} {r : Rel2} {items t a x : Array Nat} {lo hi n m : Nat}
  {L S N R : Nat → Nat → Prop}

theorem Marks.congr {L' : Nat → Nat → Prop} (h : Marks items lo hi L x)
    (e : ∀ v p, L v p ↔ L' v p) : Marks items lo hi L' x :=
  fun p j => (h p j).trans (and_congr_right fun _ => e _ _)

/-- Bit `j` of entry `v` says whether `v` is member `j`. -/
theorem testBit_unit {v j : Nat} :
    (rd (unitBits items lo hi 0 (Array.replicate n 0)) v).testBit j = true ↔
      (j < W ∧ lo + j < hi) ∧ rd items (lo + j) = v ∧ v < n := by
  simp only [testBit_unitBits, rd_replicate, Array.size_replicate]
  grind

/-- Entry `v` is the union of `t[o]` over the rows `(v, o)`. -/
theorem testBit_gather (h : r.gather? n m t (Array.replicate n 0) = some x) (v b : Nat) :
    (rd x v).testBit b = true ↔ ∃ o, r.Has v o ∧ (rd t o).testBit b = true := by
  obtain ⟨-, range, bits⟩ := Rel2.gather?_some h
  simp only [bits, rd_replicate, Array.size_replicate]
  grind

/-- The rows `(v, p)` of the members `v`. -/
theorem marks_scatter (h : r.scatter? m n (unitBits items lo hi 0 (Array.replicate m 0))
    (Array.replicate n 0) = some x) : Marks items lo hi r.Has x := by
  obtain ⟨-, range, bits⟩ := Rel2.scatter?_some h
  intro p j
  simp only [bits, testBit_unit, rd_replicate, Array.size_replicate]
  grind

/-- The rows `(p, v)` of the members `v`. -/
theorem marks_gather (h : r.gather? n m (unitBits items lo hi 0 (Array.replicate m 0))
    (Array.replicate n 0) = some x) : Marks items lo hi (fun v p => r.Has p v) x := by
  have range := (Rel2.gather?_some h).2.1
  intro p j
  simp only [testBit_gather h, testBit_unit]
  grind

/-- The rows `(m, p)` of the members and of everything above them. -/
theorem marks_cover (hc : child.Is f.nPaths f.nPaths f.child_path.Has)
    (h : r.scatter? f.nPaths n (Paths.cover child f.nPaths items lo hi) (Array.replicate n 0) =
      some x) : Marks items lo hi (fun m p => ∃ a, Theory.Up f m a ∧ r.Has a p) x := by
  intro p j
  rw [Paths.testBit_scatter_cover hc h]
  simp only [Paths.Member, and_assoc, exists_and_left, exists_eq_left']

/-- A search for bit `j` is a search for member `j`, if there is one (`c`). -/
theorem reach_member {c : Prop} {s S N : Nat → Prop} {E ok : Nat → Nat → Prop} {p : Nat}
    (hs : ∀ p, s p ↔ c ∧ S p) (hok : c → ∀ p q, ok p q ↔ N q) :
    Reach s (fun p q => E p q ∧ ok p q) (fun _ => True) (fun _ => True) p ↔
      c ∧ Reach S E (fun _ => True) N p := by
  constructor
  · intro h
    induction h with
    | seed h => exact ⟨((hs _).1 h).1, .seed ((hs _).1 h).2⟩
    | step _ _ he _ ih => exact ⟨ih.1, .step ih.2 trivial he.1 ((hok ih.1 _ _).1 he.2)⟩
  · rintro ⟨hc, h⟩
    induction h with
    | seed h => exact .seed ((hs _).2 ⟨hc, h⟩)
    | step _ _ he hn ih => exact .step ih trivial ⟨he, (hok hc _ _).2 hn⟩ trivial

variable {tr : Nat → Nat → Nat → Nat} {htr : Shrinks tr} {ok : Nat → Nat → Nat → Prop}

/-- Forwards from `S`, entering only `N`: one search for every member. -/
theorem marks_flow (hg : g.Is n n R) (hn : x.size = n) (hx : Marks items lo hi S x)
    (hok : ∀ w p q j, (tr w p q).testBit j = true ↔ w.testBit j = true ∧ ok p q j)
    (hN : ∀ j, j < W ∧ lo + j < hi → ∀ p q, ok p q j ↔ N (rd items (lo + j)) q) :
    Marks items lo hi (fun v => Reach (S v) R (fun _ => True) (N v)) (g.flow tr htr x) :=
  fun p j => (Edges.flow_spec hg hn hok p j).trans (reach_member (hx · j) (hN j))

/-- Backwards from `S`, entering only `N`: one search for every member. -/
theorem marks_flowBack (hg : g.Is n n R) (hn : x.size = n) (hx : Marks items lo hi S x)
    (hok : ∀ w q p j, (tr w q p).testBit j = true ↔ w.testBit j = true ∧ ok q p j)
    (hN : ∀ j, j < W ∧ lo + j < hi → ∀ q p, ok q p j ↔ N (rd items (lo + j)) p) :
    Marks items lo hi (fun v => Reach (S v) (fun q p => R p q) (fun _ => True) (N v))
      (g.flowBack tr htr x) :=
  fun p j => (Edges.flowBack_spec hg hn hok p j).trans (reach_member (hx · j) (hN j))

/-- From marks to unions. Only 63 members have a bit, hence `hW`. -/
theorem adds_orImage (hx : Marks items lo hi L x) (hW : hi ≤ lo + W)
    (hL : ∀ v p, L v p → p < a.size) :
    Adds t items L lo hi a (orImage (pick t items lo hi #[]) x 0 0 0 a) := by
  refine ⟨size_orImage .., fun p b => ?_⟩
  rw [testBit_orImage]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨-, j, hj, hb⟩
    have ⟨⟨_, hlt⟩, hl⟩ := (hx p j).1 hj
    rw [rd_pick, if_pos hlt] at hb
    exact ⟨lo + j, by omega, hlt, hl, hb⟩
  · rintro ⟨i, hle, hlt, hl, hb⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨hL _ _ hl, j, (hx p j).2 ⟨⟨by omega, hlt⟩, hl⟩, by rwa [rd_pick, if_pos hlt]⟩

end

/-! ## One group after the other -/

/-- What `useChunks?`, `dropChunks?` and `initChunks?` have in common: `loop` runs `chunk` on 63
items at a time. -/
def Loops (items : Array Nat) (chunk : Nat → Nat → Array Nat → Option (Array Nat))
    (loop : Nat → Array Nat → Option (Array Nat)) : Prop :=
  ∀ lo a, loop lo a = if lo < items.size then
    (chunk lo (min (lo + W) items.size) a).bind (loop (lo + W)) else some a

section
variable {f : Facts} {cfg child : Edges} {items t own a a' : Array Nat} {lo n : Nat}
  {chunk : Nat → Nat → Array Nat → Option (Array Nat)}
  {loop : Nat → Array Nat → Option (Array Nat)} {L : Nat → Nat → Prop}

theorem loops_use : Loops items (useChunk? f cfg t items) (useChunks? f cfg t items) :=
  fun lo a => by rw [useChunks?]; rfl

theorem loops_init :
    Loops items (initChunk? f cfg child own items) (initChunks? f cfg child own items) :=
  fun lo a => by rw [initChunks?]; rfl

theorem loops_drop : Loops items (dropChunk? f cfg t items) (dropChunks? f cfg t items) :=
  fun lo a => by rw [dropChunks?]; rfl

theorem Loops.adds (hl : Loops items chunk loop)
    (hc : ∀ lo hi a a', hi ≤ lo + W → a.size = n → chunk lo hi a = some a' →
      Adds t items L lo hi a a')
    (ha : a.size = n) (h : loop lo a = some a') : Adds t items L lo items.size a a' := by
  induction k : items.size - lo using Nat.strongRecOn generalizing lo a with
  | _ k ih =>
    rw [hl] at h
    split at h
    · obtain ⟨a₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      have ⟨size₁, bits₁⟩ := hc _ _ _ _ (Nat.min_le_left ..) ha h₁
      have ⟨size₂, bits₂⟩ := ih _ (by simp only [W]; omega) (size₁.trans ha) h₂ rfl
      refine ⟨size₂.trans size₁, fun p b => ?_⟩
      rw [bits₂, bits₁]
      grind
    · cases h
      exact ⟨rfl, fun p b => ⟨.inl, fun h => h.elim id fun ⟨i, _, _, _⟩ => by omega⟩⟩

theorem Loops.ne_none (hl : Loops items chunk loop) (hc : ∀ lo hi a, chunk lo hi a ≠ none) :
    loop lo a ≠ none := by
  induction k : items.size - lo using Nat.strongRecOn generalizing lo a with
  | _ k ih =>
    rw [hl]
    split
    · match h : chunk lo (min (lo + W) items.size) a with
      | none => exact absurd h (hc _ _ _)
      | some a₁ => exact ih _ (by simp only [W]; omega) rfl
    · exact Option.some_ne_none a

/-- All groups of `support t` together. Skipping the empty sets loses nothing. -/
theorem Adds.all (h : Adds t (support t 0 #[]) L 0 (support t 0 #[]).size a a') (p b : Nat) :
    (rd a' p).testBit b = true ↔
      (rd a p).testBit b = true ∨ ∃ v, L v p ∧ (rd t v).testBit b = true := by
  rw [h.2]
  refine or_congr_right ⟨fun ⟨i, _, _, hl, hb⟩ => ⟨_, hl, hb⟩, fun ⟨v, hl, hb⟩ => ?_⟩
  have hv : v ∈ support t 0 #[] := mem_support.2 (ne_zero_iff_bit.2 ⟨b, hb⟩)
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hv
  rw [← rd_eq_getElem hi] at hl hb
  exact ⟨i, Nat.zero_le _, hi, hl, hb⟩

end

/-! ## What a group adds -/

section
variable {f : Facts} {cfg child : Edges} {t own items a a' x : Array Nat} {lo hi : Nat}

/-- A group of variables, where they are use-live. -/
theorem useChunk?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (hW : hi ≤ lo + W)
    (ha : a.size = f.nPoints) (h : useChunk? f cfg t items lo hi a = some a') :
    Adds t items (Spec.VarLiveOnEntry f) lo hi a a' := by
  simp only [useChunk?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨x, hx, d, hd, h⟩ := h
  cases h
  have ⟨size, range, _⟩ := Rel2.scatter?_some hx
  have defined := marks_scatter hd
  have live : Marks items lo hi (Spec.VarLiveOnEntry f)
      (cfg.flowBack (fun v _ p => andNot v (rd d p)) (by shrinks) x) :=
    (marks_flowBack hcfg (by simp [size]) (marks_scatter hx)
      (ok := fun _ p j => ¬ (rd d p).testBit j = true)
      (N := fun v p => ¬ f.var_defined_at.Has v p)
      (by simp [testBit_andNot]) (fun j hj _ p => by simp [defined p j, hj])).congr
      fun v p => (Theory.varLive_iff_reach f).symm
  refine adds_orImage live hW fun v p hv => ha ▸ ?_
  cases hv with
  | base h => exact (range _ _ h).2
  | step _ he _ => exact (hcfg.bound _ _ he).1

/-- A group of paths, where they are maybe initialized on exit. -/
theorem initChunk?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hc : child.Is f.nPaths f.nPaths f.child_path.Has) (hW : hi ≤ lo + W)
    (ha : a.size = f.nPoints) (h : initChunk? f cfg child own items lo hi a = some a') :
    Adds own items (Spec.PathMaybeInitializedOnExit f) lo hi a a' := by
  simp only [initChunk?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨x, hx, d, hd, h⟩ := h
  cases h
  have ⟨size, range, _⟩ := Rel2.scatter?_some hx
  have assigned := (marks_cover hc hx).congr fun m p => (Theory.assigned_iff_up f).symm
  have moved := (marks_cover hc hd).congr fun m p => (Theory.moved_iff_up f).symm
  have init : Marks items lo hi (Spec.PathMaybeInitializedOnExit f)
      (cfg.flow (fun v _ q => andNot v (rd d q)) (by shrinks) x) :=
    (marks_flow hcfg (by simp [size]) assigned
      (ok := fun _ q j => ¬ (rd d q).testBit j = true)
      (N := fun m q => ¬ Spec.PathMovedAt f m q)
      (by simp [testBit_andNot]) (fun j hj _ q => by simp [moved q j, hj])).congr
      fun m p => (Theory.init_iff_reach f).symm
  refine adds_orImage init hW fun m p hm => ha ▸ ?_
  cases hm with
  | base h =>
    obtain ⟨_, _, h⟩ := (Theory.assigned_iff_up f).1 h
    exact (range _ _ h).2
  | step _ he _ => exact (hcfg.bound _ _ he).2

theorem testBit_step_from {g : Edges} {b : Array Nat} {i : Nat} (q j : Nat) :
    (rd (step g x i b) q).testBit j = true ↔ (rd b q).testBit j = true ∨ q < b.size ∧
      ∃ k, i ≤ k ∧ k < g.src.size ∧ rd g.dst k = q ∧ (rd x (rd g.src k)).testBit j = true := by
  fun_induction step g x i b <;> grind [rd_orAt, size_orAt, rd_eq_getElem]

/-- `step` takes the union over the incoming edges. -/
theorem testBit_step (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (q j : Nat) :
    (rd (step cfg x 0 (Array.replicate f.nPoints 0)) q).testBit j = true ↔
      ∃ p, (rd x p).testBit j = true ∧ f.cfg_edge.Has p q := by
  rw [testBit_step_from, Array.size_replicate]
  constructor
  · rintro (h | ⟨_, k, _, hk, hq, h⟩)
    · simp [rd_replicate] at h
    · exact ⟨_, h, (hcfg.edge _ _).1 ⟨k, hk, rfl, hq⟩⟩
  · rintro ⟨p, h, he⟩
    obtain ⟨k, hk, rfl, hq⟩ := (hcfg.edge _ _).2 he
    exact .inr ⟨(hcfg.bound _ _ he).2, k, Nat.zero_le _, hk, hq, h⟩

/-- A group of variables, where they are drop-live. -/
theorem dropChunk?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has) (hW : hi ≤ lo + W)
    (ha : a.size = f.nPoints) (h : dropChunk? f cfg t items lo hi a = some a') :
    Adds t items (Spec.VarDropLiveOnEntry f) lo hi a a' := by
  simp only [dropChunk?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨child, hchild, root, hroot, exit, hexit, x, hx, d, hd, h⟩ := h
  cases h
  have hc := Rel2.edges?_some hchild
  have owns : Marks items lo hi (fun v m => Spec.PathBeginsWithVar f m v)
      (child.flowBack (fun v _ _ => v) (by shrinks) root) :=
    (marks_flowBack hc (by simp [(Rel2.gather?_some hroot).1]) (marks_gather hroot)
      (ok := fun _ _ _ => True) (N := fun _ _ => True) (by simp) (by simp)).congr
      fun v m => (Theory.beginsWithVar_iff_reach f).symm
  generalize child.flowBack _ _ root = own at owns hexit
  have onExit : Marks items lo hi (Spec.VarMaybePartlyInitializedOnExit f) exit := by
    have init := loops_init.adds (fun _ _ _ _ => initChunk?_some hcfg hc) Array.size_replicate hexit
    intro p j
    simp only [init.all, rd_replicate, owns _ j, Spec.VarMaybePartlyInitializedOnExit]
    grind
  have onEntry : Marks items lo hi (Spec.VarMaybePartlyInitializedOnEntry f)
      (step cfg exit 0 (Array.replicate f.nPoints 0)) := by
    intro p j
    simp only [testBit_step hcfg, onExit _ j, Spec.VarMaybePartlyInitializedOnEntry]
    grind
  have ⟨fold, range⟩ := Rel2.fold?_some hx
  have dropped : Marks items lo hi
      (fun v p => f.var_dropped_at.Has v p ∧ Spec.VarMaybePartlyInitializedOnEntry f v p) x := by
    intro p j
    simp only [fold, testBit_foldl_orAt, Nat.testBit_and, Bool.and_eq_true, testBit_unit]
    constructor
    · rintro (h | ⟨_, ⟨v, _⟩, hr, rfl, ⟨hj, rfl, _⟩, he⟩)
      · simp [rd_replicate] at h
      · exact ⟨hj, Rel2.mem_toList.1 hr, ((onEntry _ j).1 he).2⟩
    · rintro ⟨hj, hr, he⟩
      have ⟨hv, hp⟩ := range _ _ hr
      exact .inr ⟨by simpa using hp, (_, p), Rel2.mem_toList.2 hr, rfl, ⟨hj, rfl, hv⟩,
        (onEntry p j).2 ⟨hj, he⟩⟩
  have defined := marks_scatter hd
  have live : Marks items lo hi (Spec.VarDropLiveOnEntry f)
      (cfg.flowBack (fun v _ p => andNot (v &&& rd exit p) (rd d p)) (by shrinks) x) :=
    (marks_flowBack hcfg (by rw [fold, size_foldl_orAt, Array.size_replicate]) dropped
      (ok := fun _ p j => ¬ (rd d p).testBit j = true ∧ (rd exit p).testBit j = true)
      (N := fun v p => ¬ f.var_defined_at.Has v p ∧ Spec.VarMaybePartlyInitializedOnExit f v p)
      (by simp [testBit_andNot, and_assoc, and_comm])
      (fun j hj _ p => by simp [defined p j, onExit p j, hj])).congr
      fun v p => (Theory.varDropLive_iff_reach f).symm
  refine adds_orImage live hW fun v p hv => ha ▸ ?_
  cases hv with
  | base h _ => exact (range _ _ h).2
  | step _ he _ _ => exact (hcfg.bound _ _ he).1

end

/-! ## Nothing fails if every row is in range -/

section
variable {f : Facts} {cfg child : Edges} {t own items a : Array Nat} {lo hi : Nat}

theorem bind_ne_none {α β : Type} {o : Option α} {k : α → Option β} (ho : o ≠ none)
    (hk : ∀ a, k a ≠ none) : o.bind k ≠ none := by
  cases o with
  | none => exact absurd rfl ho
  | some a => exact hk a

/-- `h` is the contract of a reader, `wf` a field of `Facts.WF`. -/
theorem read_ne_none {α : Type} {o : Option α} {r : Rel2} {n m : Nat}
    (h : o = none → ∃ x y, r.Has x y ∧ ¬ (x < n ∧ y < m))
    (wf : ∀ x y, r.Has x y → x < n ∧ y < m) : o ≠ none :=
  fun ho => have ⟨x, y, hr, hn⟩ := h ho; hn (wf x y hr)

theorem useChunk?_ne_none (wf : f.WF) : useChunk? f cfg t items lo hi a ≠ none :=
  bind_ne_none (read_ne_none Rel2.scatter?_none wf.var_used_at) fun _ =>
  bind_ne_none (read_ne_none Rel2.scatter?_none wf.var_defined_at) fun _ =>
  Option.some_ne_none _

theorem initChunk?_ne_none (wf : f.WF) : initChunk? f cfg child own items lo hi a ≠ none :=
  bind_ne_none (read_ne_none Rel2.scatter?_none wf.path_assigned_at_base) fun _ =>
  bind_ne_none (read_ne_none Rel2.scatter?_none wf.path_moved_at_base) fun _ =>
  Option.some_ne_none _

theorem dropChunk?_ne_none (wf : f.WF) : dropChunk? f cfg t items lo hi a ≠ none :=
  bind_ne_none (read_ne_none Rel2.edges?_none wf.child_path) fun _ =>
  bind_ne_none (read_ne_none Rel2.gather?_none wf.path_is_var) fun _ =>
  bind_ne_none (loops_init.ne_none fun _ _ _ => initChunk?_ne_none wf) fun _ =>
  bind_ne_none (read_ne_none Rel2.fold?_none wf.var_dropped_at) fun _ =>
  bind_ne_none (read_ne_none Rel2.scatter?_none wf.var_defined_at) fun _ =>
  Option.some_ne_none _

end

/-! ## The rest of `image?` -/

section
variable {f : Facts} {cfg : Edges} {a : Array Nat}

/-- Only a variable that is dropped somewhere is drop-live anywhere. -/
theorem exists_drop {v p : Nat} (h : Spec.VarDropLiveOnEntry f v p) :
    ∃ q, f.var_dropped_at.Has v q := by
  induction h with
  | base h _ => exact ⟨_, h⟩
  | step _ _ _ _ ih => exact ih

theorem testBit_orNodes_from {g : Edges} {v i : Nat} (p b : Nat) :
    (rd (orNodes g v i a) p).testBit b = true ↔ (rd a p).testBit b = true ∨ p < a.size ∧
      v.testBit b = true ∧ ∃ k, i ≤ k ∧ k < g.src.size ∧ (rd g.src k = p ∨ rd g.dst k = p) := by
  fun_induction orNodes g v i a <;> grind [rd_orAt, size_orAt, rd_eq_getElem]

theorem size_orNodes {g : Edges} {v i : Nat} : (orNodes g v i a).size = a.size := by
  fun_induction orNodes g v i a <;> simp [size_orAt, *]

/-- `orNodes` adds `v` at every point that occurs in an edge. -/
theorem testBit_orNodes (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (ha : a.size = f.nPoints) (v p b : Nat) : (rd (orNodes cfg v 0 a) p).testBit b = true ↔
      (rd a p).testBit b = true ∨ v.testBit b = true ∧ Spec.CfgNode f p := by
  rw [testBit_orNodes_from]
  refine or_congr_right ⟨fun ⟨_, hv, k, _, hk, h⟩ => ⟨hv, ?_⟩, fun ⟨hv, q, h⟩ => ?_⟩
  · rcases h with rfl | rfl
    · exact ⟨_, .inl ((hcfg.edge _ _).1 ⟨k, hk, rfl, rfl⟩)⟩
    · exact ⟨_, .inr ((hcfg.edge _ _).1 ⟨k, hk, rfl, rfl⟩)⟩
  · rcases h with h | h
    · obtain ⟨k, hk, hs, _⟩ := (hcfg.edge _ _).2 h
      exact ⟨ha ▸ (hcfg.bound _ _ h).1, hv, k, Nat.zero_le _, hk, .inl hs⟩
    · obtain ⟨k, hk, _, hd⟩ := (hcfg.edge _ _).2 h
      exact ⟨ha ▸ (hcfg.bound _ _ h).2, hv, k, Nat.zero_le _, hk, .inr hd⟩

end

/-! ## Contracts -/

variable {f : Facts} {cfg : Edges} {us t a : Array Nat}

/-- **What `image?` computes**: bit `b` is set at `p` iff it is in `t[o]` for an origin `o` live
at `p`. -/
theorem image?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hus : ∀ u, u ∈ us ↔ f.universal_region.Has u) (h : image? f cfg us t = some a) :
    a.size = f.nPoints ∧ ∀ p b, (rd a p).testBit b = true ↔
      ∃ o, Spec.OriginLiveOnEntry f o p ∧ (rd t o).testBit b = true := by
  simp only [image?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  generalize hu : us.foldl (fun acc u => acc ||| rd t u) 0 = u at h
  obtain ⟨lv, hlv, a₁, h₁, h⟩ := h
  have use := loops_use.adds (fun _ _ _ _ => useChunk?_some hcfg) Array.size_replicate h₁
  have size₁ : a₁.size = f.nPoints := use.1.trans Array.size_replicate
  have ⟨a₂, size₂, drop, h⟩ : ∃ a₂ : Array Nat, a₂.size = f.nPoints ∧
      (∀ p b, (rd a₂ p).testBit b = true ↔ (rd a₁ p).testBit b = true ∨
        ∃ v, Spec.VarDropLiveOnEntry f v p ∧
          ∃ o, f.drop_of_var_derefs_origin.Has v o ∧ (rd t o).testBit b = true) ∧
      (if u = 0 then a₂ else orNodes cfg u 0 a₂) = a := by
    split at h
    · next hempty =>
      refine ⟨a₁, size₁, fun p b => ⟨.inl, fun h => h.elim id ?_⟩, by simpa using h⟩
      rintro ⟨v, hv, o, ho, _⟩
      obtain ⟨q, hq⟩ := exists_drop hv
      simp only [Bool.or_eq_true, Rel2.isEmpty_iff] at hempty
      exact (hempty.elim (· v o ho) (· v q hq)).elim
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ld, hld, a₂, h₂, h⟩ := h
      have drop := loops_drop.adds (fun _ _ _ _ => dropChunk?_some hcfg) size₁ h₂
      exact ⟨a₂, drop.1.trans size₁, fun p b => by simp only [drop.all, testBit_gather hld], h⟩
  have univ : ∀ b, u.testBit b = true ↔
      ∃ o, f.universal_region.Has o ∧ (rd t o).testBit b = true := by
    simp [← hu, ← Array.foldl_toList, testBit_foldl_or, hus]
  have nodes : ∀ p b, (rd a p).testBit b = true ↔
      (rd a₂ p).testBit b = true ∨ u.testBit b = true ∧ Spec.CfgNode f p := by
    intro p b
    rw [← h]
    split
    · next h0 => simp [h0]
    · exact testBit_orNodes hcfg size₂ ..
  refine ⟨?_, fun p b => ?_⟩
  · rw [← h]
    split
    · exact size₂
    · exact size_orNodes.trans size₂
  · simp only [nodes, univ, drop, use.all, testBit_gather hlv, rd_replicate,
      Spec.OriginLiveOnEntry]
    grind

/-- It gives up only on input with an id out of range. -/
theorem image?_none (h : image? f cfg us t = none) : ¬ f.WF := by
  intro wf
  refine bind_ne_none (read_ne_none Rel2.gather?_none wf.use_of_var_derefs_origin) (fun _ =>
    bind_ne_none (loops_use.ne_none fun _ _ _ => useChunk?_ne_none wf) fun _ => ?_) h
  split
  · exact Option.some_ne_none _
  · exact bind_ne_none (read_ne_none Rel2.gather?_none wf.drop_of_var_derefs_origin) fun _ =>
      bind_ne_none (loops_drop.ne_none fun _ _ _ => dropChunk?_ne_none wf) fun _ =>
      Option.some_ne_none _

end VP.Live
