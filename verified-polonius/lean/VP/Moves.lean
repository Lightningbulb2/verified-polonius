/-
# Stage M: move errors

Which paths may be uninitialized where they are accessed. Functions with at most 63 paths are
solved outright. For larger ones a cheap test first clears every path whose accesses all follow
an assignment in the same straight line of code; the rest is solved exactly, 63 paths at a time.
-/
import VP.Paths

namespace VP.Moves

/-- `a[q] = 1` if some edge enters `q` from a point other than `q - 1`. -/
def starts (g : Edges) (i : Nat) (a : Array Nat) : Array Nat :=
  if h : i < g.src.size then
    let q := rd g.dst i
    if q = g.src[i] + 1 then starts g (i + 1) a else starts g (i + 1) (wr a q 1)
  else a
termination_by g.src.size - i

/-- `a[q]` = the largest `h ≤ q` such that every point in `(h, q]` is entered only from the
point before it. -/
def heads (q h : Nat) (a : Array Nat) : Array Nat :=
  if hq : q < a.size then
    let h := if a[q] = 0 then h else q
    heads (q + 1) h (a.set q h)
  else a
termination_by a.size - q
decreasing_by simp only [Array.size_set]; omega

/-- Paths that may have a move error, as a 0/1 table. -/
def flags? (f : Facts) (cfg child : Edges) : Option (Array Nat) := do
  let n := f.nPoints
  let np := f.nPaths
  let head := heads 0 0 (starts cfg 0 (Array.replicate n 0))
  -- one more than some point that assigns the path
  let asg ← f.path_assigned_at_base.fold? np n (fun a m p => wr a m (p + 1)) (Array.replicate np 0)
  -- `n + 1`: never moved; `≤ n`: first move that is not before that assignment, or `n`
  let lim ← f.path_moved_at_base.fold? np n
    (fun a m p =>
      let p := if p + 1 < rd asg m then n else p
      if p < rd a m then wr a m p else a) (Array.replicate np (n + 1))
  -- paths with a parent or a child are always flagged when accessed
  let lim := child.src.foldl (fun a m => wr a m 0) lim
  let lim := child.dst.foldl (fun a m => wr a m 0) lim
  let asg := child.src.foldl (fun a m => wr a m 0) asg
  let asg := child.dst.foldl (fun a m => wr a m 0) asg
  let fl ← f.path_accessed_at_base.fold? np n
    (fun a m q =>
      let l := rd lim m
      let s := rd asg m
      if l ≤ n && !(rd head q < s && s ≤ q && q ≤ l) then wr a m 1 else a) (Array.replicate np 0)
  -- accessing a path accesses its descendants
  return child.flowBack (fun v _ _ => v) (by shrinks) fl

/-- `(items[lo + j], q)` for every edge `p -> q` and every bit `j` of both `x[p]` and `acc[q]`. -/
def reportAll (items : Array Nat) (lo : Nat) (g : Edges) (x acc : Array Nat) (i : Nat)
    (out : Array (Nat × Nat)) : Array (Nat × Nat) :=
  if h : i < g.src.size then
    let q := rd g.dst i
    let w := rd x g.src[i] &&& rd acc q
    if w = 0 then reportAll items lo g x acc (i + 1) out
    else reportAll items lo g x acc (i + 1)
      (foldBits (fun out j => out.push (rd items j, q)) lo w out)
  else out
termination_by g.src.size - i

/-- Exact move errors of the paths `items[lo ..< hi]`. -/
def chunk? (f : Facts) (cfg child : Edges) (items : Array Nat) (lo hi : Nat)
    (out : Array (Nat × Nat)) : Option (Array (Nat × Nat)) := do
  let n := f.nPoints
  let np := f.nPaths
  let cover := Paths.cover child np items lo hi
  let asg ← f.path_assigned_at_base.scatter? np n cover (Array.replicate n 0)
  let x ← f.path_moved_at_base.scatter? np n cover (Array.replicate n 0)
  let acc ← f.path_accessed_at_base.scatter? np n cover (Array.replicate n 0)
  let x := cfg.flow (fun v _ q => andNot v (rd asg q)) (by shrinks) x
  return reportAll items lo cfg x acc 0 out

/-- Exact move errors of the paths listed from `lo` on, 63 at a time. -/
def chunks? (f : Facts) (cfg child : Edges) (items : Array Nat) (lo : Nat)
    (out : Array (Nat × Nat)) : Option (Array (Nat × Nat)) := do
  if lo < items.size then
    let out ← chunk? f cfg child items lo (min (lo + W) items.size) out
    chunks? f cfg child items (lo + W) out
  else return out
termination_by items.size - lo
decreasing_by all_goals (simp only [W]; omega)

/-- All `(path, point)` with a move error. -/
def errors? (f : Facts) (cfg : Edges) : Option (Array (Nat × Nat)) := do
  if f.path_accessed_at_base.isEmpty || f.path_moved_at_base.isEmpty then return #[]
  let child ← f.child_path.edges? f.nPaths f.nPaths
  if f.nPaths ≤ W then
    chunk? f cfg child (Array.range f.nPaths) 0 f.nPaths #[]
  else
    let fl ← flags? f cfg child
    chunks? f cfg child (support fl 0 #[]) 0 #[]

/-! ## Straight lines of code

Why the cheap test is right: first a fact about the rules, then what `starts` and `heads` find. -/

/-- If every point in `(h, q]` is entered only from the point before it, then every way into `q`
runs through `a, a + 1, .., q - 1`, for any `a` in `[h, q)`. So if `m` is assigned at `a` and not
moved from there to `q`, it has no move error at `q`. -/
theorem not_moveError_of_line {f : Facts} {m h a q : Nat}
    (line : ∀ p r, h < r → r ≤ q → f.cfg_edge.Has p r → p + 1 = r)
    (ha : h ≤ a) (haq : a < q) (asg : Spec.PathAssignedAt f m a)
    (mv : ∀ r, a ≤ r → r < q → ¬ Spec.PathMovedAt f m r) : ¬ Spec.MoveError f m q := by
  have clear : ∀ p, Spec.PathMaybeUninitializedOnExit f m p → a ≤ p → p < q → False := by
    intro p hu
    induction hu with
    | base h => exact fun h₁ h₂ => mv _ h₁ h₂ h
    | @step r' r _ he hn ih =>
      intro h₁ h₂
      have hne : a ≠ r := fun e => hn (e ▸ asg)
      have := line _ _ (by omega) (by omega) he
      exact ih (by omega) (by omega)
  rintro ⟨p, hu, he, -⟩
  have := line _ _ (by omega) (Nat.le_refl q) he
  exact clear p hu (by omega) (by omega)

/-- Where `starts` leaves 0, every edge comes from the point before. -/
theorem of_starts_eq_zero {g : Edges} {i : Nat} {a : Array Nat} {q : Nat} (hq : q < a.size)
    (h : rd (starts g i a) q = 0) :
    rd a q = 0 ∧ ∀ e, i ≤ e → e < g.src.size → rd g.dst e = q → rd g.src e + 1 = q := by
  fun_induction starts g i a with
  | case1 i a hi q' heq ih =>
    obtain ⟨h₁, h₂⟩ := ih hq h
    refine ⟨h₁, fun e he hes hd => ?_⟩
    by_cases hei : e = i
    · subst hei; rw [rd_eq_getElem hi]; omega
    · exact h₂ e (by omega) hes hd
  | case2 i a hi q' hne ih =>
    obtain ⟨h₁, h₂⟩ := ih (by rwa [size_wr]) h
    rw [rd_wr] at h₁
    have hqq : q' ≠ q := fun e => by simp [e, hq] at h₁
    refine ⟨by simpa [hqq] using h₁, fun e he hes hd => ?_⟩
    have hei : e ≠ i := by rintro rfl; exact hqq hd
    exact h₂ e (by omega) hes hd
  | case3 i a hi => exact ⟨h, fun e he hes => by omega⟩

/-- `heads` writes, for every point `i` from `q` on, a point after which `a` is 0 up to `i`.
Entries before `q` are finished. -/
theorem heads_spec {q h : Nat} {a : Array Nat} (hh : h ≤ q) :
    (∀ i, i < q → rd (heads q h a) i = rd a i) ∧
    ∀ i, q ≤ i → i < a.size → h ≤ rd (heads q h a) i ∧
      ∀ r, q ≤ r → r ≤ i → rd (heads q h a) i < r → rd a r = 0 := by
  fun_induction heads q h a with
  | case1 q h a hq h' ih =>
    have hh' : h ≤ h' ∧ h' ≤ q ∧ (h' < q → rd a q = 0) := by
      simp only [h', rd_eq_getElem hq]; split <;> omega
    have hs : ∀ i, rd (a.set q h' hq) i = if i = q then h' else rd a i := by
      intro i; rw [← wr_eq_set hq, rd_wr]; simp [hq, eq_comm]
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    simp only [Array.size_set, hs] at h₁ h₂
    refine ⟨fun i hi => by rw [h₁ i (by omega), if_neg (by omega)], fun i hi his => ?_⟩
    by_cases hiq : i = q
    · subst hiq
      rw [h₁ i (by omega), if_pos rfl]
      exact ⟨hh'.1, fun r _ _ hr => (show r = i by omega) ▸ hh'.2.2 (by omega)⟩
    · obtain ⟨hle, h₂⟩ := h₂ i (by omega) his
      refine ⟨by omega, fun r hr hri hlt => ?_⟩
      by_cases hrq : r = q
      · exact hrq ▸ hh'.2.2 (by omega)
      · simpa [hrq] using h₂ r (by omega) hri hlt
  | case2 q h a hq => exact ⟨fun _ _ => rfl, fun i h₁ h₂ => by omega⟩

theorem size_starts (g : Edges) (i : Nat) (a : Array Nat) : (starts g i a).size = a.size := by
  fun_induction starts g i a with
  | case1 _ _ _ _ _ ih => exact ih
  | case2 _ _ _ _ _ ih => rw [ih, size_wr]
  | case3 => rfl

/-- What `head[q] = h` means: every point in `(h, q]` is entered only from the point before. -/
theorem line_of_heads {g : Edges} {n p r q : Nat} {R : Nat → Nat → Prop} (hg : g.Is n n R)
    (hq : q < n) (hr : rd (heads 0 0 (starts g 0 (Array.replicate n 0))) q < r) (hrq : r ≤ q)
    (he : R p r) : p + 1 = r := by
  have hs : (starts g 0 (Array.replicate n 0)).size = n := by rw [size_starts, Array.size_replicate]
  have ⟨_, hz⟩ := (heads_spec (Nat.le_refl 0)).2 q (Nat.zero_le q) (hs ▸ hq)
  obtain ⟨e, hes, rfl, rfl⟩ := (hg.edge _ _).2 he
  exact (of_starts_eq_zero (by rw [Array.size_replicate]; omega)
    (hz _ (Nat.zero_le _) hrq hr)).2 e (Nat.zero_le e) hes rfl

/-! ## One group of paths, and all groups -/

/-- `reportAll` adds `(items[lo + j], q)` for every edge `p -> q` from number `i` on and every bit
`j` of both `x[p]` and `acc[q]`. -/
theorem mem_reportAll {items : Array Nat} {lo : Nat} {g : Edges} {x acc : Array Nat} {i : Nat}
    {out : Array (Nat × Nat)} {c : Nat × Nat} :
    c ∈ reportAll items lo g x acc i out ↔ c ∈ out ∨ ∃ e, i ≤ e ∧ e < g.src.size ∧
      ∃ j, (rd x (rd g.src e) &&& rd acc (rd g.dst e)).testBit j = true ∧
        (rd items (lo + j), rd g.dst e) = c := by
  -- the edges from `i` on are edge `i` and those from `i + 1` on
  have first : ∀ {P : Nat → Prop} {i}, i < g.src.size →
      ((∃ e, i ≤ e ∧ e < g.src.size ∧ P e) ↔ P i ∨ ∃ e, i + 1 ≤ e ∧ e < g.src.size ∧ P e) := by
    intro P i hi
    constructor
    · rintro ⟨e, h₁, h₂, h⟩
      by_cases hei : e = i
      · exact .inl (hei ▸ h)
      · exact .inr ⟨e, by omega, h₂, h⟩
    · rintro (h | ⟨e, h₁, h₂, h⟩)
      · exact ⟨i, Nat.le_refl i, hi, h⟩
      · exact ⟨e, by omega, h₂, h⟩
  fun_induction reportAll items lo g x acc i out with
  | case1 i out hi q w hw ih =>
    have hw : ∀ j, (rd x (rd g.src i) &&& rd acc (rd g.dst i)).testBit j = false := by
      rw [rd_eq_getElem hi]; exact eq_zero_iff_bits.1 hw
    simp only [ih, first hi, hw, Bool.false_eq_true, false_and, exists_false, false_or]
  | case2 i out hi q w hw ih =>
    have now := mem_foldl_push (bitsFrom lo w) (fun _ => False) (fun j => (rd items j, q)) out c
    simp only [if_false, not_false_eq_true, true_and, mem_bitsFrom, ← foldBits_eq] at now
    refine ih.trans ?_
    rw [now, first hi, or_assoc, rd_eq_getElem hi]
    refine or_congr_right (or_congr_left ?_)
    exact ⟨fun ⟨_, ⟨j, hj, hw⟩, h⟩ => ⟨j, hw, hj ▸ h⟩, fun ⟨j, hw, h⟩ => ⟨_, ⟨j, rfl, hw⟩, h⟩⟩
  | case3 i out hi => exact ⟨.inl, fun h => h.elim id fun ⟨e, h₁, h₂, _⟩ => by omega⟩

section
variable {f : Facts} {cfg child : Edges} {items : Array Nat} {out out' : Array (Nat × Nat)}

/-- In a table filled through `cover`, bit `j` speaks of path number `j` of the group. -/
theorem testBit_member {r : Rel2} {x : Array Nat} {lo hi n j m : Nat}
    (hc : child.Is f.nPaths f.nPaths f.child_path.Has)
    (h : r.scatter? f.nPaths n (Paths.cover child f.nPaths items lo hi) (Array.replicate n 0) =
      some x)
    (hm : Paths.Member items lo hi j m) (p : Nat) :
    (rd x p).testBit j = true ↔ ∃ a, Theory.Up f m a ∧ r.Has a p := by
  rw [Paths.testBit_scatter_cover hc h]
  exact ⟨fun ⟨_, hm', h⟩ => hm.2.2 ▸ hm'.2.2 ▸ h, fun h => ⟨m, hm, h⟩⟩

/-- `chunk?` adds the move errors of the paths in its group. It has also checked the paths of
all accesses. -/
theorem chunk?_some {lo hi : Nat} (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hc : child.Is f.nPaths f.nPaths f.child_path.Has)
    (h : chunk? f cfg child items lo hi out = some out') :
    (∀ a p, f.path_accessed_at_base.Has a p → a < f.nPaths) ∧ ∀ m q, (m, q) ∈ out' ↔
      (m, q) ∈ out ∨ (∃ j, Paths.Member items lo hi j m) ∧ Spec.MoveError f m q := by
  simp only [chunk?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨asg, hasg, x, hx, acc, hacc, rfl⟩ := h
  refine ⟨fun a p h => ((Rel2.scatter?_some hacc).2.1 a p h).1, fun m q => ?_⟩
  have hsize : x.size = f.nPoints := by rw [(Rel2.scatter?_some hx).1, Array.size_replicate]
  have uninit : ∀ {j m}, Paths.Member items lo hi j m → ∀ p,
      ((rd (cfg.flow (fun v _ q => andNot v (rd asg q)) (by shrinks) x) p).testBit j = true ↔
        Spec.PathMaybeUninitializedOnExit f m p) := by
    intro j m hm p
    rw [Edges.flow_spec (ok := fun _ q b => True ∧ ¬ (rd asg q).testBit b = true) hcfg hsize
      (by simp [testBit_andNot]), reach_and, Theory.uninit_iff_reach]
    exact Theory.reach_congr
      (fun p => (testBit_member hc hx hm p).trans (Theory.moved_iff_up f).symm)
      (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ q _ => not_congr
        ((testBit_member hc hasg hm q).trans (Theory.assigned_iff_up f).symm))
  simp only [mem_reportAll, Nat.testBit_and, Bool.and_eq_true]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨e, -, he, j, ⟨hu, ha⟩, hmq⟩
    obtain ⟨m', hm, ha⟩ := (Paths.testBit_scatter_cover hc hacc _ j).1 ha
    cases hm.2.2 ▸ hmq
    exact ⟨⟨j, hm⟩, _, (uninit hm _).1 hu, (hcfg.edge _ _).1 ⟨e, he, rfl, rfl⟩,
      (Theory.accessed_iff_up f).2 ha⟩
  · rintro ⟨⟨j, hm⟩, p, hu, he, ha⟩
    obtain ⟨e, hes, rfl, rfl⟩ := (hcfg.edge _ _).2 he
    exact ⟨e, Nat.zero_le e, hes, j, ⟨(uninit hm _).2 hu,
      (testBit_member hc hacc hm _).2 ((Theory.accessed_iff_up f).1 ha)⟩, by rw [hm.2.2]⟩

/-- `chunks?` adds the move errors of all paths listed from `lo` on. -/
theorem chunks?_some {lo : Nat} (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hc : child.Is f.nPaths f.nPaths f.child_path.Has)
    (h : chunks? f cfg child items lo out = some out') (m q : Nat) : (m, q) ∈ out' ↔
      (m, q) ∈ out ∨ (∃ i, lo ≤ i ∧ i < items.size ∧ rd items i = m) ∧ Spec.MoveError f m q := by
  fun_induction chunks? f cfg child items lo out with
  | case1 lo out hlt ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨out₁, h₁, h⟩ := h
    rw [ih out₁ h, (chunk?_some hcfg hc h₁).2, or_assoc, ← or_and_right]
    refine or_congr_right (and_congr_left fun _ => ⟨?_, ?_⟩)
    · rintro (⟨j, hj, hi, h⟩ | ⟨i, hle, hi, h⟩)
      · exact ⟨lo + j, by omega, by omega, h⟩
      · exact ⟨i, by omega, hi, h⟩
    · rintro ⟨i, hle, hi, h⟩
      by_cases hiW : i < lo + W
      · exact .inl ⟨i - lo, by omega, by omega, by rwa [Nat.add_sub_cancel' hle]⟩
      · exact .inr ⟨i, by omega, hi, h⟩
  | case2 lo out hlt =>
    cases h
    exact ⟨.inl, fun h => h.elim id fun ⟨⟨i, h₁, h₂, _⟩, _⟩ => by omega⟩

/-! ## The cheap test

First what its tables say, then that it flags every path with a move error. -/

/-- Writing `y + 1` for every row `(x, y)`: a nonzero entry comes from a row. -/
theorem fold?_write {r : Rel2} {n k : Nat} {t : Array Nat}
    (h : r.fold? n k (fun a x y => wr a x (y + 1)) (Array.replicate n 0) = some t) :
    ∀ x y, rd t x = y + 1 → r.Has x y := by
  rw [(Rel2.fold?_some h).1]
  refine List.foldlRecOn (motive := fun a => ∀ x y, rd a x = y + 1 → r.Has x y) _ _ ?_ ?_
  · intro x y h
    rw [rd_replicate] at h
    split at h <;> cases h
  · intro a ih c hc x y h
    rw [rd_wr] at h
    split at h
    · next hx =>
      cases h
      exact hx.1 ▸ Rel2.mem_toList.1 hc
    · exact ih x y h

/-- What a step establishes for its own row, and all steps keep, holds for every row at the end. -/
theorem foldl_all {α σ : Type} {step : σ → α → σ} {P : α → σ → Prop}
    (own : ∀ s c, P c (step s c)) (keep : ∀ s c d, P c s → P c (step s d)) {l : List α} {s : σ}
    {c : α} (hc : c ∈ l) : P c (l.foldl step s) := by
  induction l generalizing s with
  | nil => cases hc
  | cons d l ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.foldlRecOn l step (own s c) fun s h d _ => keep s c d h
    · exact ih hc

/-- Keeping the least value seen for every key. -/
theorem fold?_least {r : Rel2} {n k : Nat} {val : Nat → Nat → Nat} {a t : Array Nat}
    (h : r.fold? n k (fun a x y => if val x y < rd a x then wr a x (val x y) else a) a = some t)
    {x y : Nat} (hr : r.Has x y) : rd t x ≤ val x y := by
  rw [(Rel2.fold?_some h).1]
  refine foldl_all (P := fun c a => rd a c.1 ≤ val c.1 c.2) ?_ ?_ (Rel2.mem_toList.2 hr)
  · intro a c; grind [rd_wr, rd_of_ge]
  · intro a c d h; grind [rd_wr]

/-- Marking the first column of every row that passes a test. -/
theorem fold?_mark {r : Rel2} {n k : Nat} {test : Nat → Nat → Bool} {t : Array Nat}
    (h : r.fold? n k (fun a x y => if test x y then wr a x 1 else a) (Array.replicate n 0) =
      some t) :
    t.size = n ∧ ∀ x y, r.Has x y → test x y = true → rd t x ≠ 0 := by
  have ⟨ht, hb⟩ := Rel2.fold?_some h
  have flip : t = r.toList.foldl (fun a c => if ¬ test c.1 c.2 = true then a else wr a c.1 1)
      (Array.replicate n 0) := by simp only [ht, ite_not]
  subst flip
  refine ⟨by rw [size_foldl_mark, Array.size_replicate], fun x y hr hy => ?_⟩
  refine (rd_foldl_mark _ _ _ _ _).2 (.inr ⟨by simpa using (hb x y hr).1, (x, y), ?_⟩)
  exact ⟨Rel2.mem_toList.2 hr, not_not_intro hy, rfl⟩

/-- Writing 0 for every listed index. -/
theorem rd_foldl_clear (l a : Array Nat) (i : Nat) :
    rd (l.foldl (fun a k => wr a k 0) a) i = if i ∈ l then 0 else rd a i := by
  simp only [← Array.foldl_toList, ← Array.mem_toList_iff]
  induction l.toList generalizing a with
  | nil => simp
  | cons k l ih => simp only [List.foldl_cons, ih, rd_wr, List.mem_cons]; grind [rd_of_ge]

/-- A path above another has a child, and a path below another has a parent. -/
theorem ends_of_ancestor {a m : Nat} (h : Spec.AncestorPath f a m) :
    (∃ c, f.child_path.Has c a) ∧ ∃ p, f.child_path.Has m p := by
  induction h with
  | base h => exact ⟨⟨_, h⟩, _, h⟩
  | step _ h ih => exact ⟨⟨_, h⟩, ih.2⟩

/-- `flags?` marks every path with a move error. -/
theorem flags?_some {fl : Array Nat} (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (hc : child.Is f.nPaths f.nPaths f.child_path.Has) (h : flags? f cfg child = some fl)
    {m q : Nat} (he : Spec.MoveError f m q) : rd fl m ≠ 0 := by
  simp only [flags?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨asg, hasg, lim, hlim, fl₀, hfl, rfl⟩ := h
  have ⟨hsize, hfl⟩ := fold?_mark hfl
  have ⟨_, _, hpq, ha⟩ := he
  obtain ⟨a, hup, ha⟩ := (Theory.accessed_iff_up f).1 ha
  -- a flag at `a` spreads to everything below it
  suffices h : rd fl₀ a ≠ 0 by
    obtain ⟨b, hb⟩ := ne_zero_iff_bit.1 h
    refine ne_zero_iff_bit.2 ⟨b, (Edges.flowBack_spec (ok := fun _ _ _ => True) hc hsize
      (by simp) m b).2 ?_⟩
    exact Theory.reach_mono (fun _ e => e ▸ hb)
      (fun _ _ _ h _ => ⟨trivial, ⟨h, trivial⟩, trivial⟩) ((Theory.up_iff_down f).1 hup)
  refine hfl a q ha ?_
  simp only [rd_foldl_clear, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq]
  by_cases hk : a ∈ child.src ∨ a ∈ child.dst
  · -- a parent or a child: both entries are 0
    have clear : ∀ t : Array Nat,
        (if a ∈ child.dst then 0 else if a ∈ child.src then 0 else rd t a) = 0 := by grind
    simp only [clear]
    omega
  -- otherwise `a = m`, and only the base facts of `m` matter
  rw [not_or] at hk
  simp only [if_neg hk.1, if_neg hk.2]
  have noParent : ∀ b, ¬ f.child_path.Has a b := by
    intro b h
    obtain ⟨i, hi, h, -⟩ := (hc.edge _ _).2 h
    exact hk.1 (mem_iff_rd.2 ⟨i, hi, h⟩)
  have noChild : ∀ b, ¬ f.child_path.Has b a := by
    intro b h
    obtain ⟨i, hi, -, h⟩ := (hc.edge _ _).2 h
    exact hk.2 (mem_iff_rd.2 ⟨i, hc.size ▸ hi, h⟩)
  obtain rfl : a = m := ((Theory.up_iff f).1 hup).resolve_right fun h =>
    have ⟨⟨b, h⟩, _⟩ := ends_of_ancestor h
    noChild b h
  have moved : ∀ r, Spec.PathMovedAt f a r →
      rd lim a ≤ (if r + 1 < rd asg a then f.nPoints else r) ∧ r < f.nPoints := by
    intro r hr
    obtain ⟨b, hb, hrow⟩ := (Theory.moved_iff_up f).1 hr
    obtain rfl : b = a := ((Theory.up_iff f).1 hb).resolve_right fun h =>
      have ⟨_, ⟨b, h⟩⟩ := ends_of_ancestor h
      noParent b h
    exact ⟨fold?_least hlim hrow, ((Rel2.fold?_some hlim).2 _ _ hrow).2⟩
  obtain ⟨r, -, hr⟩ := Theory.moveError_need f he
  refine ⟨by have := moved r hr; split at this <;> omega, ?_⟩
  rintro ⟨⟨hs, hsq⟩, hql⟩
  refine not_moveError_of_line (a := rd asg a - 1)
    (fun p r h₁ h₂ => line_of_heads hcfg (hcfg.bound _ _ hpq).2 h₁ h₂) (by omega) (by omega)
    (.base (fold?_write hasg _ _ (by omega))) (fun r hsr _ hr => ?_) he
  have := moved r hr
  split at this <;> omega

/-! ## Failure -/

/-- The row a failed reader complains about does not exist if all ids are in range. -/
theorem no_bad_row {r : Rel2} {n k : Nat} (h : ∃ x y, r.Has x y ∧ ¬ (x < n ∧ y < k))
    (hr : ∀ x y, r.Has x y → x < n ∧ y < k) : False :=
  have ⟨x, y, hxy, hn⟩ := h
  hn (hr x y hxy)

theorem chunk?_none {lo hi : Nat} (h : chunk? f cfg child items lo hi out = none) : ¬ f.WF := by
  intro wf
  rcases bind_none h with h | ⟨asg, h⟩
  · exact no_bad_row (Rel2.scatter?_none h) wf.path_assigned_at_base
  rcases bind_none h with h | ⟨x, h⟩
  · exact no_bad_row (Rel2.scatter?_none h) wf.path_moved_at_base
  rcases bind_none h with h | ⟨acc, h⟩
  · exact no_bad_row (Rel2.scatter?_none h) wf.path_accessed_at_base
  cases h

theorem chunks?_none {lo : Nat} (h : chunks? f cfg child items lo out = none) : ¬ f.WF := by
  fun_induction chunks? f cfg child items lo out with
  | case1 lo out hlt ih =>
    rcases bind_none h with h | ⟨out₁, h⟩
    · exact chunk?_none h
    · exact ih out₁ h
  | case2 lo out hlt => cases h

theorem flags?_none (h : flags? f cfg child = none) : ¬ f.WF := by
  intro wf
  rcases bind_none h with h | ⟨asg, h⟩
  · exact no_bad_row (Rel2.fold?_none h) wf.path_assigned_at_base
  rcases bind_none h with h | ⟨lim, h⟩
  · exact no_bad_row (Rel2.fold?_none h) wf.path_moved_at_base
  rcases bind_none h with h | ⟨fl, h⟩
  · exact no_bad_row (Rel2.fold?_none h) wf.path_accessed_at_base
  cases h

end

/-! ## Contracts -/

variable {f : Facts} {cfg : Edges} {out : Array (Nat × Nat)}

theorem errors?_some (hcfg : cfg.Is f.nPoints f.nPoints f.cfg_edge.Has)
    (h : errors? f cfg = some out) (m p : Nat) : (m, p) ∈ out ↔ Spec.MoveError f m p := by
  simp only [errors?, pure_bind] at h
  split at h
  · next hempty =>
    cases h
    refine ⟨fun h => by simp at h, fun he => ?_⟩
    have ⟨_, _, _, ha⟩ := he
    obtain ⟨a, -, ha⟩ := (Theory.accessed_iff_up f).1 ha
    obtain ⟨r, -, hr⟩ := Theory.moveError_need f he
    obtain ⟨b, -, hr⟩ := (Theory.moved_iff_up f).1 hr
    rcases Bool.or_eq_true_iff.1 hempty with h | h
    · exact absurd ha (Rel2.isEmpty_iff.1 h _ _)
    · exact absurd hr (Rel2.isEmpty_iff.1 h _ _)
  · obtain ⟨child, hc, h⟩ := Option.bind_eq_some_iff.1 h
    have hc := Rel2.edges?_some hc
    split at h
    · next hW =>
      have ⟨hacc, hout⟩ := chunk?_some hcfg hc h
      simp only [hout, Array.not_mem_empty, false_or]
      refine and_iff_right_of_imp fun ⟨_, _, _, ha⟩ => ?_
      have hm : m < f.nPaths := by
        obtain ⟨a, hup, hrow⟩ := (Theory.accessed_iff_up f).1 ha
        rcases (Theory.up_iff f).1 hup with rfl | hup
        · exact hacc a p hrow
        · obtain ⟨-, b, hb⟩ := ends_of_ancestor hup
          exact (hc.bound m b hb).1
      exact ⟨m, Nat.lt_of_lt_of_le hm hW, by omega, by
        rw [Nat.zero_add, rd_eq_getElem (by rwa [Array.size_range]), Array.getElem_range]⟩
    · obtain ⟨fl, hfl, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [chunks?_some hcfg hc h, Array.not_mem_empty, false_or]
      refine and_iff_right_of_imp fun he => ?_
      obtain ⟨i, hi, h⟩ := mem_iff_rd.1 (mem_support.2 (flags?_some hcfg hc hfl he))
      exact ⟨i, Nat.zero_le i, hi, h⟩

theorem errors?_none (h : errors? f cfg = none) : ¬ f.WF := by
  intro wf
  simp only [errors?, pure_bind] at h
  split at h
  · cases h
  rcases bind_none h with h | ⟨child, h⟩
  · exact no_bad_row (Rel2.edges?_none h) wf.child_path
  split at h
  · exact chunk?_none h wf
  rcases bind_none h with h | ⟨fl, h⟩
  · exact flags?_none h wf
  · exact chunks?_none h wf

end VP.Moves
