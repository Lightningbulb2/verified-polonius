/-
# The exact flow-sensitive solver

Computes a small relation `Flow a b p` ("row `a` contains column `b` at point `p`") that
is transitively closed at every point and persists along control-flow edges under
conditions. Stated abstractly; the exact stage instantiates it with the Polonius subset relation
(rows and columns = slots of origins) plus one extra row per loan.
-/
import VP.Word

namespace VP

/-- The relation to compute, as a least fixpoint. -/
inductive Flow (init : Nat → Nat → Nat → Prop) (edge : Nat → Nat → Prop)
    (keep : Nat → Nat → Nat → Prop) (live : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | init {a b p} : init a b p → Flow init edge keep live a b p
  | trans {a b c p} : Flow init edge keep live a b p → Flow init edge keep live b c p →
      Flow init edge keep live a c p
  | step {a b p q} : Flow init edge keep live a b p → edge p q → keep a p q → live b q →
      Flow init edge keep live a b q

/-- A table for `n` points and `r` rows per point has parts of `n * r` entries, one after the
other. The entry for point `p` and row `a` in part `i` holds the columns `i * W + j`, `j < W`, as a
word: this says that row `a` at `p` has column `b`. -/
def Cell (n r : Nat) (T : Array Nat) (p a b : Nat) : Prop :=
  (rd T (b / W * (n * r) + (p * r + a))).testBit (b % W) = true

namespace Solve

/-! ## Code -/

/-- `f (n - 1)`, .., `f 1`, `f 0`, one after the other: a loop over the parts of a table. -/
@[specialize] def parts {σ : Type} (f : Nat → σ → σ) : Nat → σ → σ
  | 0, s => s
  | i + 1, s => parts f i (f i s)

/-- For rows `a < n`: or row `src + a`, cut down to the columns `lv`, into row `dst + a`. -/
@[specialize] def pullRows (keep : Nat → Bool) (lv src dst : Nat) : Nat → Array Nat → Array Nat
  | 0, T => T
  | a + 1, T =>
    let v := rd T (src + a) &&& lv
    if v != 0 && keep a then pullRows keep lv src dst a (orAt T (dst + a) v)
    else pullRows keep lv src dst a T

/-- Or `v` into every row `o + a`, `a < n`, for which row `t + a` contains column `b`. -/
def absorb (t b o v : Nat) : Nat → Array Nat → Array Nat
  | 0, T => T
  | a + 1, T =>
    if bitAt (rd T (t + a)) b then absorb t b o v a (orAt T (o + a) v) else absorb t b o v a T

/-- Add the columns `D` of part `i` to row `a` of the point whose rows start at `o`. To keep the
rows closed, whatever contains `a` also gets them, together with all that they contain. -/
def addRow (N o r k w i a D : Nat) (T : Array Nat) : Array Nat :=
  parts (fun j T =>
    let v := foldBits (fun acc e => acc ||| rd T e) (j * N + o + i * W) D (if j = i then D else 0)
    if v = 0 then T
    else
      let T := if a < k then absorb (a / W * N + o) (a % W) (j * N + o) v r T else T
      orAt T (j * N + o + a) v) w T

/-- Add the columns `new T a` of part `i` to every row `a < n`. -/
@[specialize] def addRows (new : Array Nat → Nat → Nat) (N o r k w i : Nat) :
    Nat → Array Nat → Array Nat
  | 0, T => T
  | a + 1, T =>
    let D := andNot (new T a) (rd T (i * N + o + a))
    if D = 0 then addRows new N o r k w i a T
    else addRows new N o r k w i a (addRow N o r k w i a D T)

/-- Are the rows `o + a`, `a < n`, all empty? -/
def empty (T : Array Nat) (o : Nat) : Nat → Bool
  | 0 => true
  | a + 1 => if rd T (o + a) = 0 then empty T o a else false

/-- Sum of the rows `o + a`, `a < n`. Rows only grow, so an equal sum means "no change". -/
def sumRows (T : Array Nat) (o : Nat) : Nat → Nat → Nat
  | 0, s => s
  | a + 1, s => sumRows T o a (s + rd T (o + a))

/-- Bring point `q` up to date. The rows of a point are always closed, so the first rows that come
in can be copied. -/
@[inline] def visit (preds : Adj) (nP r k w : Nat) (live init : Array Nat)
    (keep : Nat → Nat → Nat → Bool) (q : Nat) (T : Array Nat) : Array Nat :=
  let N := nP * r
  let o := q * r
  let T := preds.toIndex.fold q (fun T e =>
    let p := rd preds.val e
    if parts (fun i b => b && empty T (i * N + o) r) w true then
      parts (fun i T => pullRows (fun a => keep a p q) (rd live (i * nP + q)) (i * N + p * r)
        (i * N + o) r T) w T
    else
      parts (fun i T =>
        let lv := rd live (i * nP + q)
        let src := i * N + p * r
        addRows (fun T a =>
          let v := rd T (src + a) &&& lv
          if v != 0 && keep a p q then v else 0) N o r k w i r T) w T) T
  parts (fun i T => addRows (fun _ a => rd init (i * N + o + a)) N o r k w i r T) w T

/-- The sum of all rows at `q`. -/
@[inline] def sumAt (nP r w : Nat) (T : Array Nat) (q : Nat) : Nat :=
  parts (fun i s => sumRows T (i * (nP * r) + q * r) r s) w 0

/-- Visit those of the points `q, q + 1, ..` (`n` of them) that are marked in `d`. When a point
changes, its successors are marked; `c` records whether anything changed. -/
@[specialize] def pass (preds succs : Adj) (nP r k w : Nat) (live init : Array Nat)
    (keep : Nat → Nat → Nat → Bool) :
    Nat → Nat → Bool → Array Nat → Array Nat → Array Nat × Array Nat × Bool
  | 0, _, c, d, T => (d, T, c)
  | n + 1, q, c, d, T =>
    if rd d q = 0 then pass preds succs nP r k w live init keep n (q + 1) c d T
    else
      let d := wr d q 0
      let s := sumAt nP r w T q
      let T := visit preds nP r k w live init keep q T
      if sumAt nP r w T q = s then pass preds succs nP r k w live init keep n (q + 1) c d T
      else pass preds succs nP r k w live init keep n (q + 1) true (succs.mark q 1 d) T

/-- Passes until nothing changes. -/
@[specialize] def loop (preds succs : Adj) (nP r k w : Nat) (live init : Array Nat)
    (keep : Nat → Nat → Nat → Bool) : Nat → Array Nat → Array Nat → Array Nat
  | 0, _, T => T
  | n + 1, d, T =>
    match pass preds succs nP r k w live init keep nP 0 false d T with
    | (d, T, c) => if c then loop preds succs nP r k w live init keep n d T else T

end Solve

/-- There are `nP` points, `r` rows per point, and columns `< k <= r`. The initial rows `init` and
the result are tables (`Cell`) of `w` parts. `live` has parts of `nP` entries: the columns that are
live at each point. `keep a p q`: may row `a` flow along the edge `p -> q`? -/
@[specialize] def solve (preds succs : Adj) (nP r k w : Nat) (live init : Array Nat)
    (keep : Nat → Nat → Nat → Bool) : Array Nat :=
  Solve.loop preds succs nP r k w live init keep (nP * (w * (r * 2 ^ W)) + 1) (Array.replicate nP 1)
    (Array.replicate (w * (nP * r)) 0)

/-- Cut entries of any size into words: bit `j` of entry `e` of part `i` is bit `i * W + j` of
`x[e]`. -/
def split (w : Nat) (x : Array Nat) : Array Nat :=
  if w ≤ 1 then x else Array.ofFn (n := w * x.size) fun e =>
    let v := rd x (e.val % x.size)
    if v = 0 then 0 else (v >>> (e.val / x.size * W)) % 2 ^ W

namespace Solve

/-! ## Proof

A table is read as a relation: row `a` at point `p` contains column `b` (`Input.Has`).

* Rows are only added to, and only what `Flow` asks for, and the rows of a point are always closed
  (`Good`, `Good.add`). A visit leaves its point up to date (`Done`, `visit_spec`).
* In a pass every unmarked point is up to date (`Mid`): the rows of a point change only when it is
  visited, and then the points that read them are marked.
* A pass that changes nothing leaves no mark, so all points are up to date and the table is closed
  under the rules of `Flow` (`Good.complete`). Any other pass increases the sum of all rows, which
  is at most `nP * (w * (r * 2 ^ W))`, so `solve` never runs out of passes (`loop_spec`). -/

/-- The arguments of `solve`, with what `solve_spec` assumes about them. -/
structure Input where
  preds : Adj
  succs : Adj
  nP : Nat
  r : Nat
  k : Nat
  w : Nat
  live : Array Nat
  init : Array Nat
  keep : Nat → Nat → Nat → Bool
  k_le : k ≤ r
  k_le_w : k ≤ w * W
  live_word : ∀ e j, (rd live e).testBit j = true → j < W
  init_word : ∀ e j, (rd init e).testBit j = true → j < W
  col_lt : ∀ p a b, p < nP → a < r → Cell nP r init p a b → b < k
  pred_lt : ∀ q p, p ∈ preds.list q → p < nP
  mem_succs : ∀ q p, p ∈ preds.list q → q ∈ succs.list p

variable {P : Input}

/-- Row `a` at point `p` of the table `T` contains column `b`. -/
def Input.Has (P : Input) (T : Array Nat) (p a b : Nat) : Prop :=
  p < P.nP ∧ a < P.r ∧ Cell P.nP P.r T p a b

/-- Column `b` is live at `q`. -/
def Input.Live (P : Input) (b q : Nat) : Prop :=
  (rd P.live (b / W * P.nP + q)).testBit (b % W) = true

/-- The relation to compute. -/
abbrev Input.F (P : Input) : Nat → Nat → Nat → Prop :=
  Flow (fun a b p => P.Has P.init p a b) (fun p q => q < P.nP ∧ p ∈ P.preds.list q)
    (P.keep · · · = true) P.Live

theorem Input.F.lt {a b p : Nat} (h : P.F a b p) : a < P.r ∧ b < P.k ∧ p < P.nP := by
  induction h with
  | init h => exact ⟨h.2.1, P.col_lt _ _ _ h.1 h.2.1 h.2.2, h.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | step _ he _ _ ih => exact ⟨ih.1, ih.2.1, he.1⟩

/-- The columns of part `i`. -/
theorem column {i j : Nat} (hj : j < W) : (i * W + j) / W = i ∧ (i * W + j) % W = j := by
  simp only [W] at *; omega

/-! ### Single entries -/

/-- The table has the right size, and its entries are words. -/
structure Fits (P : Input) (T : Array Nat) : Prop where
  size : T.size = P.w * (P.nP * P.r)
  word : ∀ {e j}, (rd T e).testBit j = true → j < W

theorem Fits.orAt {T : Array Nat} (h : Fits P T) {v : Nat} (hv : ∀ j, v.testBit j = true → j < W)
    (e : Nat) : Fits P (orAt T e v) where
  size := by rw [size_orAt, h.size]
  word := by
    intro e' j
    rw [rd_orAt]
    split
    · rw [Nat.testBit_or, Bool.or_eq_true]
      exact fun hj => hj.elim h.word (hv j)
    · exact h.word

/-- Reading the entry for part `i`, point `p`, row `a`. -/
theorem has_iff {T : Array Nat} {i p a b e : Nat} (hp : p < P.nP) (ha : a < P.r) (hb : b / W = i)
    (he : e = i * (P.nP * P.r) + p * P.r + a) :
    P.Has T p a b ↔ (rd T e).testBit (b % W) = true := by
  subst he hb
  simp only [Input.Has, Cell, hp, ha, true_and, Nat.add_assoc]

/-- Or-ing `v` into the entry for part `i`, point `q`, row `m`. -/
theorem has_orAt {T : Array Nat} (hT : Fits P T) {i q m v e : Nat} (hi : i < P.w) (hq : q < P.nP)
    (hm : m < P.r) (he : e = i * (P.nP * P.r) + q * P.r + m) {p a b : Nat} :
    P.Has (orAt T e v) p a b ↔
      P.Has T p a b ∨ (p = q ∧ a = m ∧ b / W = i ∧ v.testBit (b % W) = true) := by
  have hlt := row_lt hq hm
  rw [Nat.add_assoc] at he
  have hsize : e < T.size := by rw [hT.size, he]; exact row_lt hi hlt
  unfold Input.Has Cell
  rw [rd_orAt]
  by_cases h : p < P.nP ∧ a < P.r
  · have : e = b / W * (P.nP * P.r) + (p * P.r + a) ↔ i = b / W ∧ q = p ∧ m = a := by
      rw [he, row_inj hlt (row_lt h.1 h.2), row_inj hm h.2]
    split
    · rw [Nat.testBit_or, Bool.or_eq_true]; grind
    · grind
  · grind

/-! ### Loops -/

/-- `Q i s`: `s` is what the loop has when the parts from `i` on are done. -/
theorem parts_ind {σ : Type} {f : Nat → σ → σ} {Q : Nat → σ → Prop} {n : Nat} {s : σ} (h : Q n s)
    (turn : ∀ i s, i < n → Q (i + 1) s → Q i (f i s)) : Q 0 (parts f n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (turn n s (Nat.lt_succ_self _) h) fun i s hi => turn i s (by omega)

/-- `pullRows` for part `i` and the edge `p -> q`. -/
theorem has_pullRows {i p q lv src dst : Nat} (hi : i < P.w) (hp : p < P.nP) (hq : q < P.nP)
    (hs : src = i * (P.nP * P.r) + p * P.r) (hd : dst = i * (P.nP * P.r) + q * P.r) {n : Nat}
    (hn : n ≤ P.r) {T : Array Nat} (hT : Fits P T) :
    let T' := pullRows (P.keep · p q) lv src dst n T
    Fits P T' ∧ ∀ p' a b, P.Has T' p' a b ↔ P.Has T p' a b ∨ (p' = q ∧ b / W = i ∧ a < n ∧
      P.keep a p q = true ∧ lv.testBit (b % W) = true ∧ P.Has T p a b) := by
  induction n generalizing T with
  | zero => exact ⟨hT, by simp [pullRows]⟩
  | succ m ih =>
    have hbit (b) (hb : b / W = i) :=
      has_iff (T := T) (e := src + m) hp hn hb (by rw [hs])
    have hv : ∀ j, (rd T (src + m) &&& lv).testBit j = true → j < W := fun j hj => by
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact hT.word hj.1
    simp only [pullRows]
    split
    · next h =>
      rw [Bool.and_eq_true] at h
      have key := fun {p' a b : Nat} => has_orAt (p := p') (a := a) (b := b)
        (v := rd T (src + m) &&& lv) hT hi hq hn (e := dst + m) (by rw [hd])
      have ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hn) (hT.orAt hv (dst + m))
      refine ⟨h₁, fun p' a b => ?_⟩
      rw [h₂, key, key, Nat.testBit_and, Bool.and_eq_true]
      grind
    · next h =>
      have ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hn) hT
      refine ⟨h₁, fun p' a b => ?_⟩
      rw [h₂]
      have : b / W = i → P.keep m p q = true → lv.testBit (b % W) = true → ¬ P.Has T p m b := by
        intro hb hk hl hh
        refine h (Bool.and_eq_true .. ▸ ⟨?_, hk⟩)
        rw [bne_iff_ne]
        exact ne_zero_iff_bit.2 ⟨b % W, by simp [(hbit b hb).1 hh, hl]⟩
      grind

/-- `absorb` for pivot `m` and part `j` at `q`. -/
theorem has_absorb {q m j v t o : Nat} (hj : j < P.w) (hq : q < P.nP)
    (ht : t = m / W * (P.nP * P.r) + q * P.r) (ho : o = j * (P.nP * P.r) + q * P.r)
    (hv : ∀ j, v.testBit j = true → j < W) {n : Nat} (hn : n ≤ P.r) {T : Array Nat}
    (hT : Fits P T) :
    let T' := absorb t (m % W) o v n T
    Fits P T' ∧ ∀ p a b, P.Has T' p a b ↔ P.Has T p a b ∨ (p = q ∧ b / W = j ∧ a < n ∧
      P.Has T q a m ∧ v.testBit (b % W) = true) := by
  induction n generalizing T with
  | zero => exact ⟨hT, by simp [absorb]⟩
  | succ a₀ ih =>
    have hbit := has_iff (T := T) (e := t + a₀) (b := m) hq hn rfl (by rw [ht])
    simp only [absorb, bitAt_eq]
    split
    · next h =>
      have key := fun {p a b : Nat} => has_orAt (p := p) (a := a) (b := b) (v := v) hT hj hq hn
        (e := o + a₀) (by rw [ho])
      have ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hn) (hT.orAt hv (o + a₀))
      refine ⟨h₁, fun p a b => ?_⟩
      rw [h₂, key, key]
      grind
    · have ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hn) hT
      refine ⟨h₁, fun p a b => ?_⟩
      rw [h₂]
      grind

/-! ### Adding to a row -/

/-- What row `m` at `q` gets from the columns `D`: these, and all that they contain. -/
def Gets (P : Input) (T : Array Nat) (q : Nat) (D : Nat → Prop) (b : Nat) : Prop :=
  D b ∨ ∃ c, D c ∧ P.Has T q c b

/-- `addRow` gives them to every row that contains `m`, too. -/
theorem has_addRow {q i m D : Nat} (hi : i < P.w) (hq : q < P.nP) (hm : m < P.r) {T : Array Nat}
    (hT : Fits P T) (hk : ∀ {a b}, P.Has T q a b → b < P.k)
    (hD : ∀ j, D.testBit j = true → j < W ∧ i * W + j < P.k) :
    let T' := addRow (P.nP * P.r) (q * P.r) P.r P.k P.w i m D T
    Fits P T' ∧ ∀ p a b, P.Has T' p a b ↔ P.Has T p a b ∨ (p = q ∧ (a = m ∨ P.Has T q a m) ∧
      Gets P T q (fun b => b / W = i ∧ D.testBit (b % W) = true) b) := by
  generalize hG : Gets P T q (fun b => b / W = i ∧ D.testBit (b % W) = true) = G
  have hGk : ∀ {b}, G b → b < P.k := by
    rintro b h
    subst hG
    rcases h with ⟨rfl, h⟩ | ⟨c, _, h⟩
    · have := (hD _ h).2
      rwa [Nat.div_add_mod'] at this
    · exact hk h
  have hlt : ∀ {b}, G b → b / W < P.w := fun h =>
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (hGk h) (Nat.mul_comm .. ▸ P.k_le_w))
  intro T'
  -- when the parts from `j` on are done
  let Q (j : Nat) (T' : Array Nat) : Prop := Fits P T' ∧ ∀ p a b, P.Has T' p a b ↔ P.Has T p a b ∨
    (p = q ∧ j ≤ b / W ∧ (a = m ∨ P.Has T q a m) ∧ G b)
  suffices h : Q 0 T' by simpa only [Q, Nat.zero_le, true_and] using h
  refine parts_ind (Q := Q)
    ⟨hT, fun p a b => (or_iff_left fun h => absurd (hlt h.2.2.2) (Nat.not_lt.2 h.2.1)).symm⟩
    fun j T₁ hj ⟨hT₁, h⟩ => ?_
  -- the word to add
  generalize hv : foldBits (fun acc e => acc ||| rd T₁ e)
    (j * (P.nP * P.r) + q * P.r + i * W) D (if j = i then D else 0) = v
  have hvbit : ∀ {b}, b / W = j → (v.testBit (b % W) = true ↔ G b) := by
    intro b hb
    rw [← hv, foldBits_eq, testBit_foldl_or _ fun e => rd T₁ e, ← hG]
    refine or_congr ?_ ⟨?_, ?_⟩
    · split <;> grind
    · rintro ⟨_, he, hc⟩
      obtain ⟨c, rfl, hd⟩ := mem_bitsFrom.1 he
      have hc := (has_iff hq (Nat.lt_of_lt_of_le (hD c hd).2 P.k_le) hb
        (Nat.add_assoc _ _ _)).2 hc
      have := column (i := i) (hD c hd).1
      exact ⟨i * W + c, ⟨this.1, by rwa [this.2]⟩, ((h ..).1 hc).resolve_right (by omega)⟩
    · rintro ⟨c, ⟨rfl, hd⟩, hc⟩
      refine ⟨_, mem_bitsFrom.2 ⟨c % W, rfl, hd⟩, ?_⟩
      exact (has_iff hq hc.2.1 hb (by rw [Nat.add_assoc _ _ (c % W), Nat.div_add_mod'])).1
        ((h ..).2 (.inl hc))
  have hvw : ∀ e, v.testBit e = true → e < W := by
    intro e
    rw [← hv, foldBits_eq, testBit_foldl_or _ fun e => rd T₁ e]
    rintro (h | ⟨_, _, h⟩)
    · split at h
      · exact (hD e h).1
      · simp at h
    · exact hT₁.word h
  dsimp only
  split
  · next h0 =>
    refine ⟨hT₁, fun p a b => ?_⟩
    have : b / W = j → ¬ G b := fun hb hg => by simpa [h0] using (hvbit hb).2 hg
    rw [h]
    grind
  · -- first the rows that contain `m`, then row `m` itself
    have ⟨h₁, h₂⟩ : Fits P (if m < P.k then absorb (m / W * (P.nP * P.r) + q * P.r) (m % W)
          (j * (P.nP * P.r) + q * P.r) v P.r T₁ else T₁) ∧ ∀ p a b,
        P.Has (if m < P.k then absorb (m / W * (P.nP * P.r) + q * P.r) (m % W)
          (j * (P.nP * P.r) + q * P.r) v P.r T₁ else T₁) p a b ↔
          P.Has T₁ p a b ∨ (p = q ∧ b / W = j ∧ P.Has T₁ q a m ∧ v.testBit (b % W) = true) := by
      split
      · have ⟨h₁, h₂⟩ := has_absorb (m := m) hj hq rfl rfl hvw (Nat.le_refl _) hT₁
        exact ⟨h₁, fun p a b => by rw [h₂]; grind [Input.Has]⟩
      · refine ⟨hT₁, fun p a b => (or_iff_left fun hh => ?_).symm⟩
        rcases (h ..).1 hh.2.2.1 with hh | hh
        · exact absurd (hk hh) ‹_›
        · exact absurd (hGk hh.2.2.2) ‹_›
    refine ⟨h₁.orAt hvw _, fun p a b => ?_⟩
    rw [has_orAt h₁ hj hq hm rfl, h₂, h, h]
    have := @hvbit b
    grind

/-- The table fits, everything in it belongs there, and the rows of every point are closed. -/
structure Good (P : Input) (T : Array Nat) : Prop where
  fits : Fits P T
  sound : ∀ {p a b}, P.Has T p a b → P.F a b p
  closed : ∀ {p a b c}, P.Has T p a b → P.Has T p b c → P.Has T p a c

/-- `T'` is good, and it is `T` with more columns in the rows at `q`. -/
structure Upd (P : Input) (q : Nat) (T T' : Array Nat) : Prop where
  good : Good P T'
  le : ∀ {p a b}, P.Has T p a b → P.Has T' p a b
  other : ∀ {p a b}, p ≠ q → P.Has T' p a b → P.Has T p a b

theorem Upd.refl {q : Nat} {T : Array Nat} (g : Good P T) : Upd P q T T := ⟨g, id, fun _ => id⟩

theorem Upd.trans {q : Nat} {T T' T'' : Array Nat} (h : Upd P q T T') (h' : Upd P q T' T'') :
    Upd P q T T'' :=
  ⟨h'.good, fun x => h'.le (h.le x), fun hp x => h.other hp (h'.other hp x)⟩

/-- Columns that belong into row `m` may be added to it: the rows stay closed. A chain that uses
the new entries once or twice has a short cut. -/
theorem Good.add {q m : Nat} {D : Nat → Prop} {T T' : Array Nat} (g : Good P T) (hT : Fits P T')
    (hD : ∀ b, D b → P.F m b q)
    (h : ∀ p a b, P.Has T' p a b ↔ P.Has T p a b ∨
      (p = q ∧ (a = m ∨ P.Has T q a m) ∧ Gets P T q D b)) : Upd P q T T' where
  good := {
    fits := hT
    sound := by
      intro p a b hh
      rcases (h ..).1 hh with hh | ⟨rfl, ha, hb⟩
      · exact g.sound hh
      · have hb : P.F m b p := hb.elim (hD b) fun ⟨c, hc, hcb⟩ => .trans (hD c hc) (g.sound hcb)
        rcases ha with rfl | ha
        · exact hb
        · exact .trans (g.sound ha) hb
    closed := by
      intro p a b c h₁ h₂
      rw [h] at h₁ h₂ ⊢
      rcases h₁ with h₁ | ⟨rfl, ha, hb⟩ <;> rcases h₂ with h₂ | ⟨h₂, hb', hc⟩
      · exact .inl (g.closed h₁ h₂)
      · subst h₂
        exact .inr ⟨rfl, .inr (hb'.elim (· ▸ h₁) (g.closed h₁)), hc⟩
      · refine .inr ⟨rfl, ha, .inr ?_⟩
        rcases hb with hb | ⟨d, hd, hdb⟩
        · exact ⟨b, hb, h₂⟩
        · exact ⟨d, hd, g.closed hdb h₂⟩
      · exact .inr ⟨rfl, ha, hc⟩ }
  le hh := (h ..).2 (.inl hh)
  other hp hh := ((h ..).1 hh).resolve_right fun x => hp x.1

/-- `addRows` for a table `new` that has only columns that belong there (`snd`) and has all of `S`
(`all`), whatever has been added to the rows at `q` so far. -/
theorem addRows_spec {q i : Nat} (hi : i < P.w) (hq : q < P.nP) {new : Array Nat → Nat → Nat}
    {S : Nat → Nat → Prop} {n : Nat} (hn : n ≤ P.r) {T : Array Nat} (g : Good P T)
    (snd : ∀ T', Upd P q T T' → ∀ a j, a < P.r → (new T' a).testBit j = true →
      j < W ∧ P.F a (i * W + j) q)
    (all : ∀ T', Upd P q T T' → ∀ a b, b / W = i → S a b → (new T' a).testBit (b % W) = true) :
    let T' := addRows new (P.nP * P.r) (q * P.r) P.r P.k P.w i n T
    Upd P q T T' ∧ ∀ a b, a < n → b / W = i → S a b → P.Has T' q a b := by
  induction n generalizing T with
  | zero => exact ⟨.refl g, by simp⟩
  | succ m ih =>
    simp only [addRows]
    generalize hD : andNot (new T m) (rd T (i * (P.nP * P.r) + q * P.r + m)) = D
    -- one row, then the others
    suffices h : ∃ u : Upd P q T (if D = 0 then T else
        addRow (P.nP * P.r) (q * P.r) P.r P.k P.w i m D T), ∀ b, b / W = i → S m b →
          P.Has (if D = 0 then T else addRow (P.nP * P.r) (q * P.r) P.r P.k P.w i m D T) q m b by
      obtain ⟨u, h⟩ := h
      have := ih (Nat.le_of_succ_le hn) u.good (fun T' u' => snd T' (u.trans u'))
        fun T' u' => all T' (u.trans u')
      have := And.intro (u.trans this.1) fun a b (ha : a < m + 1) hb hs =>
        (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (this.2 a b · hb hs) fun e =>
          this.1.le (e ▸ h b hb (e ▸ hs))
      split at this <;> rename_i h0 <;> simpa only [h0, if_true, if_false] using this
    have hbit : ∀ {b}, b / W = i → S m b → P.Has T q m b ∨ D.testBit (b % W) = true := by
      intro b hb hs
      rw [← hD, testBit_andNot, has_iff hq hn hb rfl]
      have := all T (.refl g) m b hb hs
      grind
    split
    · next h0 =>
      exact ⟨.refl g, fun b hb hs => (hbit hb hs).resolve_right (by simp [h0])⟩
    · have hDb : ∀ j, D.testBit j = true → j < W ∧ P.F m (i * W + j) q := fun j hj => by
        rw [← hD, testBit_andNot, Bool.and_eq_true] at hj
        exact snd T (.refl g) m j hn hj.1
      have ⟨h₁, h₂⟩ := has_addRow hi hq hn g.fits (fun h => (g.sound h).lt.2.1)
        fun j hj => ⟨(hDb j hj).1, (hDb j hj).2.lt.2.1⟩
      refine ⟨g.add h₁ (fun b hb => ?_) h₂, fun b hb hs => ?_⟩
      · have := (hDb _ hb.2).2
        rwa [← hb.1, Nat.div_add_mod'] at this
      · exact (h₂ ..).2 ((hbit hb hs).imp_right fun h => ⟨rfl, .inl rfl, .inl ⟨hb, h⟩⟩)

/-! ### One visit -/

/-- Everything that flows from `p` to `q` has arrived. -/
def Pulled (P : Input) (T : Array Nat) (p q : Nat) : Prop :=
  ∀ a b, P.keep a p q = true → P.Live b q → P.Has T p a b → P.Has T q a b

/-- Point `q` is up to date: applying the rules once more adds nothing to its rows. -/
structure Done (P : Input) (T : Array Nat) (q : Nat) : Prop where
  init : ∀ a b, P.Has P.init q a b → P.Has T q a b
  pulled : ∀ p, p ∈ P.preds.list q → Pulled P T p q

/-- More columns at `q` do no harm, not even if `q` is its own predecessor. -/
theorem Pulled.upd {p q : Nat} {T T' : Array Nat} (h : Pulled P T p q) (u : Upd P q T T') :
    Pulled P T' p q := by
  intro a b hk hl hb
  by_cases e : p = q
  · exact e ▸ hb
  · exact u.le (h a b hk hl (u.other e hb))

/-- `addRows` for all parts. -/
theorem addParts_spec {q : Nat} (hq : q < P.nP) {new : Nat → Array Nat → Nat → Nat}
    {S : Nat → Nat → Prop} (hS : ∀ {a b}, S a b → a < P.r ∧ b < P.k) {T : Array Nat} (g : Good P T)
    (snd : ∀ i T', i < P.w → Upd P q T T' → ∀ a j, a < P.r → (new i T' a).testBit j = true →
      j < W ∧ P.F a (i * W + j) q)
    (all : ∀ i T', i < P.w → Upd P q T T' → ∀ a b, b / W = i → S a b →
      (new i T' a).testBit (b % W) = true) :
    let T' := parts (fun i T => addRows (new i) (P.nP * P.r) (q * P.r) P.r P.k P.w i P.r T) P.w T
    Upd P q T T' ∧ ∀ a b, S a b → P.Has T' q a b := by
  intro T'
  let Q (j : Nat) (T' : Array Nat) : Prop :=
    Upd P q T T' ∧ ∀ a b, j ≤ b / W → S a b → P.Has T' q a b
  suffices h : Q 0 T' by simpa only [Q, Nat.zero_le, true_implies] using h
  refine parts_ind (Q := Q) ⟨.refl g, fun a b hb hs => ?_⟩ fun i T₁ hi ⟨u, h⟩ => ?_
  · have := Nat.lt_of_lt_of_le (hS hs).2 P.k_le_w
    exact absurd (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ this)) (Nat.not_lt.2 hb)
  · have := addRows_spec hi hq (Nat.le_refl _) u.good (S := S) (new := new i)
      (fun T' u' => snd i T' hi (u.trans u')) fun T' u' => all i T' hi (u.trans u')
    refine ⟨u.trans this.1, fun a b hb hs => ?_⟩
    rcases Nat.lt_or_eq_of_le hb with hb | hb
    · exact this.1.le (h a b hb hs)
    · exact this.2 a b (hS hs).1 hb.symm hs

/-- If the rows at `q` are empty, a copy of what comes from `p` is closed. -/
theorem copy_spec {p q : Nat} (hq : q < P.nP) (hp : p ∈ P.preds.list q) {T : Array Nat}
    (g : Good P T) (h0 : ∀ a b, ¬ P.Has T q a b) :
    let T' := parts (fun i T => pullRows (fun a => P.keep a p q) (rd P.live (i * P.nP + q))
      (i * (P.nP * P.r) + p * P.r) (i * (P.nP * P.r) + q * P.r) P.r T) P.w T
    Upd P q T T' ∧ Pulled P T' p q := by
  intro T'
  let Q (j : Nat) (T' : Array Nat) : Prop := Fits P T' ∧ ∀ p' a b, P.Has T' p' a b ↔
    P.Has T p' a b ∨ (p' = q ∧ j ≤ b / W ∧ P.keep a p q = true ∧ P.Live b q ∧ P.Has T p a b)
  have hpn := P.pred_lt _ _ hp
  have ⟨h₁, h₂⟩ : Q 0 T' := by
    refine parts_ind (Q := Q) ⟨g.fits, fun p' a b => (or_iff_left fun h => ?_).symm⟩
      fun i T₁ hi ⟨h₁, h₂⟩ => ?_
    · have := Nat.lt_of_lt_of_le (g.sound h.2.2.2.2).lt.2.1 P.k_le_w
      exact absurd (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ this)) (Nat.not_lt.2 h.2.1)
    · have ⟨h₁', h₂'⟩ := has_pullRows hi hpn hq (lv := rd P.live (i * P.nP + q)) rfl rfl
        (Nat.le_refl _) h₁
      refine ⟨h₁', fun p' a b => ?_⟩
      rw [h₂', h₂, h₂]
      have : b / W = i → (P.Live b q ↔ (rd P.live (i * P.nP + q)).testBit (b % W) = true) :=
        fun e => e ▸ Iff.rfl
      have : P.Has T p a b → a < P.r := fun h => h.2.1
      grind
  simp only [Nat.zero_le, true_and] at h₂
  have hle {p' a b} (h : P.Has T p' a b) : P.Has T' p' a b := (h₂ ..).2 (.inl h)
  refine ⟨⟨⟨h₁, ?_, ?_⟩, hle, fun hne h => ((h₂ ..).1 h).resolve_right fun x => hne x.1⟩, ?_⟩
  · intro p' a b h
    rcases (h₂ ..).1 h with h | ⟨rfl, hk, hl, h⟩
    · exact g.sound h
    · exact .step (g.sound h) ⟨hq, hp⟩ hk hl
  · intro p' a b c hab hbc
    rcases (h₂ ..).1 hab with h | ⟨rfl, hk, _, h⟩
    · rcases (h₂ ..).1 hbc with h' | ⟨rfl, _⟩
      · exact hle (g.closed h h')
      · exact absurd h (h0 _ _)
    · have ⟨_, _, hl, h'⟩ := ((h₂ ..).1 hbc).resolve_left (h0 _ _)
      exact (h₂ ..).2 (.inr ⟨rfl, hk, hl, g.closed h h'⟩)
  · intro a b hk hl h
    refine (h₂ ..).2 (((h₂ ..).1 h).elim (fun h => .inr ⟨rfl, hk, hl, h⟩) fun h => ?_)
    exact .inr ⟨rfl, hk, hl, h.2.2.2⟩

theorem of_empty {T : Array Nat} {o n : Nat} (h : empty T o n = true) :
    ∀ a, a < n → rd T (o + a) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => unfold empty at h; grind

/-- The turn of the predecessor `p`. -/
theorem pred_spec {p q : Nat} (hq : q < P.nP) (hp : p ∈ P.preds.list q) {T : Array Nat}
    (g : Good P T) :
    let T' :=
      if parts (fun i b => b && empty T (i * (P.nP * P.r) + q * P.r) P.r) P.w true then
        parts (fun i T => pullRows (fun a => P.keep a p q) (rd P.live (i * P.nP + q))
          (i * (P.nP * P.r) + p * P.r) (i * (P.nP * P.r) + q * P.r) P.r T) P.w T
      else
        parts (fun i T => addRows (fun T a =>
          let v := rd T (i * (P.nP * P.r) + p * P.r + a) &&& rd P.live (i * P.nP + q)
          if v != 0 && P.keep a p q then v else 0)
            (P.nP * P.r) (q * P.r) P.r P.k P.w i P.r T) P.w T
    Upd P q T T' ∧ Pulled P T' p q := by
  dsimp only
  split
  · next h =>
    refine copy_spec hq hp g fun a b hb => ?_
    have := parts_ind (f := fun i b => b && empty T (i * (P.nP * P.r) + q * P.r) P.r) (n := P.w)
      (s := true) (Q := fun j b => b = true → ∀ i, j ≤ i → i < P.w → ∀ a, a < P.r →
        rd T (i * (P.nP * P.r) + q * P.r + a) = 0) (by omega) (fun i s hi ih h j hj hjw => by
          rw [Bool.and_eq_true] at h
          rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · exact ih h.1 j hj hjw
          · exact of_empty h.2) h (b / W) (Nat.zero_le _)
        (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (g.sound hb).lt.2.1
          (Nat.mul_comm .. ▸ P.k_le_w))) a hb.2.1
    have hb := (has_iff hq hb.2.1 rfl rfl).1 hb
    simp [this] at hb
  · have hpn := P.pred_lt _ _ hp
    have := addParts_spec hq (S := fun a b => P.keep a p q = true ∧ P.Live b q ∧ P.Has T p a b)
      (fun h => ⟨h.2.2.2.1, (g.sound h.2.2).lt.2.1⟩) g (new := fun i T a =>
        if (rd T (i * (P.nP * P.r) + p * P.r + a) &&& rd P.live (i * P.nP + q)) != 0 &&
          P.keep a p q then rd T (i * (P.nP * P.r) + p * P.r + a) &&& rd P.live (i * P.nP + q)
        else 0) (fun i T' _ u a j ha h => ?_) fun i T' _ u a b hb ⟨hk, hl, h⟩ => ?_
    · refine ⟨this.1, fun a b hk hl h => ?_⟩
      by_cases e : p = q
      · exact e ▸ h
      · exact this.2 a b ⟨hk, hl, this.1.other e h⟩
    · dsimp only at h
      split at h
      · next hc =>
        rw [Bool.and_eq_true] at hc
        rw [Nat.testBit_and, Bool.and_eq_true] at h
        have hj := P.live_word _ _ h.2
        have e := column (i := i) hj
        refine ⟨hj, .step (u.good.sound ((has_iff hpn ha e.1 rfl).2 (e.2.symm ▸ h.1))) ⟨hq, hp⟩
          hc.2 ?_⟩
        rw [Input.Live, e.1, e.2]
        exact h.2
      · simp at h
    · have h := (has_iff hpn h.2.1 hb rfl).1 (u.le h)
      have hl : (rd P.live (i * P.nP + q)).testBit (b % W) = true := hb ▸ hl
      have hv := Nat.testBit_and (rd T' (i * (P.nP * P.r) + p * P.r + a))
        (rd P.live (i * P.nP + q)) (b % W)
      rw [h, hl] at hv
      dsimp only
      rw [if_pos]
      · exact hv
      · rw [hk, Bool.and_true, bne_iff_ne]
        exact ne_zero_iff_bit.2 ⟨_, hv⟩

/-- The predecessors, one after the other. -/
theorem preds_spec {q : Nat} {turn : Array Nat → Nat → Array Nat}
    (h : ∀ e T, rd P.preds.val e ∈ P.preds.list q → Good P T →
      Upd P q T (turn T e) ∧ Pulled P (turn T e) (rd P.preds.val e) q)
    (l : List Nat) (hl : ∀ e, e ∈ l → rd P.preds.val e ∈ P.preds.list q) {T : Array Nat}
    (g : Good P T) :
    Upd P q T (l.foldl turn T) ∧ ∀ e, e ∈ l → Pulled P (l.foldl turn T) (rd P.preds.val e) q := by
  induction l generalizing T with
  | nil => exact ⟨.refl g, by simp⟩
  | cons e l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl ⊢
    have h₁ := h e T hl.1 g
    have h₂ := ih hl.2 h₁.1.good
    exact ⟨h₁.1.trans h₂.1, h₁.2.upd h₂.1, h₂.2⟩

/-- A visit brings `q` up to date and touches no other point. -/
theorem visit_spec {q : Nat} (hq : q < P.nP) {T : Array Nat} (g : Good P T) :
    let T' := visit P.preds P.nP P.r P.k P.w P.live P.init P.keep q T
    Upd P q T T' ∧ Done P T' q := by
  simp only [visit, Index.fold_eq]
  have ⟨u, hp⟩ := preds_spec (fun e T he g => pred_spec hq he g) (P.preds.rows q)
    (fun e he => List.mem_map.2 ⟨e, he, rfl⟩) g
  -- then the initial rows
  have h := addParts_spec hq (S := P.Has P.init q)
    (new := fun i _ a => rd P.init (i * (P.nP * P.r) + q * P.r + a))
    (fun h => ⟨h.2.1, P.col_lt _ _ _ h.1 h.2.1 h.2.2⟩) u.good (fun i T' _ _ a j ha h => ?_)
    fun i T' _ _ a b hb h => (has_iff hq h.2.1 hb rfl).1 h
  · refine ⟨u.trans h.1, h.2, fun p hp' => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp'
    exact (hp e he).upd h.1
  · have hj := P.init_word _ _ h
    have e := column (i := i) hj
    exact ⟨hj, .init ((has_iff hq ha e.1 rfl).2 (e.2.symm ▸ h))⟩

/-- After a visit of `q` every point `q'` that was up to date still is, unless `q'` reads the rows
of `q` and these have changed. -/
theorem Done.visit {q q' : Nat} {T T' : Array Nat} (hq : Done P T' q) (u : Upd P q T T')
    (h : q' ≠ q → Done P T q')
    (same : q' ≠ q → q ∈ P.preds.list q' → ∀ a b, P.Has T' q a b → P.Has T q a b) :
    Done P T' q' := by
  by_cases e : q' = q
  · exact e ▸ hq
  · refine ⟨fun a b hb => u.le ((h e).init a b hb),
      fun p hp a b hk hl hb => u.le ((h e).pulled p hp a b hk hl ?_)⟩
    by_cases e' : p = q
    · subst e'; exact same e hp a b hb
    · exact u.other e' hb

/-! ### Sums of rows -/

/-- `f 0 + .. + f (n - 1)` -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

/-- Larger terms, larger sum; and an equal sum only for equal terms. -/
theorem total_le {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n ∧ (total g n ≤ total f n → ∀ i, i < n → g i = f i) := by
  induction n with
  | zero => simp [total]
  | succ m ih => simp only [total]; grind

theorem total_bound {f : Nat → Nat} {n B : Nat} (h : ∀ i, i < n → f i ≤ B) :
    total f n ≤ n * B := by
  induction n with
  | zero => simp [total]
  | succ m ih => simp only [total, Nat.succ_mul]; grind

theorem sumRows_eq (T : Array Nat) (o n s : Nat) :
    sumRows T o n s = s + total (fun a => rd T (o + a)) n := by
  induction n generalizing s with
  | zero => rfl
  | succ a ih => simp only [sumRows, total, ih]; omega

theorem sumAt_eq (nP r w : Nat) (T : Array Nat) (q : Nat) : sumAt nP r w T q =
    total (fun i => total (fun a => rd T (i * (nP * r) + q * r + a)) r) w := by
  have h : ∀ s, parts (fun i s => sumRows T (i * (nP * r) + q * r) r s) w s =
      s + total (fun i => total (fun a => rd T (i * (nP * r) + q * r + a)) r) w := by
    induction w with
    | zero => simp [parts, total]
    | succ w ih => intro s; rw [parts, ih, sumRows_eq, total]; omega
  rw [sumAt, h, Nat.zero_add]

/-- The sum of all rows. -/
def Input.sum (P : Input) (T : Array Nat) : Nat := total (sumAt P.nP P.r P.w T) P.nP

theorem Good.sum_le {T : Array Nat} (g : Good P T) :
    P.sum T ≤ P.nP * (P.w * (P.r * 2 ^ W)) := by
  refine total_bound fun p _ => ?_
  rw [sumAt_eq]
  refine total_bound fun i _ => total_bound fun a _ => Nat.le_of_lt ?_
  exact Nat.lt_pow_two_of_testBit _ fun b hb =>
    Bool.eq_false_iff.2 fun h => absurd (g.fits.word h) (Nat.not_lt.2 hb)

/-- Rows only grow, so the sum of the rows at `q` tells whether anything has changed. -/
theorem Upd.sums {q : Nat} (hq : q < P.nP) {T T' : Array Nat} (g : Good P T) (u : Upd P q T T') :
    P.sum T ≤ P.sum T' ∧
    (sumAt P.nP P.r P.w T' q = sumAt P.nP P.r P.w T q →
      ∀ a b, P.Has T' q a b → P.Has T q a b) ∧
    (sumAt P.nP P.r P.w T' q ≠ sumAt P.nP P.r P.w T q → P.sum T < P.sum T') := by
  have h₀ {p} (hp : p < P.nP) (i a) (ha : a < P.r) :
      rd T (i * (P.nP * P.r) + p * P.r + a) ≤ rd T' (i * (P.nP * P.r) + p * P.r + a) :=
    Nat.le_of_testBit fun j hj => by
      have e := column (i := i) (g.fits.word hj)
      have := (has_iff hp ha e.1 rfl).1 (u.le ((has_iff hp ha e.1 rfl).2 (e.2.symm ▸ hj)))
      rwa [e.2] at this
  have h₁ {p} (hp : p < P.nP) := total_le (n := P.w) fun i _ => (total_le (h₀ hp i)).1
  simp only [← sumAt_eq] at h₁
  have h₂ := total_le (n := P.nP) fun p hp => (h₁ hp).1
  refine ⟨h₂.1, fun e a b hb => ?_, fun e => Nat.lt_of_not_le fun hle => e (h₂.2 hle q hq)⟩
  have hw : b / W < P.w := Nat.div_lt_of_lt_mul
    (Nat.lt_of_lt_of_le (u.good.sound hb).lt.2.1 (Nat.mul_comm .. ▸ P.k_le_w))
  have := (total_le (h₀ hq (b / W))).2 (Nat.le_of_eq ((h₁ hq).2 (Nat.le_of_eq e) _ hw)) a hb.2.1
  exact (has_iff hq hb.2.1 rfl rfl).2 (this ▸ (has_iff hq hb.2.1 rfl rfl).1 hb)

/-! ### Passes -/

/-- The state of a pass that has come to point `q`. The sum of all rows was `m` when the pass began;
`c` says whether it has grown since. -/
structure Mid (P : Input) (m q : Nat) (c : Bool) (d T : Array Nat) : Prop where
  good : Good P T
  size : d.size = P.nP
  /-- Unmarked points are up to date. -/
  done : ∀ q, q < P.nP → rd d q = 0 → Done P T q
  grown : m + c.toNat ≤ P.sum T
  /-- As long as nothing has changed, no mark is left behind. -/
  clean : c = false → ∀ q', q' < q → rd d q' = 0

/-- A pass from point `q` to the end. -/
theorem pass_spec {m n q : Nat} {c : Bool} {d T : Array Nat} (hn : q + n = P.nP)
    (h : Mid P m q c d T) :
    let R := pass P.preds P.succs P.nP P.r P.k P.w P.live P.init P.keep n q c d T
    Mid P m P.nP R.2.2 R.1 R.2.1 := by
  induction n generalizing q c d T with
  | zero => obtain rfl : q = P.nP := hn; exact h
  | succ n ih =>
    have hq : q < P.nP := by omega
    have hs := h.size
    have hg := h.grown
    simp only [pass]
    split
    · exact ih (by omega) { h with clean := fun hc q' _ => by have := h.clean hc q'; grind }
    · obtain ⟨u, hd⟩ := visit_spec hq h.good
      obtain ⟨hle, same, hlt⟩ := u.sums hq h.good
      split
      · next e =>
        exact ih (by omega) {
          good := u.good
          size := by rw [size_wr, hs]
          done := fun q' hq' h0 => hd.visit u (fun _ => h.done q' hq' (by grind [rd_wr]))
            fun _ _ => same e
          grown := Nat.le_trans hg hle
          clean := fun hc q' _ => by have := h.clean hc q'; grind [rd_wr] }
      · next e =>
        exact ih (by omega) {
          good := u.good
          size := by rw [Adj.size_mark, size_wr, hs]
          done := fun q' hq' h0 => by
            rw [Adj.rd_mark_eq, size_wr, rd_wr] at h0
            have := P.mem_succs q' q
            exact hd.visit u (fun _ => h.done q' hq' (by grind)) fun _ _ => by grind
          grown := by have := hlt e; simp only [Bool.toNat_true]; omega
          clean := nofun }

/-- With enough passes left, all points are up to date in the end. -/
theorem loop_spec {n : Nat} {d T : Array Nat} (g : Good P T) (hs : d.size = P.nP)
    (hd : ∀ q, q < P.nP → rd d q = 0 → Done P T q)
    (hn : P.nP * (P.w * (P.r * 2 ^ W)) < n + P.sum T) :
    let T' := loop P.preds P.succs P.nP P.r P.k P.w P.live P.init P.keep n d T
    Good P T' ∧ ∀ q, q < P.nP → Done P T' q := by
  induction n generalizing d T with
  | zero => have := g.sum_le; omega
  | succ n ih =>
    have h := pass_spec (Nat.zero_add _) (m := P.sum T) (c := false)
      ⟨g, hs, hd, Nat.le_refl _, nofun⟩
    simp only [loop]
    generalize pass P.preds P.succs P.nP P.r P.k P.w P.live P.init P.keep P.nP 0 false d T = R
      at h ⊢
    obtain ⟨d', T', c⟩ := R
    dsimp only at h ⊢
    cases c with
    | false => exact ⟨h.good, fun q hq => h.done q hq (h.clean rfl q hq)⟩
    | true => exact ih h.good h.size h.done (by have : _ + 1 ≤ _ := h.grown; omega)

/-- The empty table. -/
theorem Good.start (P : Input) : Good P (Array.replicate (P.w * (P.nP * P.r)) 0) := by
  have h0 : ∀ p a b, ¬ P.Has (Array.replicate (P.w * (P.nP * P.r)) 0) p a b := by
    simp [Input.Has, Cell, rd_replicate]
  exact ⟨⟨by simp, by simp [rd_replicate]⟩, fun h => absurd h (h0 _ _ _),
    fun h => absurd h (h0 _ _ _)⟩

/-- A good table in which all points are up to date is the whole relation. -/
theorem Good.complete {T : Array Nat} (g : Good P T) (h : ∀ q, q < P.nP → Done P T q)
    {a b p : Nat} (f : P.F a b p) : P.Has T p a b := by
  induction f with
  | init hb => exact (h _ hb.1).init _ _ hb
  | trans _ _ ih₁ ih₂ => exact g.closed ih₁ ih₂
  | step _ e hk hl ih => exact (h _ e.1).pulled _ e.2 _ _ hk hl ih

end Solve

/-- `succs` must list at least the edges of `preds`, reversed. -/
theorem solve_spec (preds succs : Adj) (nP r k w : Nat) (live init : Array Nat)
    (keep : Nat → Nat → Nat → Bool) (hk : k ≤ r) (hw : k ≤ w * W)
    (hlive : ∀ e j, (rd live e).testBit j = true → j < W)
    (hinit : ∀ e j, (rd init e).testBit j = true → j < W)
    (hcol : ∀ p a b, p < nP → a < r → Cell nP r init p a b → b < k)
    (hpreds : ∀ q p, p ∈ preds.list q → p < nP)
    (hsuccs : ∀ q p, p ∈ preds.list q → q ∈ succs.list p)
    {a b p : Nat} (ha : a < r) (hp : p < nP) :
    Cell nP r (solve preds succs nP r k w live init keep) p a b ↔
      Flow (fun a b p => p < nP ∧ a < r ∧ Cell nP r init p a b)
        (fun p q => q < nP ∧ p ∈ preds.list q) (keep · · · = true)
        (fun b q => (rd live (b / W * nP + q)).testBit (b % W) = true) a b p := by
  let P : Solve.Input := {
    preds, succs, nP, r, k, w, live, init, keep
    k_le := hk, k_le_w := hw, live_word := hlive, init_word := hinit, col_lt := hcol
    pred_lt := hpreds, mem_succs := hsuccs }
  have h := Solve.loop_spec (n := nP * (w * (r * 2 ^ W)) + 1) (d := .replicate nP 1) (.start P)
    (by simp [P]) (fun q (hq : q < nP) h0 => by simp [rd_replicate, hq] at h0)
    (Nat.lt_add_right _ (Nat.lt_succ_self _))
  exact ⟨fun hc => h.1.sound ⟨hp, ha, hc⟩, fun f => (h.1.complete h.2 f).2.2⟩

/-! ## Cutting numbers into words -/

section
variable {w k : Nat} {x : Array Nat}

theorem rd_split (hw : ¬ w ≤ 1) (e : Nat) : rd (split w x) e =
    if e < w * x.size then (rd x (e % x.size) >>> (e / x.size * W)) % 2 ^ W else 0 := by
  rw [split, if_neg hw, rd, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · dsimp only [Option.getD_some]
    split
    · next h => simp [h]
    · rfl
  · rfl

theorem split_word (hw : k ≤ w * W) (hx : ∀ e b, (rd x e).testBit b = true → b < k) (e j : Nat)
    (h : (rd (split w x) e).testBit j = true) : j < W := by
  by_cases h1 : w ≤ 1
  · rw [split, if_pos h1] at h
    have := hx e j h
    have := Nat.mul_le_mul_right W h1
    omega
  · rw [rd_split h1] at h
    split at h
    · simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · simp at h

/-- Bit `b` of entry `e` is bit `b % W` of entry `e` of part `b / W`. -/
theorem testBit_split (hw : k ≤ w * W) (hx : ∀ e b, (rd x e).testBit b = true → b < k) {e b : Nat}
    (he : e < x.size) :
    (rd (split w x) (b / W * x.size + e)).testBit (b % W) = true ↔ (rd x e).testBit b = true := by
  have hlt : (rd x e).testBit b = true → b / W < w := fun h =>
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (hx e b h) (Nat.mul_comm .. ▸ hw))
  by_cases h1 : w ≤ 1
  · rw [split, if_pos h1]
    by_cases hb : b / W = 0
    · have : b % W = b := by simp only [W] at *; omega
      rw [hb, Nat.zero_mul, Nat.zero_add, this]
    · have := Nat.mul_le_mul_right x.size (Nat.one_le_iff_ne_zero.2 hb)
      rw [rd_of_ge (by omega), Nat.zero_testBit]
      exact ⟨nofun, fun h => absurd (Nat.lt_one_iff.1 (Nat.lt_of_lt_of_le (hlt h) h1)) hb⟩
  · rw [rd_split h1]
    split
    · have hs : 0 < x.size := Nat.zero_lt_of_lt he
      rw [Nat.mul_comm (b / W), Nat.mul_add_mod, Nat.mod_eq_of_lt he, Nat.mul_add_div hs,
        Nat.div_eq_of_lt he, Nat.add_zero, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        Nat.div_add_mod']
      simp [Nat.mod_lt]
    · next h =>
      rw [Nat.zero_testBit]
      exact ⟨nofun, fun hb => absurd (row_lt (hlt hb) he) h⟩

end

end VP
