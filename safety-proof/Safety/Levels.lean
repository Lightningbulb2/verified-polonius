/-
# What the borrow checker says about all functions that are running

The borrow checker looks at one function at a time. While a program runs, many functions have begun and not ended. This
file puts together what is known about each of them. The functions that wait for the end of a call are at the middle
point of this call. Loans go from the lifetimes of one function to those of the next one through its lifetime
parameters: each of them stands for a lifetime of the caller. So a loan gets everywhere where a path leads that follows
the relations inside of the functions, and these links (`Flow`).

A path that enters or leaves a function goes through a lifetime of its signature, and those are live everywhere. This is
why a step inside of one function keeps all such paths (`Flow.push`). At the end of a function its level is taken away.
Then a path must not depend on what happened there: all relations between lifetimes of the signature are declared, and
so the caller has them, too (`Flow.cut`).
-/
import Safety.Rules
import Safety.Step
import Safety.Names
import Safety.Found

namespace Safety

/-! ## Views -/

/-- What the borrow checker says about one function at one moment, and what is sure about its enums. -/
structure View where
  live : Var → Prop
  lv : Region → Prop
  le : Region → Region → Prop
  mem : Node → Region → Prop
  sure : Sure
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  closed : ∀ {l a b}, mem l a → le a b → mem l b

noncomputable def Fn.view (K : Crate) (F : Fn) (p : Nat) : View where
  live x := F.Live K x p
  lv r := F.Lv K r p
  le := F.Le K p
  mem l r := F.In K p r l
  sure := F.sure (p / 2)
  refl := Fn.Le.refl
  trans := Fn.Le.trans
  closed := Fn.In.le

/-- A function that waits for the end of the call at node `n`. All its lifetimes matter until then. The number of a variant is
no longer used after a call. -/
noncomputable def Fn.waiting (K : Crate) (F : Fn) (n : Node) : View :=
  { F.view K (mid n) with lv := fun _ => True, sure := { F.sure n with tagged := fun _ _ _ => False } }

/-- A function that gets its variables and its arguments. It has borrowed nothing yet. -/
def Fn.entering (K : Crate) (F : Fn) : View where
  live x := F.Live K x (start 0)
  lv _ := True
  le a b := a = b
  mem _ _ := False
  sure := .nothing
  refl _ := rfl
  trans := Eq.trans
  closed h := h.elim

/-- For a level that is not in use, or that of a function that has ended. -/
def View.empty (lv : Prop) : View where
  live _ := False
  lv _ := lv
  le a b := a = b
  mem _ _ := False
  sure := .nothing
  refl _ := rfl
  trans := Eq.trans
  closed h := h.elim

/-! ## All levels at one moment -/

structure Snap where
  view : Nat → View
  /-- `link i a u`: the lifetime `a` of level `i` is the one that level `i + 1` knows as its parameter `u`. -/
  link : Nat → Region → Region → Prop
  /-- Loans of a function that has ended. They count as being in every lifetime. -/
  left : Node → Prop

def Snap.empty : Snap := ⟨fun _ => .empty True, fun _ _ _ => False, fun _ => False⟩

/-- A new level `k`, or another view for it. `L` links it to the one below. -/
def Snap.push (T : Snap) (k : Nat) (V : View) (L : Region → Region → Prop) : Snap where
  view := put T.view k V
  link i a u := if i + 1 = k then L a u else T.link i a u
  left := T.left

/-- Where something gets that is in the lifetimes `I`. -/
inductive Flow (T : Snap) (I : Nat → Region → Prop) : Nat → Region → Prop
  | here {i b} : I i b → Flow T I i b
  | down {i a u b} : Flow T I i a → T.link i a u → (T.view (i + 1)).le u b → Flow T I (i + 1) b
  | up {i a u b} : Flow T I (i + 1) u → T.link i a u → (T.view i).le a b → Flow T I i b

namespace Snap
variable (T : Snap)

def Live (v : Var) : Prop := ∃ i x, v = enc i x ∧ (T.view i).live x
def Lv (r : Region) : Prop := ∃ i a, r = enc i a ∧ (T.view i).lv a
/-- The lifetime is one of a signature. `n i` is the number of those on level `i`. -/
def Always (n : Nat → Nat) (r : Region) : Prop := ∃ i a, r = enc i a ∧ (T.view i).lv a ∧ a < n i
/-- The lifetime of its own function in which a loan is. -/
def src (l : Node) (i : Nat) (b : Region) : Prop := T.left l ∨ i = (dec l).1 ∧ (T.view i).mem (dec l).2 b
def In (r : Region) (l : Node) : Prop := Flow T (T.src l) (dec r).1 (dec r).2
def above (i : Nat) (a : Region) (j : Nat) (b : Region) : Prop := j = i ∧ (T.view j).le a b
def Le (a b : Region) : Prop := Flow T (T.above (dec a).1 (dec a).2) (dec b).1 (dec b).2
/-- What is sure about the variables of all levels. -/
def sure : Sure where
  known q := ∃ i p, q = p.ren i ∧ (T.view i).sure.known p
  tagged t p vs := ∃ i t' p', t = enc i t' ∧ p = p'.ren i ∧ (T.view i).sure.tagged t' p' vs
  free x := ∃ i y, x = enc i y ∧ (T.view i).sure.free y
  never := ∃ i, (T.view i).sure.never

end Snap

variable {T T' : Snap} {I I' : Nat → Region → Prop}

theorem Snap.src_closed {l : Node} {i : Nat} {a b : Region} (h : T.src l i a) (hab : (T.view i).le a b) :
    T.src l i b :=
  h.imp_right fun ⟨hi, h⟩ => ⟨hi, (T.view i).closed h hab⟩

theorem Snap.above_closed {i₀ : Nat} {a₀ : Region} {i : Nat} {a b : Region} (h : T.above i₀ a₀ i a)
    (hab : (T.view i).le a b) : T.above i₀ a₀ i b :=
  ⟨h.1, (T.view i).trans h.2 hab⟩

theorem Flow.extend (closed : ∀ {i a b}, I i a → (T.view i).le a b → I i b) {i : Nat} {a b : Region}
    (h : Flow T I i a) (hab : (T.view i).le a b) : Flow T I i b := by
  cases h with
  | here h => exact .here (closed h hab)
  | down h l hb => exact .down h l ((T.view _).trans hb hab)
  | up h l hb => exact .up h l ((T.view _).trans hb hab)

theorem Flow.trans (closed : ∀ {i a b}, I i a → (T.view i).le a b → I i b) {i j : Nat} {a b : Region}
    (h : Flow T I i a) (h' : Flow T (T.above i a) j b) : Flow T I j b := by
  induction h' with
  | here h₁ => obtain ⟨rfl, h₁⟩ := h₁; exact h.extend closed h₁
  | down _ l hb ih => exact .down ih l hb
  | up _ l hb ih => exact .up ih l hb

theorem Flow.mono (hI : ∀ {i b}, I i b → I' i b) (le : ∀ {i a b}, (T.view i).le a b → (T'.view i).le a b)
    (link : ∀ {i a u}, T.link i a u → T'.link i a u) {i : Nat} {b : Region} (h : Flow T I i b) : Flow T' I' i b := by
  induction h with
  | here h => exact .here (hI h)
  | down _ l hb ih => exact .down ih (link l) (le hb)
  | up _ l hb ih => exact .up ih (link l) (le hb)

theorem Flow.source {i : Nat} {b : Region} (h : Flow T I i b) : ∃ j a, I j a := by
  induction h with
  | here h => exact ⟨_, _, h⟩
  | down _ _ _ ih | up _ _ _ ih => exact ih

theorem Snap.Le.refl (a : Region) : T.Le a a := .here ⟨rfl, (T.view _).refl _⟩
theorem Snap.Le.trans {a b c : Region} (h₁ : T.Le a b) (h₂ : T.Le b c) : T.Le a c :=
  Flow.trans Snap.above_closed h₁ h₂
theorem Snap.In.le {a b : Region} {l : Node} (h : T.In a l) (hab : T.Le a b) : T.In b l :=
  Flow.trans Snap.src_closed h hab

/-! ## What is sure on all levels -/

theorem Snap.sure_fixed {x : Var} {π : List Proj} :
    T.sure.fixed x π ↔ ∃ i y, x = enc i y ∧ (T.view i).sure.fixed y π := by
  constructor
  · rintro (⟨σ, ρ, ⟨i, ⟨y, κ⟩, e, h⟩, hπ⟩ | ⟨_, _, vs, j, ⟨i, t, p, rfl, rfl, h⟩, hx, hj, hπ⟩)
    · cases e
      exact ⟨i, y, rfl, .inl ⟨σ, ρ, h, hπ⟩⟩
    · exact ⟨i, p.var, hx.symm, .inr ⟨t, p, vs, j, h, rfl, hj, hπ⟩⟩
  · rintro ⟨i, y, rfl, ⟨σ, ρ, h, hπ⟩ | ⟨t, p, vs, j, h, rfl, hj, hπ⟩⟩
    · exact .inl ⟨σ, ρ, ⟨i, _, rfl, h⟩, hπ⟩
    · exact .inr ⟨enc i t, p.ren i, vs, j, ⟨i, t, p, rfl, rfl, h⟩, rfl, hj, hπ⟩

theorem Snap.sure_fixed_enc {i : Nat} {y : Var} {π : List Proj} :
    T.sure.fixed (enc i y) π ↔ (T.view i).sure.fixed y π := by
  rw [Snap.sure_fixed]
  exact ⟨fun ⟨_, _, e, h⟩ => by obtain ⟨rfl, rfl⟩ := enc_inj.1 e; exact h, fun h => ⟨i, y, rfl, h⟩⟩

theorem Snap.sure_sub (h : ∀ i, (T'.view i).sure.Sub (T.view i).sure) : T'.sure.Sub T.sure :=
  ⟨⟨fun ⟨i, p, e, hp⟩ => ⟨i, p, e, (h i).known hp⟩, fun ⟨i, t, p, e, e', ht⟩ => ⟨i, t, p, e, e', (h i).tagged ht⟩⟩,
    fun ⟨i, x, e, hx⟩ => ⟨i, x, e, (h i).free hx⟩, fun ⟨i, hi⟩ => ⟨i, (h i).never hi⟩⟩

theorem Fn.view_sure {K : Crate} {F : Fn} (n : Node) : (F.view K (start n)).sure = F.sure n := by
  simp only [Fn.view, start]; congr 1; omega

theorem target_ren (i : Nat) (cs : List (Int × Node)) (other : Node) (v : Int) :
    target (cs.map fun (n, a) => (n, enc i a)) (enc i other) v = enc i (target cs other v) := by
  unfold target
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨n, a⟩ := c
    simp only [List.map_cons, List.lookup_cons]
    cases v == n with
    | true => rfl
    | false => exact ih

/-- Only the function on level `k` takes a step. -/
theorem Snap.leads {P Q : Program} {k : Nat} {c : Instr} {m : Node} (con : Contains P Q k) (hin : c.inner = true)
    (same : ∀ {i}, i ≠ k → T'.view i = T.view i) (tags : ∀ {i t p vs}, i ≠ k → ¬ (T.view i).sure.tagged t p vs)
    (loan : ∀ {l L'}, P.loan l = some L' → ∃ i n L'', L' = L''.ren i ∧ (i = k → Q.loan n = some L''))
    (hn : ¬ T.sure.never) (h : (T.view k).sure.Skips c m ∨ (T.view k).sure.Leads Q c m (T'.view k).sure) :
    T.sure.Skips (c.ren k) (enc k m) ∨ T.sure.Leads P (c.ren k) (enc k m) T'.sure := by
  refine h.imp (fun h => ?_) fun h => ?_
  · obtain ⟨o, cs, other, t, p, vs, rfl, ho, ht, h⟩ := h
    refine ⟨_, _, _, enc k t, p.ren k, vs, rfl, by rw [Operand.places_ren, ho]; rfl, ⟨k, t, p, rfl, rfl, ht⟩, fun v hv e => ?_⟩
    rw [target_ren] at e
    exact h v hv (enc_inj.1 e).2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, q, rfl, hq⟩
      by_cases hi : i = k
      · subst hi
        rcases h.known hq with h | ⟨p, no, rfl, hne, hv, hp, hd⟩ | ⟨o, cs, other, t, p, vs, rfl, ho, ht, h⟩
        · exact .inl ⟨i, q, rfl, h⟩
        · exact .inr (.inl ⟨p.ren i, enc i no, rfl, fun e => hne (enc_inj.1 e).2, congrArg (enc i) hv, hp, hd⟩)
        · refine .inr (.inr ⟨_, _, _, enc i t, p.ren i, vs, rfl, by rw [Operand.places_ren, ho]; rfl,
            ⟨i, t, p, rfl, rfl, ht⟩, fun j v hj e => ?_⟩)
          rw [target_ren] at e
          obtain ⟨hv, h⟩ := h j v hj (enc_inj.1 e).2
          exact ⟨congrArg (enc i) hv, h⟩
      · rw [same hi] at hq; exact .inl ⟨i, q, rfl, hq⟩
    · rintro _ _ vs ⟨i, t, p, rfl, rfl, ht⟩
      by_cases hi : i = k
      · subst hi
        rcases h.tagged ht with ⟨rfl, ht⟩ | ⟨rfl, hne⟩
        · exact .inl ⟨rfl, i, t, p, rfl, rfl, ht⟩
        · exact .inr ⟨rfl, fun e => hne (enc_inj.1 e).2⟩
      · rw [same hi] at ht; exact absurd ht (tags hi)
    · rintro _ ⟨i, x, rfl, hx⟩
      by_cases hi : i = k
      · subst hi
        rcases h.free hx with ⟨hx, hne⟩ | ⟨m', rfl⟩
        · refine .inl ⟨⟨i, x, rfl, hx⟩, fun m' e => ?_⟩
          cases c <;> simp only [Instr.ren, Instr.storageLive.injEq, reduceCtorEq] at e
          exact hne _ (by rw [(enc_inj.1 e.1).2])
        · exact .inr ⟨_, rfl⟩
      · rw [same hi] at hx
        refine .inl ⟨⟨i, x, rfl, hx⟩, fun m' e => ?_⟩
        cases c <;> simp only [Instr.ren, Instr.storageLive.injEq, reduceCtorEq] at e
        exact hi (enc_inj.1 e.1).1.symm
    · rintro ⟨i, hi⟩
      by_cases h' : i = k
      · subst h'; exact h.never hi
      · rw [same h'] at hi; exact hn ⟨i, hi⟩
    · intro x π hf
      obtain ⟨i, y, rfl, hy⟩ := Snap.sure_fixed.1 hf
      by_cases hi : i = k
      · subst hi
        refine (h.fixed hy).imp Snap.sure_fixed_enc.2 fun inv {l L} hl kind var path => ?_
        obtain ⟨j, n, L, rfl, hl⟩ := loan hl
        obtain ⟨rfl, e⟩ := enc_inj.1 var
        exact (Instr.invalidates_ren con hin L).trans (inv (hl rfl) kind e path)
      · rw [same hi] at hy; exact .inl (Snap.sure_fixed_enc.2 hy)
    · intro d r p m' π e hf
      cases c with
      | assign d e' n =>
        cases e' with
        | ref r' m p' =>
          simp only [Instr.ren, Rvalue.ren, Instr.assign.injEq, Rvalue.ref.injEq] at e
          obtain ⟨_, ⟨_, rfl, rfl⟩, _⟩ := e
          have hf : (T'.view k).sure.fixed p'.var π := Snap.sure_fixed_enc.1 hf
          exact h.borrowed (p := p') rfl hf
        | _ => simp only [Instr.ren, Rvalue.ren, Instr.assign.injEq, reduceCtorEq, false_and, and_false] at e
      | _ => simp only [Instr.ren, reduceCtorEq] at e
    · intro d e' m' π e hf
      cases c with
      | assign d' e' n =>
        simp only [Instr.ren, Instr.assign.injEq] at e
        obtain ⟨rfl, _⟩ := e
        have hf : (T'.view k).sure.fixed d'.var π := Snap.sure_fixed_enc.1 hf
        exact h.assigned (d := d') rfl hf
      | _ => simp only [Instr.ren, reduceCtorEq] at e
    · intro d f ρ args next unwind π e
      cases c <;> simp only [Instr.ren, reduceCtorEq] at e

/-! ## Steps of the function on top -/

/-- All functions wait, on the levels below `k`. -/
structure Waiting (T : Snap) (k : Nat) : Prop where
  lv : ∀ i a, (T.view i).lv a
  free : ∀ {i}, k ≤ i → T.view i = .empty True
  link : ∀ {i a u}, T.link i a u → i + 1 < k
  left : ∀ l, ¬ T.left l
  tagged : ∀ {i t p vs}, ¬ (T.view i).sure.tagged t p vs

theorem Waiting.empty : Waiting .empty 0 := ⟨fun _ _ => trivial, fun _ => rfl, fun h => h.elim, fun _ h => h, fun h => h⟩

theorem Waiting.push {k : Nat} {V : View} {L : Region → Region → Prop} (hT : Waiting T k) (hV : ∀ a, V.lv a)
    (tagged : ∀ {t p vs}, ¬ V.sure.tagged t p vs) : Waiting (T.push k V L) (k + 1) := by
  refine ⟨fun i a => ?_, fun {i} h => ?_, fun {i a u} h => ?_, hT.left, fun {i t p vs} => ?_⟩
  · by_cases hi : i = k
    · subst hi; simpa [Snap.push] using hV a
    · simpa [Snap.push, put_other _ _ hi] using hT.lv i a
  · simp only [Snap.push]
    rw [put_other _ _ (by omega)]
    exact hT.free (by omega)
  · simp only [Snap.push] at h
    split at h
    · omega
    · have := hT.link h; omega
  · by_cases hi : i = k
    · subst hi; simpa [Snap.push] using tagged
    · simpa [Snap.push, put_other _ _ hi] using hT.tagged

/-- The function on top goes from one point to the next. The lifetimes in `L` are those of its signature. -/
structure View.Step (V V' : View) (both : Region → Prop) (L : Region → Region → Prop) : Prop where
  link : ∀ {a u}, L a u → V'.lv u ∧ both u
  le : ∀ {a b}, V.le a b → V'.lv a → V'.lv b → both a → V'.le a b

section push
variable {k : Nat} {V V' : View} {L : Region → Region → Prop} {both : Region → Prop}

@[simp] theorem Snap.push_view_same : (T.push k V L).view k = V := by simp [Snap.push]
theorem Snap.push_view {i : Nat} (h : i ≠ k) : (T.push k V L).view i = T.view i := by simp [Snap.push, put, h]
theorem Snap.push_link {i : Nat} {a u : Region} : (T.push k V L).link i a u ↔ if i + 1 = k then L a u else T.link i a u := .rfl

theorem Flow.push (hT : Waiting T k) (hV : V.Step V' both L) (hI : ∀ {i b}, I i b → (i = k → V'.lv b) → I' i b)
    {i : Nat} {b : Region} (h : Flow (T.push k V L) I i b) (hb : i = k → V'.lv b) :
    Flow (T.push k V' L) I' i b := by
  induction h with
  | here h => exact .here (hI h hb)
  | @down i a u b _ l h ih =>
    rw [Snap.push_link] at l
    by_cases hi : i + 1 = k
    · rw [if_pos hi] at l
      have ⟨lv, hu⟩ := hV.link l
      refine .down (ih fun h => by omega) (Snap.push_link.2 (by rwa [if_pos hi])) ?_
      subst hi
      rw [Snap.push_view_same] at h ⊢
      exact hV.le h lv (hb rfl) hu
    · rw [if_neg hi] at l
      have := hT.link l
      rw [Snap.push_view hi] at h
      exact .down (ih fun h => by omega) (Snap.push_link.2 (by rwa [if_neg hi])) (by rwa [Snap.push_view hi])
  | @up i a u b _ l h ih =>
    rw [Snap.push_link] at l
    by_cases hi : i + 1 = k
    · rw [if_pos hi] at l
      rw [Snap.push_view (by omega)] at h
      exact .up (ih fun _ => (hV.link l).1) (Snap.push_link.2 (by rwa [if_pos hi]))
        (by rwa [Snap.push_view (by omega)])
    · rw [if_neg hi] at l
      have := hT.link l
      rw [Snap.push_view (by omega)] at h
      exact .up (ih fun h => by omega) (Snap.push_link.2 (by rwa [if_neg hi])) (by rwa [Snap.push_view (by omega)])

theorem Snap.Lv.top {r : Region} (h : (T.push k V L).Lv r) (hr : (dec r).1 = k) : V.lv (dec r).2 := by
  obtain ⟨i, a, rfl, h⟩ := h
  simp only [dec_enc] at hr ⊢
  subst hr; simpa using h

theorem Snap.Le.push (hT : Waiting T k) (hV : V.Step V' both L) {a b : Region} (h : (T.push k V L).Le a b)
    (ha : (T.push k V' L).Lv a) (hb : (T.push k V' L).Lv b) (hab : (dec a).1 = k → both (dec a).2) :
    (T.push k V' L).Le a b := by
  refine Flow.push hT hV (fun {i b} ⟨hi, h⟩ hb => ⟨hi, ?_⟩) h hb.top
  by_cases hk : i = k
  · subst hk
    rw [Snap.push_view_same] at h ⊢
    exact hV.le h (ha.top hi.symm) (hb rfl) (hab hi.symm)
  · rwa [Snap.push_view hk] at h ⊢

theorem Snap.In.push (hT : Waiting T k) (hV : V.Step V' both L) {r : Region} {l : Node} (h : (T.push k V L).In r l)
    (hr : (T.push k V' L).Lv r)
    (hl : (dec l).1 = k → ∀ {b}, V.mem (dec l).2 b → V'.lv b → V'.mem (dec l).2 b) : (T.push k V' L).In r l := by
  refine Flow.push hT hV (fun {i b} h hb => ?_) h hr.top
  rcases h with h | ⟨hi, h⟩
  · exact (hT.left _ h).elim
  refine .inr ⟨hi, ?_⟩
  by_cases hk : i = k
  · subst hk
    rw [Snap.push_view_same] at h ⊢
    exact hl hi.symm h (hb rfl)
  · rwa [Snap.push_view hk] at h ⊢

/-- If a loan of the function on top is in a live lifetime of any level, then also in one of its own. -/
theorem Snap.In.inside (hT : Waiting T k) (hL : ∀ {a u}, L a u → V.lv u) {r : Region} {l : Node}
    (h : (T.push k V L).In r l) (hr : (T.push k V L).Lv r) (hl : (dec l).1 = k) :
    ∃ b, V.mem (dec l).2 b ∧ V.lv b := by
  have step : V.Step V (fun _ => True) L := ⟨fun h => ⟨hL h, trivial⟩, fun h _ _ _ => h⟩
  have := Flow.push (I' := fun _ _ => ∃ b, V.mem (dec l).2 b ∧ V.lv b) hT step (fun {i b} h hb => ?_) h hr.top
  · obtain ⟨_, _, h⟩ := this.source; exact h
  · rcases h with h | ⟨hi, h⟩
    · exact (hT.left _ h).elim
    · obtain rfl : i = k := hi.trans hl
      rw [Snap.push_view_same] at h
      exact ⟨b, h, hb rfl⟩

/-- A loan that is anywhere is in a lifetime of its own function. -/
theorem Snap.In.source {r : Region} {l : Node} (h : T.In r l) (hl : ¬ T.left l) :
    ∃ b, (T.view (dec l).1).mem (dec l).2 b := by
  obtain ⟨i, b, h⟩ := Flow.source h
  obtain ⟨rfl, h⟩ := h.resolve_left hl
  exact ⟨b, h⟩

/-! ## The end of a function -/

/-- Paths between other functions do not need the one on top. -/
theorem Flow.cut {V₀ : View} {L₀ : Region → Region → Prop} (hT : Waiting T k)
    (short : ∀ {a u b v}, L a u → L b v → V.le u v → V₀.le a b)
    (closed : ∀ {i a b}, I i a → ((T.push k V₀ L₀).view i).le a b → I i b) (hI : ∀ {b}, ¬ I (k + 1) b)
    {i : Nat} {b : Region} (h : Flow ((T.push k V₀ L₀).push (k + 1) V L) I i b) :
    if i = k + 1 then ∃ a u, L a u ∧ Flow (T.push k V₀ L₀) I k a ∧ V.le u b else Flow (T.push k V₀ L₀) I i b := by
  induction h with
  | @here i b h =>
    split
    · next hi => subst hi; exact (hI h).elim
    · exact .here h
  | @down i a u b _ l h ih =>
    rw [Snap.push_link] at l
    by_cases hi : i = k
    · subst hi
      rw [if_pos rfl] at l
      rw [if_neg (by omega)] at ih
      rw [Snap.push_view_same] at h
      rw [if_pos rfl]
      exact ⟨a, u, l, ih, h⟩
    · rw [if_neg (by omega)] at l
      have : i + 1 ≤ k := by
        rw [Snap.push_link] at l
        split at l
        · omega
        · have := hT.link l; omega
      rw [if_neg (by omega)] at ih ⊢
      rw [Snap.push_view (by omega)] at h
      exact .down ih l h
  | @up i a u b _ l h ih =>
    rw [Snap.push_link] at l
    by_cases hi : i = k
    · subst hi
      rw [if_pos rfl] at l ih
      rw [Snap.push_view (by omega), Snap.push_view_same] at h
      rw [if_neg (by omega)]
      obtain ⟨a₀, u₀, l₀, h₀, hu⟩ := ih
      refine Flow.extend closed h₀ ?_
      rw [Snap.push_view_same]
      exact V₀.trans (short l₀ l hu) h
    · rw [if_neg (by omega)] at l
      have : i + 1 ≤ k := by
        rw [Snap.push_link] at l
        split at l
        · omega
        · have := hT.link l; omega
      rw [if_neg (by omega)] at ih ⊢
      rw [Snap.push_view (by omega)] at h
      exact .up ih l h

theorem Snap.Le.cut {V₀ : View} {L₀ : Region → Region → Prop} (hT : Waiting T k)
    (short : ∀ {a u b v}, L a u → L b v → V.le u v → V₀.le a b) {a b : Region} (ha : (dec a).1 ≠ k + 1)
    (hb : (dec b).1 ≠ k + 1) (h : ((T.push k V₀ L₀).push (k + 1) V L).Le a b) : (T.push k V₀ L₀).Le a b := by
  have h := Flow.mono (T' := (T.push k V₀ L₀).push (k + 1) V L) (I' := (T.push k V₀ L₀).above (dec a).1 (dec a).2)
    (fun {i b} ⟨hi, h⟩ => ⟨hi, by rwa [Snap.push_view (by omega)] at h⟩) id id h
  have := h.cut hT short Snap.above_closed fun h => ha h.1.symm
  rwa [if_neg hb] at this

theorem Snap.In.cut {V₀ : View} {L₀ : Region → Region → Prop} (hT : Waiting T k)
    (short : ∀ {a u b v}, L a u → L b v → V.le u v → V₀.le a b) {r : Region} {l : Node} (hl : (dec l).1 ≠ k + 1)
    (hr : (dec r).1 ≠ k + 1) (h : ((T.push k V₀ L₀).push (k + 1) V L).In r l) : (T.push k V₀ L₀).In r l := by
  have h := Flow.mono (T' := (T.push k V₀ L₀).push (k + 1) V L) (I' := (T.push k V₀ L₀).src l)
    (fun {i b} h => h.imp_right fun ⟨hi, h⟩ => ⟨hi, by rwa [Snap.push_view (by omega)] at h⟩) id id h
  have := h.cut hT short Snap.src_closed fun h => h.elim (hT.left _) fun h => hl h.1.symm
  rwa [if_neg hr] at this

end push
end Safety
