/-
# Right-hand sides of assignments

Evaluating the right-hand side `e` of `d = e` gives a value whose pointers lead to sources. This file proves for each
kind of `e` what `Assign` needs.
-/
import Safety.Assign
import Safety.Effects

namespace Safety

variable {P : System}

/-- Evaluating `e` of type `T` in state `s` gave the value `v` and state `s₁`. -/
structure Eval (P : Program) (e : Rvalue) (T : Ty) (s s₁ : State) (S S' : Block → Ty) (v : Val) : Prop where
  env : s₁.env = s.env
  typed : Typed P S' s₁
  shapes : ∀ b, b < s.next → S' b = S b
  /-- Only what was moved is missing. -/
  val : ∀ a, a.block < s.next → Alike (s₁.val a) (s.val a) ∨
    ∃ p ρ b, e.Moves p ∧ At s p.var p.path b ∧ a = b.sub ρ ∧ s₁.val b = some .uninit
  complete : ∀ {κ}, v.at κ ≠ some .uninit
  next : s₁.next = s.next ∨ (∃ o, e = .box o) ∧ s₁.next = s.next + 1
  typeN : ∀ {o}, e = .box o → ∃ t, T = .box t ∧ S' s.next = t.erase
  /-- `Box::new` puts the value of its operand into a new block. -/
  boxed : ∀ {o}, e = .box o → v = .box s.next ∧ ∃ w, s₁.mem s.next = some w ∧ (∀ {κ}, w.at κ ≠ some .uninit) ∧
    ∀ {κ u b}, w.at κ = some u → u.target = some b → ∃ x τ, e.Src (.deref :: κ ++ [.deref]) x τ ∧ At s x τ b
  pointer : (∀ o, e ≠ .box o) → ∀ {κ w b}, v.at κ = some w → w.target = some b →
    ∃ x τ, e.Src (.deref :: κ) x τ ∧ At s x τ b
  full : ∀ {κ x τ t a}, e.Src κ x τ → T.at κ = some t → At s x τ a → (P.ty x).owned τ = true →
    s.val a ≠ some .uninit
  alone : ∀ {π₁ π₂ p q}, e.Op π₁ (.move p) → e.Op π₂ (.move q) → π₁ ≠ π₂ → p.overlaps q = false
  emptied : ∀ {p}, e.Moves p → ∃ a, At s p.var p.path a ∧ s₁.empty a
  fits : Fits S' s₁.next v T.erase
  tags : ∀ {p vs}, e = .tag p vs → ∃ j z, v = .int z ∧ vs[j]? = some z ∧ Variant s p vs.length j

/-- A block that was there before stays, and steps from there were possible before. -/
theorem Eval.old {e : Rvalue} {T : Ty} {s s₁ : State} {S S' : Block → Ty} {v : Val} (E : Eval P e T s s₁ S S' v)
    (typed : Typed P S s) {x : Var} {π : List Proj} {a : Addr} (h : At s₁ x π a) : At s x π a := by
  induction π generalizing a with
  | nil => obtain ⟨b, hb, h⟩ := h; exact ⟨b, by rwa [← E.env], h⟩
  | cons σ π ih =>
    obtain ⟨b, hb, hs⟩ := At.cons.1 h
    have hb := ih hb
    refine At.cons.2 ⟨b, hb, ?_⟩
    rcases E.val b (hb.typed typed).1 with h | ⟨_, ρ, b', _, _, rfl, hu⟩
    · exact hs.alike h.symm
    · exact absurd (State.empty_sub (.inr hu) ρ) hs.not_empty

/-- Writing the value finishes the assignment. -/
theorem Eval.assign {n n' : Node} {s s₁ : State} {S S' : Block → Ty} {T Td : Ty} {v : Val} {d : Place} {e : Rvalue}
    {c : Addr} (E : Eval P e T s s₁ S S' v) (H : Laws P n)
    (inv : Inv P n s S) (hi : P.code n = some (.assign d e n')) (ty : e.ty P = some T)
    (tyD : (P.ty d.var).at d.path = some Td) (mutD : (P.ty d.var).mutable d.path = true)
    (le : TyLe (Le P (mid n)) true T Td) (around : e.around d = false)
    (taken : ∀ {p}, e.Takes P p → d.overlaps p = false ∧ P.filled p n' = true) (hc : At s₁ d.var d.path c)
    (hw : s₁.val c ≠ none) :
    Assign P n n' s (s₁.put c v) S S' d e T Td c := by
  have atC := E.old inv.typed hc
  have hlt := (atC.typed inv.typed).1
  have hS : (S' c.block).at c.path = some Td.erase := by
    rw [E.shapes _ hlt, atC.shape inv.typed tyD]
  -- the new block is not a part of `c`
  have apart : ∀ {κ ρ}, (⟨s.next, κ⟩ : Addr) ≠ c.sub ρ := fun h => by
    have := congrArg Addr.block h
    exact Nat.lt_irrefl s.next (by rw [show s.next = c.block from this] at hlt ⊢; exact hlt)
  have valC : ∀ κ, (s₁.put c v).val (c.sub κ) = v.at κ := fun κ => State.put_sub hw v κ
  refine {
    H, inv, hi, ty, tyD, mutD, le, atC, around, taken
    env := E.env
    typed' := E.typed.put hS (E.fits.like le.1)
    typeC := hS
    typeN := E.typeN
    tags := fun h => by
      obtain ⟨j, z, rfl, hj⟩ := E.tags h
      exact ⟨j, z, State.put_val hw _, hj⟩
    stays := fun {p κ} hp hv hκ => ?_
    fresh := fun {a} hl hv => ?_
    old := fun {a} hac hlt => ?_
    newC := by rw [State.put_val hw]; simp
    new := fun {κ a} h => ?_
    next := fun {κ a b w} h hv hb => ?_
    full := E.full
    alone := E.alone
    emptied := fun {p} hp => ?_ }
  · have h := s₁.put_alike hac v
    refine (E.val a hlt).imp h.trans ?_
    rintro ⟨p, ρ, b, hp, hb, rfl, hu⟩
    refine ⟨p, ρ, b, hp, hb, rfl, (s₁.put_alike (fun ρ' hb' => hac (ρ ++ ρ') ?_) v).uninit_iff.2 hu⟩
    rw [hb', Addr.sub_sub]
  · rcases h with ⟨_, rfl⟩ | ⟨o, κ', he, _, _, rfl⟩
    · rw [valC]; exact E.complete
    · obtain ⟨_, w, hw', hu, _⟩ := E.boxed he
      rw [Ne, (s₁.put_alike (fun ρ => apart) v).uninit_iff, State.val, hw']
      exact hu
  · rcases h with ⟨hd, rfl⟩ | ⟨o, κ', he, hd, rfl, rfl⟩
    · rw [valC] at hv
      by_cases he : ∃ o, e = .box o
      · obtain ⟨o, rfl⟩ := he
        obtain ⟨rfl, w', hw', _⟩ := E.boxed rfl
        -- the only pointer is the box itself
        have : κ = [] := by
          rcases List.eq_nil_or_concat κ with h | ⟨κ, τ, rfl⟩
          · exact h
          · rw [List.concat_eq_append, Val.at_first] at hv; simp [Val.part] at hv
        subst this
        simp only [Val.at, Option.some.injEq] at hv
        subst hv
        simp only [Val.target, Option.some.injEq] at hb
        subst hb
        refine .inl ⟨.inr ⟨o, [], rfl, by simp, rfl, rfl⟩, fun h => ?_⟩
        rw [(s₁.put_alike (fun ρ => apart) _).none_iff, State.val, hw'] at h
        cases h
      · exact .inr (E.pointer (fun o h => he ⟨o, h⟩) hv hb)
    · obtain ⟨_, w', hw', _, hp⟩ := E.boxed he
      have hv := (s₁.put_alike (a := c) (b := ⟨s.next, κ'⟩) (fun ρ => apart) v).target hv hb
      exact .inr (hp (by simpa [State.val, hw'] using hv) hb)
  · obtain ⟨a, ha, he⟩ := E.emptied hp
    refine ⟨a, ha, ?_⟩
    by_cases hac : ∃ ρ, a = c.sub ρ
    · exact .inr hac
    · exact .inl ((s₁.put_alike (fun ρ h => hac ⟨ρ, h⟩) v).empty.2 he)
  · obtain ⟨a, ha, he⟩ := E.emptied hp
    rw [hκ, hv] at hc
    obtain ⟨b, hb, w⟩ := At.append.1 hc
    cases ha.det (E.old inv.typed hb)
    exact (w.stop he).1
  · have hv₁ : s₁.val a ≠ none := fun h => hv ((s₁.put_alike (fun ρ e => by
      rw [e] at hl; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hl)) v).none_iff.2 h)
    have hl' : a.block < s₁.next := Nat.lt_of_not_le fun h => State.val_mem hv₁ (E.typed.fresh h)
    rcases E.next with h | ⟨⟨o, he⟩, h⟩
    · rw [h] at hl'; exact absurd hl (Nat.not_le.2 hl')
    · have e₁ : a = (⟨s.next, []⟩ : Addr).sub a.path := by
        have : a.block = s.next := by omega
        rw [← this]; simp [Addr.sub]
      rw [e₁] at hv
      exact ⟨_, .inr ⟨o, a.path, he, (State.val_prefix hv).2, rfl, by simpa [Addr.sub] using e₁⟩⟩

/-- What an operand owns had values. -/
theorem Made.full' {a : Expr} {T : Ty} {s s₁ : State} {v : Val} (M : Made P a T s s₁ v) {π : List Proj} {o : Operand}
    {p : Place} {t : Ty} {κ : List Proj} {b : Addr} (ho : a.Op π o) (hp : o.place = some p) (ht : o.ty P = some t)
    (hb : At s p.var (κ ++ p.path) b) (own : (P.ty p.var).owned (κ ++ p.path) = true) : s.val b ≠ some .uninit := by
  obtain ⟨a, ha, f⟩ := M.full ho hp ht
  obtain ⟨a', ha', w⟩ := At.append.1 hb
  cases ha.det ha'
  rw [Ty.owned_append _ (Operand.ty_place ht hp).1, Bool.and_eq_true] at own
  exact fun h => f w own.2 (.inr h)

/-- A value made of operands. -/
theorem Eval.make {a : Expr} {T : Ty} {s s₁ : State} {S : Block → Ty} {v : Val} (hT : (Rvalue.make a).ty P = some T)
    (M : Made P a T s s₁ v) (typed : Typed P S s) : Eval P (.make a) T s s₁ S S v where
  env := M.moved.env
  typed := M.moved.typed typed
  shapes _ _ := rfl
  val a _ := M.moved.val a
  complete := M.complete
  next := .inl M.moved.next
  typeN h := by cases h
  boxed h := by cases h
  pointer _ {κ w b} hw hb := by
    obtain ⟨π, κ', o, p, ho, hp, rfl, h⟩ := M.pointer hw hb
    exact ⟨_, _, .op (κ := .deref :: κ') ho hp (.head _), h⟩
  full h _ hb own := by
    rcases Rvalue.make_ty hT with hT | ⟨p, rfl, ho, _⟩
    · cases h with
      | op ho hp _ =>
        obtain ⟨t, ht, _⟩ := Expr.Op.type hT ho
        exact M.full' ho hp ht hb own
    · -- no variable owns what lies behind a reference
      obtain ⟨rfl, rfl⟩ := Rvalue.Takes.src ⟨rfl, ho⟩ h
      rw [Place.owned, Ty.owned_prefix own] at ho; cases ho
  alone := M.alone
  emptied := fun ⟨_, h⟩ => M.emptied h
  fits := by rw [M.moved.next]; exact M.fits typed
  tags h := by cases h

/-- The value consists of numbers. -/
def Val.numbers : Val → Bool
  | .int _ => true
  | .pair v w => v.numbers && w.numbers
  | _ => false

theorem Val.numbers_at {v : Val} (h : v.numbers = true) {κ : List Proj} {w : Val} (hw : v.at κ = some w) :
    w.numbers = true := by
  induction κ generalizing w with
  | nil => simp only [Val.at, Option.some.injEq] at hw; exact hw ▸ h
  | cons σ κ ih =>
    simp only [Val.at, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hw⟩ := hw
    have := ih hu
    cases u <;> cases σ <;> simp_all [Val.part, Val.numbers]

/-- Numbers point nowhere. -/
theorem Eval.numbers {e : Rvalue} {T : Ty} {s s₁ : State} {S : Block → Ty} (typed : Typed P S s) (M : Moved P e.Moves s s₁)
    (he : ∀ {p}, e.Moves p → ∃ a, At s p.var p.path a ∧ s₁.empty a) (hb : ∀ o, e ≠ .box o)
    (src : ∀ {κ x τ}, ¬ e.Src κ x τ) (op : ∀ {π o}, ¬ e.Op π o) {v : Val} (hv : v.numbers = true)
    (fits : Fits S s₁.next v T.erase)
    (tags : ∀ {p vs}, e = .tag p vs → ∃ j z, v = .int z ∧ vs[j]? = some z ∧ Variant s p vs.length j) :
    Eval P e T s s₁ S S v := by
  exact {
    env := M.env
    typed := M.typed typed
    shapes := fun _ _ => rfl
    val := fun a _ => M.val a
    complete := fun h => by cases Val.numbers_at hv h
    next := .inl M.next
    typeN := fun h => absurd h (hb _)
    boxed := fun h => absurd h (hb _)
    pointer := fun _ _ w _ h h' => by have := Val.numbers_at hv h; cases w <;> simp_all [Val.numbers, Val.target]
    full := fun h => absurd h src
    alone := fun h => absurd h op
    emptied := he
    fits
    tags }

/-- `Box::new` puts the value into a new block. -/
theorem Eval.box {o : Operand} {T : Ty} {s s₀ : State} {S : Block → Ty} {v : Val} (hT : o.ty P = some T)
    (M : Made P (.op o) T s s₀ v) (typed : Typed P S s) :
    Eval P (.box o) (.box T) s { s₀ with mem := fun b => if b = s₀.next then some v else s₀.mem b, next := s₀.next + 1 }
      S (fun b => if b = s.next then T.erase else S b) (.box s₀.next) := by
  have hn := M.moved.next
  have typed₀ := M.moved.typed typed
  have shapes : ∀ b, b < s.next → (if b = s.next then T.erase else S b) = S b := fun b h => by
    simp [Nat.ne_of_lt h]
  have mono : ∀ {v t}, Fits S s₀.next v t →
      Fits (fun b => if b = s.next then T.erase else S b) (s₀.next + 1) v t :=
    fun h => h.mono (Nat.le_succ _) fun b hb => shapes b (hn ▸ hb)
  -- old blocks are as they were
  have same : ∀ a : Addr, a.block < s.next →
      State.val { s₀ with mem := fun b => if b = s₀.next then some v else s₀.mem b, next := s₀.next + 1 } a = s₀.val a :=
    fun a h => by simp only [State.val, if_neg (show a.block ≠ s₀.next by omega)]
  refine {
    env := M.moved.env
    typed := ⟨fun {x b} h => ?_, fun {b} h => ?_, fun {b w} h => ?_⟩
    shapes
    val := fun a ha => ?_
    complete := fun {κ} h => ?_
    next := .inr ⟨⟨o, rfl⟩, by rw [hn]⟩
    typeN := fun _ => ⟨T, rfl, by simp⟩
    boxed := fun {o'} he => ⟨by rw [hn], v, by simp [hn], M.complete, fun {κ u b} hu hb => ?_⟩
    pointer := fun h => absurd rfl (h o)
    full := fun {κ x τ t a} h _ hb own => ?_
    alone := fun {π₁ π₂ p q} h₁ h₂ hne => absurd (h₁.1.trans h₂.1.symm) hne
    emptied := fun {p} h => ?_
    fits := ⟨Nat.lt_succ_self _, by simp [Ty.erase, hn]⟩
    tags := fun h => by cases h }
  · have ⟨h₁, h₂⟩ := typed₀.env h
    exact ⟨Nat.lt_succ_of_lt h₁, by rw [shapes b (hn ▸ h₁), h₂]⟩
  · have h : s₀.next + 1 ≤ b := h
    simp only [if_neg (show b ≠ s₀.next by omega)]
    exact typed₀.fresh (by omega)
  · by_cases hb : b = s₀.next
    · subst hb
      simp only [if_true, Option.some.injEq] at h
      subst h
      show Fits _ (s₀.next + 1) v (if s₀.next = s.next then T.erase else S s₀.next)
      rw [if_pos hn]; exact mono (by rw [hn]; exact M.fits typed)
    · simp only [if_neg hb] at h
      have hlt : b < s.next := Nat.lt_of_not_le fun h' => by rw [typed₀.fresh (hn ▸ h')] at h; cases h
      show Fits _ (s₀.next + 1) w (if b = s.next then T.erase else S b)
      rw [shapes b hlt]; exact mono (typed₀.fits h)
  · rw [same a ha]
    refine (M.moved.val a).imp_right ?_
    rintro ⟨p, ρ, b, ⟨π, hp⟩, hb, rfl, hu⟩
    cases hp
    exact ⟨p, ρ, b, ⟨_, rfl, rfl⟩, hb, rfl, by rw [same b ha]; exact hu⟩
  · rcases List.eq_nil_or_concat κ with rfl | ⟨κ, τ, rfl⟩
    · simp [Val.at] at h
    · rw [List.concat_eq_append, Val.at_first] at h; simp [Val.part] at h
  · obtain ⟨π, κ', o', p, ho, hp, rfl, h⟩ := M.pointer hu hb
    cases ho
    exact ⟨_, _, by simpa using Rvalue.Src.op (e := .box o) (κ := .deref :: κ') ⟨rfl, rfl⟩ hp (.head _), h⟩
  · cases h with
    | op ho hp _ => obtain ⟨_, rfl⟩ := ho; exact M.full' .op hp hT hb own
  · obtain ⟨_, _, rfl⟩ := h
    obtain ⟨a, ha, he⟩ := M.emptied .op
    exact ⟨a, ha, by rw [State.empty, same a (ha.typed typed).1]; exact he⟩

/-- Borrowing a place. -/
theorem Eval.borrow {r : Region} {m : Mut} {p : Place} {u : Ty} {s : State} {S : Block → Ty} {a : Addr} {v : Val}
    (hu : (P.ty p.var).at p.path = some u) (typed : Typed P S s) (h : s.load P p = .ok (a, v)) :
    Eval P (.ref r m p) (.ref r m u) s s S S (.ref a) := by
  obtain ⟨ha, hv, hc⟩ := load_ok h
  have only : ∀ {κ w}, (Val.ref a).at κ = some w → κ = [] ∧ w = .ref a := by
    intro κ w h
    rcases List.eq_nil_or_concat κ with rfl | ⟨κ, τ, rfl⟩
    · exact ⟨rfl, by simpa [Val.at] using h.symm⟩
    · rw [List.concat_eq_append, Val.at_first] at h; simp [Val.part] at h
  refine {
    env := rfl
    typed
    shapes := fun _ _ => rfl
    val := fun _ _ => .inl (.refl _)
    complete := fun h => by cases (only h).2
    next := .inl rfl
    typeN := fun h => by cases h
    boxed := fun h => by cases h
    pointer := fun _ κ w b h h' => ?_
    full := fun {κ x τ t b} h _ hb own => ?_
    alone := fun h => by cases h
    emptied := fun h => by obtain ⟨_, h⟩ := h; cases h
    fits := ⟨(ha.typed typed).1, m, u.erase, ha.shape typed hu, by simp [Ty.erase]⟩
    tags := fun h => by cases h }
  · obtain ⟨rfl, rfl⟩ := only h
    cases h'
    exact ⟨_, _, .ref (κ := []), ha⟩
  · cases h with
    | op ho => cases ho
    | ref =>
      obtain ⟨a', ha', w⟩ := At.append.1 hb
      cases ha.det ha'
      rw [Ty.owned_append _ hu, Bool.and_eq_true] at own
      obtain ⟨_, w, hw, h⟩ := check_ok hv hc ((own_iff typed (ha.shape typed hu) w).1 own.2)
      rw [hw]; rintro ⟨⟩; exact check_value h rfl

/-- The number for a variant is that of the variant in which the enum is. -/
theorem tag_ok {s : State} {p : Place} {vs : List Int} {z : Int} (h : s.tag P p vs = .ok z) :
    ∃ j, vs[j]? = some z ∧ Variant s p vs.length j := by
  match vs with
  | [] => cases h
  | [n] => cases h; exact ⟨0, rfl, fun i hi => by simp at hi, fun h => by simp at h⟩
  | n :: m :: ns =>
    simp only [State.tag, bind_ok] at h
    obtain ⟨a, ha, w, hw, h⟩ := h
    have ha := addr_ok ha
    have hw := read_ok.1 hw
    cases w with
    | left w =>
      cases h
      exact ⟨0, rfl, fun i hi => by simp at hi, fun _ => ⟨a, w, ha, hw⟩⟩
    | right w =>
      obtain ⟨j, hj, hv⟩ := tag_ok h
      have e : ∀ i, List.replicate (i + 1) Proj.right ++ p.path = List.replicate i .right ++ .right :: p.path := by
        intro i; rw [List.replicate_succ', List.append_assoc]; rfl
      refine ⟨j + 1, hj, fun i hi => ?_, fun hl => ?_⟩
      · cases i with
        | zero => exact ⟨a, w, ha, hw⟩
        | succ i => rw [e]; exact hv.1 i (by omega)
      · rw [e]; exact hv.2 (by simpa using hl)
    | _ => cases h
termination_by vs.length

/-- What evaluating a right-hand side gives. -/
theorem rvalue_eval {e : Rvalue} {s s₁ : State} {S : Block → Ty} (typed : Typed P S s) {v : Val} {T : Ty}
    (hT : e.ty P = some T) (h : s.rvalue P e = .ok (v, s₁)) : ∃ S', Eval P e T s s₁ S S' v := by
  cases e with
  | make a => exact ⟨S, .make hT (make_ok hT typed h) typed⟩
  | input =>
    simp only [State.rvalue, Except.ok.injEq, Prod.mk.injEq] at h
    simp only [Rvalue.ty, Option.some.injEq] at hT
    obtain ⟨rfl, rfl⟩ := h
    subst hT
    refine ⟨S, .numbers (e := .input) (s₁ := { s with inputs := s.inputs.tail }) typed
      ⟨rfl, rfl, fun h => ⟨h.env, h.fresh, h.fits⟩, fun a => .inl (.refl _)⟩ ?_ (by simp) ?_ ?_ rfl rfl (by simp)⟩
    · rintro p ⟨_, h⟩; cases h
    · intro κ x τ h; cases h with | op h => cases h
    · intro π o h; cases h
  | tag p values =>
    simp only [Rvalue.ty] at hT
    split at hT <;> simp only [reduceCtorEq, Option.some.injEq] at hT
    subst hT
    simp only [State.rvalue, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨z, hz, rfl, rfl⟩ := h
    refine ⟨S, .numbers (e := .tag p values) typed (.refl _ _) ?_ (by simp) ?_ ?_ rfl rfl fun h => ?_⟩
    · rintro p ⟨_, h⟩; cases h
    · intro κ x τ h; cases h with | op h => cases h
    · intro π o h; cases h
    · cases h; obtain ⟨j, hj⟩ := tag_ok hz; exact ⟨j, z, rfl, hj⟩
  | compute a two =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T', hT, rfl⟩ := hT
    simp only [State.rvalue, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨w, s₂⟩, h₁, rfl, rfl⟩ := h
    have M := expr_ok hT typed h₁
    have emptied : ∀ {p}, (Rvalue.compute a two).Moves p → ∃ b, At s p.var p.path b ∧ s₂.empty b :=
      fun ⟨_, h⟩ => M.emptied h
    refine ⟨S, ?_⟩
    refine Eval.numbers (e := .compute a two) (s₁ := { s₂ with inputs := s₂.inputs.tail.tail }) typed
      ⟨M.moved.env, M.moved.next, fun h => ?_, M.moved.val⟩ emptied (by simp) ?_ ?_ (by cases two <;> rfl) ?_ (by simp)
    · have t := M.moved.typed h; exact ⟨t.env, t.fresh, t.fits⟩
    · intro κ x τ h; cases h with | op h => cases h
    · intro π o h; cases h
    · cases two
      · rfl
      · exact ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
  | box o =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.rvalue, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨w, s₀⟩, h₁, rfl, rfl⟩ := h
    exact ⟨_, .box hT (.op hT typed h₁) typed⟩
  | ref r m p =>
    obtain ⟨u, hu, rfl, _⟩ := Rvalue.ref_type hT
    simp only [State.rvalue, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨a, w⟩, h₁, rfl, rfl⟩ := h
    exact ⟨S, .borrow hu typed h₁⟩

end Safety
