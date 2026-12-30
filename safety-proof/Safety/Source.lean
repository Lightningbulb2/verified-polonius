/-
# Where a new value leads

The right-hand side `e` of an assignment puts a value together from places that it mentions. A path that goes through a
pointer in this value therefore leads to where another one led before, its source: after `d = (move x, &mut *y)`, the
source of `*d.0` is `*x`, and that of `*d.1` is `*y`.

This file has the properties of sources that follow from the program alone. Here the accesses and the relations
between lifetimes that rustc generates for `e` are needed.
-/
import Safety.Invariant

namespace Safety

variable {P : System}

theorem Place.overlaps_iff {p q : Place} : p.overlaps q = true ↔
    p.var = q.var ∧ (p.path <:+ q.path ∨ q.path <:+ p.path) := by
  simp [Place.overlaps, List.isSuffixOf_iff_suffix]

theorem Program.filled_iff {P : Program} {p : Place} {n : Node} : P.filled p n = true ↔
    ∃ e n', P.code n = some (.assign p (.make e) n') ∧ e.moves = true := by
  unfold Program.filled
  split
  · next q e n' h =>
    simp only [h, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Instr.assign.injEq, Rvalue.make.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨e, n', ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩
  · next h => simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; exact fun e n' h' => absurd h' (h p e n')

/-! ## Operands and sources -/

def Operand.place : Operand → Option Place
  | .const _ => none
  | .copy p | .move p => some p

/-- The operand `o` is put at the end of the path `π` in the value of the expression. -/
inductive Expr.Op : Expr → List Proj → Operand → Prop
  | op {o} : Expr.Op (.op o) [] o
  | fst {a b π o} : Expr.Op a π o → Expr.Op (.pair a b) (π ++ [.fst]) o
  | snd {a b π o} : Expr.Op b π o → Expr.Op (.pair a b) (π ++ [.snd]) o
  | left {a u π o} : Expr.Op a π o → Expr.Op (.left a u) (π ++ [.left]) o
  | right {t b π o} : Expr.Op b π o → Expr.Op (.right t b) (π ++ [.right]) o

def Rvalue.Op : Rvalue → List Proj → Operand → Prop
  | .make e, π, o => e.Op π o
  | .box o, π, o' => π = [.deref] ∧ o' = o
  | _, _, _ => False

/-- To evaluate `e` moves the value out of `p`. -/
def Rvalue.Moves : Rvalue → Place → Prop
  | .compute a _, p => ∃ π, a.Op π (.move p)
  | e, p => ∃ π, e.Op π (.move p)

/-- The path `κ` in the value of `e` leads to where `(x, τ)` was before. -/
inductive Rvalue.Src : Rvalue → List Proj → Var → List Proj → Prop
  | op {e π o p κ} : Rvalue.Op e π o → o.place = some p → .deref ∈ κ → Rvalue.Src e (κ ++ π) p.var (κ ++ p.path)
  | ref {r m p κ} : Rvalue.Src (.ref r m p) (κ ++ [.deref]) p.var (κ ++ p.path)

/-- The path `κ` in the value of `e`, which is written to `c`, leads to a new address `a`: it stays in the value, or
in the new block `m` of `Box::new`. -/
def New (e : Rvalue) (c : Addr) (m : Block) (κ : List Proj) (a : Addr) : Prop :=
  (.deref ∉ κ ∧ a = c.sub κ) ∨ ∃ o κ', e = .box o ∧ .deref ∉ κ' ∧ κ = κ' ++ [.deref] ∧ a = ⟨m, κ'⟩

/-- No path goes on from one operand to another. -/
theorem Expr.Op.unique {e : Expr} {π₁ π₂ κ₁ κ₂ : List Proj} {o₁ o₂ : Operand} (h₁ : e.Op π₁ o₁) (h₂ : e.Op π₂ o₂)
    (h : κ₁ ++ π₁ = κ₂ ++ π₂) : κ₁ = κ₂ ∧ π₁ = π₂ ∧ o₁ = o₂ := by
  have last : ∀ {π π' : List Proj} {σ τ : Proj}, κ₁ ++ (π ++ [σ]) = κ₂ ++ (π' ++ [τ]) →
      κ₁ ++ π = κ₂ ++ π' ∧ σ = τ := fun h => by
    rw [← List.append_assoc, ← List.append_assoc] at h
    have := List.append_inj' h rfl
    exact ⟨this.1, by simpa using this.2⟩
  induction h₁ generalizing π₂ with
  | op => cases h₂; exact ⟨by simpa using h, rfl, rfl⟩
  | fst _ ih | snd _ ih | left _ ih | right _ ih =>
    cases h₂ <;> have h := last h <;> simp only [reduceCtorEq, and_false, and_true] at h
    next h₂ => obtain ⟨rfl, rfl, rfl⟩ := ih h₂ h; exact ⟨rfl, rfl, rfl⟩

theorem Rvalue.Op.unique {e : Rvalue} {π₁ π₂ κ₁ κ₂ : List Proj} {o₁ o₂ : Operand} (h₁ : e.Op π₁ o₁) (h₂ : e.Op π₂ o₂)
    (h : κ₁ ++ π₁ = κ₂ ++ π₂) : κ₁ = κ₂ ∧ π₁ = π₂ ∧ o₁ = o₂ := by
  cases e with
  | make e => exact Expr.Op.unique h₁ h₂ h
  | box o =>
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨List.append_cancel_right h, rfl, rfl⟩
  | ref | compute | tag | input => cases h₁

theorem Rvalue.Src.unique {e : Rvalue} {κ : List Proj} {x x' : Var} {τ τ' : List Proj} (h₁ : e.Src κ x τ)
    (h₂ : e.Src κ x' τ') : x = x' ∧ τ = τ' := by
  generalize hκ : κ = κ' at h₂
  cases h₁ with
  | op h₁ hp₁ _ =>
    cases h₂ with
    | op h₂ hp₂ _ =>
      obtain ⟨rfl, _, rfl⟩ := h₁.unique h₂ hκ
      cases hp₁.symm.trans hp₂; exact ⟨rfl, rfl⟩
    | ref => cases h₁
  | ref =>
    cases h₂ with
    | op h₂ => cases h₂
    | ref => cases List.append_cancel_right hκ; exact ⟨rfl, rfl⟩

theorem Rvalue.Src.step {e : Rvalue} {κ : List Proj} {x : Var} {τ : List Proj} (h : e.Src κ x τ) (σ : Proj) :
    e.Src (σ :: κ) x (σ :: τ) := by
  cases h with
  | op h hp hd => exact .op (κ := σ :: _) h hp (.tail _ hd)
  | ref => exact .ref (κ := σ :: _)

theorem Rvalue.Src.deref {e : Rvalue} {κ : List Proj} {x : Var} {τ : List Proj} (h : e.Src κ x τ) : .deref ∈ κ := by
  cases h with
  | op _ _ hd => exact List.mem_append_left _ hd
  | ref => simp

/-- A path in the new value has no source. -/
theorem New.no_src {e : Rvalue} {c a : Addr} {m : Block} {κ : List Proj} (h : New e c m κ a) {x : Var}
    {τ : List Proj} (h' : e.Src κ x τ) : False := by
  rcases h with ⟨h, _⟩ | ⟨o, κ', rfl, h, rfl, _⟩
  · exact h h'.deref
  · generalize hκ : κ' ++ [Proj.deref] = κ at h'
    cases h' with
    | op ho _ hd =>
      obtain ⟨rfl, _⟩ := ho
      cases List.append_cancel_right hκ; exact h hd

theorem New.inj {e : Rvalue} {c a : Addr} {m : Block} (hc : c.block ≠ m) {κ₁ κ₂ : List Proj}
    (h₁ : New e c m κ₁ a) (h₂ : New e c m κ₂ a) : κ₁ = κ₂ := by
  rcases h₁ with ⟨_, rfl⟩ | ⟨o, κ, _, _, rfl, rfl⟩ <;> rcases h₂ with ⟨_, h⟩ | ⟨o', κ', _, _, rfl, h⟩
  · exact Addr.sub_inj h
  · exact absurd (congrArg Addr.block h) hc
  · exact absurd (congrArg Addr.block h).symm hc
  · simp only [Addr.mk.injEq, true_and] at h; rw [h]

theorem New.nil {e : Rvalue} {c : Addr} {m : Block} : New e c m [] c := .inl ⟨by simp, rfl⟩

theorem New.part {e : Rvalue} {c a : Addr} {m : Block} {κ : List Proj} (h : New e c m κ a) {σ : Proj}
    (hσ : σ ≠ .deref) : New e c m (σ :: κ) (a.sub [σ]) := by
  rcases h with ⟨h, rfl⟩ | ⟨o, κ', rfl, h, rfl, rfl⟩
  · exact .inl ⟨by simp [h, hσ.symm], by rw [Addr.sub_sub]; rfl⟩
  · exact .inr ⟨o, σ :: κ', rfl, by simp [h, hσ.symm], rfl, rfl⟩

/-! ## Types of operands -/

theorem Ty.isCopy_nth {d : Ty} {i : Nat} (h : d.isCopy = true) : (d.nth i).isCopy = true := by
  induction d generalizing i with
  | pair t u _ ih =>
    simp only [Ty.isCopy, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2
  | _ => rfl

theorem Ty.isCopy_close {t d : Ty} (h : t.isCopy = true) (hd : d.isCopy = true) : (t.close d).isCopy = true := by
  induction t with
  | ref r m t _ => cases m <;> simp_all [Ty.close, Ty.isCopy]
  | _ => simp_all [Ty.close, Ty.isCopy]

theorem Ty.isCopy_unfold {t : Ty} (h : t.isCopy = true) : t.unfold.isCopy = true := by
  rcases Ty.unfold_cases t with h' | ⟨d, i, rfl, h', _⟩ <;> rw [h']
  · exact h
  · exact Ty.isCopy_close (Ty.isCopy_nth h) h

/-- What consists of numbers and shared references has only such parts. -/
theorem Ty.isCopy_at {t u : Ty} {ρ : List Proj} (h : t.isCopy = true) (hu : t.at ρ = some u) (hd : .deref ∉ ρ) :
    u.isCopy = true := by
  induction ρ generalizing u with
  | nil => simp only [Ty.at, Option.some.injEq] at hu; rwa [← hu]
  | cons σ ρ ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at hu
    obtain ⟨v, hv, hu⟩ := hu
    simp only [List.mem_cons, not_or] at hd
    have := Ty.isCopy_unfold (ih hv hd.2)
    rcases Ty.proj_cases hu with ⟨rfl, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact (hd.1 rfl).elim
    all_goals simp only [h, Ty.isCopy, Bool.and_eq_true] at this
    · exact this.1
    · exact this.2
    · exact this.1
    · exact this.2

/-- A copied value gives no right to change anything. -/
theorem Ty.isCopy_mutable {t u : Ty} {κ : List Proj} (h : t.isCopy = true) (hu : t.at κ = some u) (hd : .deref ∈ κ) :
    t.mutable κ = false := by
  induction κ generalizing u with
  | nil => cases hd
  | cons σ κ ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at hu
    obtain ⟨v, hv, hu⟩ := hu
    by_cases hd' : .deref ∈ κ
    · simp [Ty.mutable, ih hv hd']
    · obtain rfl : σ = .deref := ((List.mem_cons.1 hd).resolve_right hd').symm
      have := Ty.isCopy_at h hv hd'
      rcases Ty.proj_deref hu with rfl | ⟨r, m, rfl⟩
      · cases this
      · cases m
        · exact Ty.not_mutable hv .deref []
        · cases this

theorem Operand.ty_place {o : Operand} {t : Ty} {p : Place} (h : o.ty P = some t) (hp : o.place = some p) :
    (P.ty p.var).at p.path = some t ∧
      ((o = .move p ∧ (P.ty p.var).owned p.path = true) ∨ (o = .copy p ∧ t.isCopy = true)) := by
  cases o <;> simp only [Operand.place, reduceCtorEq, Option.some.injEq] at hp <;> subst hp
  · simp only [Operand.ty, Option.filter_eq_some_iff] at h
    exact ⟨h.1, .inr ⟨rfl, h.2⟩⟩
  · simp only [Operand.ty] at h
    split at h
    · next h' => exact ⟨h, .inl ⟨rfl, h'⟩⟩
    · cases h

theorem Expr.Op.type {e : Expr} {T : Ty} (h : e.ty P = some T) {π : List Proj} {o : Operand} (ho : e.Op π o) :
    ∃ t, o.ty P = some t ∧ T.at π = some t ∧ T.owned π = true := by
  induction ho generalizing T with
  | op => exact ⟨T, h, rfl, rfl⟩
  | fst _ ih | snd _ ih | left _ ih | right _ ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    first
    | obtain ⟨u, hu, v, hv, rfl⟩ := h
    | obtain ⟨u, hu, rfl⟩ := h
    first
    | obtain ⟨t, h₁, h₂, h₃⟩ := ih hu
      exact ⟨t, h₁, by rw [Ty.at_append _ (u := u) (by rfl)]; exact h₂, by rw [Ty.owned_append _ (u := u) (by rfl), h₃]; rfl⟩
    | obtain ⟨t, h₁, h₂, h₃⟩ := ih hv
      exact ⟨t, h₁, by rw [Ty.at_append _ (u := v) (by rfl)]; exact h₂, by rw [Ty.owned_append _ (u := v) (by rfl), h₃]; rfl⟩

/-- The type of a place that the new value comes from. What is not copied belongs to a variable, or `e` takes it from
behind a `&mut`. -/
theorem Rvalue.Op.type {e : Rvalue} {T : Ty} (h : e.ty P = some T) {π : List Proj} {o : Operand} (ho : e.Op π o)
    {p : Place} (hp : o.place = some p) : ∃ t, (P.ty p.var).at p.path = some t ∧ T.at π = some t ∧ T.owned π = true ∧
      ((o = .move p ∧ (P.ty p.var).mutable p.path = true ∧ ((P.ty p.var).owned p.path = true ∨ e.Takes P p)) ∨
        (o = .copy p ∧ t.isCopy = true)) := by
  have key : ∀ {t}, o.ty P = some t → (P.ty p.var).at p.path = some t ∧
      ((o = .move p ∧ (P.ty p.var).mutable p.path = true ∧ ((P.ty p.var).owned p.path = true ∨ e.Takes P p)) ∨
        (o = .copy p ∧ t.isCopy = true)) := fun h =>
    (Operand.ty_place h hp).imp_right (·.imp_left fun h => ⟨h.1, Ty.owned_mutable h.2, .inl h.2⟩)
  cases e with
  | make a =>
    rcases Rvalue.make_ty h with h | ⟨q, rfl, own, hm, h⟩
    · obtain ⟨t, h₁, h₂, h₃⟩ := Expr.Op.type h ho
      exact ⟨t, (key h₁).1, h₂, h₃, (key h₁).2⟩
    · cases ho
      cases hp
      exact ⟨T, h, rfl, rfl, .inl ⟨rfl, hm, .inr ⟨rfl, own⟩⟩⟩
  | box o =>
    obtain ⟨rfl, rfl⟩ := ho
    simp only [Rvalue.ty, Option.map_eq_some_iff] at h
    obtain ⟨t, h, rfl⟩ := h
    exact ⟨t, (key h).1, rfl, rfl, (key h).2⟩
  | ref | compute | tag | input => cases ho

theorem Rvalue.ref_type {r : Region} {m : Mut} {p : Place} {T : Ty} (h : (Rvalue.ref r m p).ty P = some T) :
    ∃ u, (P.ty p.var).at p.path = some u ∧ T = .ref r m u ∧ (m = .mut → (P.ty p.var).mutable p.path = true) := by
  cases m <;> simp only [Rvalue.ty] at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h; exact ⟨u, hu, rfl, by simp⟩
  · split at h
    · next hm =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h; exact ⟨u, hu, rfl, fun _ => hm⟩
    · cases h

theorem Expr.Op.uses {e : Expr} {π : List Proj} {o : Operand} (h : e.Op π o) :
    (∀ p ∈ o.places, p ∈ e.places) ∧ ∀ a ∈ o.accesses, a ∈ e.accesses := by
  induction h with
  | op => exact ⟨fun _ h => h, fun _ h => h⟩
  | fst _ ih => exact ⟨fun x h => List.mem_append_left _ (ih.1 x h), fun a h => List.mem_append_left _ (ih.2 a h)⟩
  | snd _ ih => exact ⟨fun x h => List.mem_append_right _ (ih.1 x h), fun a h => List.mem_append_right _ (ih.2 a h)⟩
  | left _ ih | right _ ih => exact ih

theorem Rvalue.Op.uses {e : Rvalue} {π : List Proj} {o : Operand} (h : e.Op π o) :
    (∀ p ∈ o.places, p ∈ e.places) ∧ ∀ a ∈ o.accesses, a ∈ e.accesses := by
  cases e with
  | make e => exact Expr.Op.uses h
  | box o => obtain ⟨_, rfl⟩ := h; exact ⟨fun _ h => h, fun _ h => h⟩
  | ref | compute | tag | input => cases h

theorem Operand.place_uses {o : Operand} {p : Place} (h : o.place = some p) :
    p ∈ o.places ∧ ∃ b, (⟨p, .deep, b⟩ : Access) ∈ o.accesses ∧ (o = .move p → b = true) := by
  cases o <;> simp only [Operand.place, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact ⟨by simp [Operand.places], false, by simp [Operand.accesses], by simp⟩
  · exact ⟨by simp [Operand.places], true, by simp [Operand.accesses], fun _ => rfl⟩

/-- What is moved away is written. It belongs to its variable, or `e` takes it from behind a `&mut`. -/
theorem Rvalue.Moves.spec {e : Rvalue} {T : Ty} (hT : e.ty P = some T) {p : Place} (h : e.Moves p) :
    (⟨p, .deep, true⟩ : Access) ∈ e.accesses ∧ (P.ty p.var).mutable p.path = true ∧
      (∃ t, (P.ty p.var).at p.path = some t) ∧ (p.owned P = true ∨ e.Takes P p) := by
  have op : ∀ {π}, e.Op π (.move p) → (⟨p, .deep, true⟩ : Access) ∈ e.accesses ∧
      (P.ty p.var).mutable p.path = true ∧ (∃ t, (P.ty p.var).at p.path = some t) ∧ (p.owned P = true ∨ e.Takes P p) :=
    fun h => by
      obtain ⟨t, ht, _, _, h'⟩ := h.type hT rfl
      obtain ⟨_, hm, own⟩ := h'.resolve_right (by simp)
      exact ⟨h.uses.2 _ (by simp [Operand.accesses]), hm, ⟨t, ht⟩, own⟩
  cases e with
  | compute a two =>
    obtain ⟨π, h⟩ := h
    simp only [Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T', hT, _⟩ := hT
    have ⟨t, ht, _⟩ := Expr.Op.type hT h
    have ⟨h₁, h₂⟩ := Operand.ty_place ht (p := p) rfl
    have own := (h₂.resolve_right (by simp)).2
    exact ⟨h.uses.2 _ (by simp [Operand.accesses]), Ty.owned_mutable own, ⟨t, h₁⟩, .inl own⟩
  | make | box | ref | tag | input => obtain ⟨π, h⟩ := h; exact op h

section takes
variable {e : Rvalue} {p : Place} (h : e.Takes P p)
include h

theorem Rvalue.Takes.moves : e.Moves p := by obtain ⟨rfl, _⟩ := h; exact ⟨[], .op⟩

theorem Rvalue.Takes.places : p ∈ e.places := by
  obtain ⟨rfl, _⟩ := h; simp [Rvalue.places, Expr.places, Operand.places]

theorem Rvalue.Takes.unique {q : Place} (hq : e.Moves q) : p = q := by
  obtain ⟨rfl, _⟩ := h; obtain ⟨_, hq⟩ := hq; cases hq; rfl

theorem Rvalue.Takes.type {T : Ty} (hT : e.ty P = some T) : (P.ty p.var).at p.path = some T ∧
    (P.ty p.var).mutable p.path = true := by
  obtain ⟨rfl, own⟩ := h
  rcases Rvalue.make_ty hT with h | ⟨q, hq, _, hm, h⟩
  · have := (Operand.ty_place h (p := p) rfl).2.resolve_right (by simp)
    rw [Place.owned, this.2] at own; cases own
  · cases hq; exact ⟨h, hm⟩

theorem Rvalue.Takes.src {κ : List Proj} {x : Var} {τ : List Proj} (hs : e.Src κ x τ) : x = p.var ∧ τ = κ ++ p.path := by
  obtain ⟨rfl, _⟩ := h
  cases hs with
  | op ho hp _ => cases ho; cases hp; exact ⟨rfl, by simp⟩

end takes

theorem Rvalue.taken_ok {e : Rvalue} {d : Place} {n : Node}
    (h : ((e.taken P).all fun q => !d.overlaps q && P.filled q n) = true) {p : Place} (tk : e.Takes P p) :
    d.overlaps p = false ∧ P.filled p n = true := by
  rw [Rvalue.taken_iff.2 tk] at h; simpa using h

/-! ## Properties of sources -/

/-- A borrow may not last longer than the references that it goes through. -/
theorem Ty.reborrow_mem {t u : Ty} {r a : Region} {w : Mut} {ν ρ : List Proj} (hr : t.at ρ = some (.ref a w u))
    (hu : u.mutable ν = true) : (a, r) ∈ t.reborrow r (ν ++ .deref :: ρ) := by
  induction ν with
  | nil => simp only [List.nil_append, Ty.reborrow, hr]; cases w <;> simp
  | cons σ ν ih =>
    have ih := ih (Ty.mutable_prefix (ρ := [σ]) hu)
    simp only [List.cons_append, Ty.reborrow]
    split
    · next b v hb =>
      rw [show ν ++ .deref :: ρ = ν ++ [.deref] ++ ρ by simp, Ty.at_append _ hr,
        Ty.at_append (t := .ref a w u) (u := u) ν rfl] at hb
      have := Ty.not_mutable hb σ []
      rw [List.nil_append, hu] at this; cases this
    · exact .tail _ ih
    · exact ih

namespace Rvalue.Src

variable {n n' : Node} {d : Place} {e : Rvalue} {T : Ty} (hT : e.ty P = some T) {κ : List Proj} {x : Var}
  {τ : List Proj} (h : e.Src κ x τ) {t : Ty} (ht : T.at κ = some t)
include hT h ht

theorem type : (P.ty x).at τ = some t := by
  cases h with
  | op ho hp _ =>
    have ⟨u, hu, hπ, _⟩ := ho.type hT hp
    rw [Ty.at_append _ hu, ← Ty.at_append _ hπ, ht]
  | ref =>
    obtain ⟨u, hu, rfl, _⟩ := Rvalue.ref_type hT
    rw [Ty.at_append _ hu, ← Ty.at_append (t := .ref _ _ u) (π := [.deref]) _ rfl, ht]

omit h ht in
/-- Only a move gives the right to change something. -/
theorem moved {π κ : List Proj} {t : Ty} {o : Operand} {p : Place} (ho : e.Op π o) (hp : o.place = some p) (hd : .deref ∈ κ)
    (ht : T.at (κ ++ π) = some t) (hm : T.mutable (κ ++ π) = true ∨ (P.ty p.var).mutable (κ ++ p.path) = true) :
    o = .move p ∧ (P.ty p.var).mutable p.path = true ∧ ((P.ty p.var).owned p.path = true ∨ e.Takes P p) := by
  have ⟨u, h₁, hπ, _, h₂⟩ := ho.type hT hp
  refine h₂.resolve_right fun ⟨_, h₂⟩ => ?_
  rw [Ty.at_append _ hπ] at ht
  rw [Ty.mutable_append _ hπ, Ty.mutable_append _ h₁, Ty.isCopy_mutable h₂ ht hd] at hm
  simp at hm

theorem mutS (hm : T.mutable κ = true) : (P.ty x).mutable τ = true := by
  cases h with
  | op ho hp hd =>
    have ⟨_, hm', _⟩ := moved hT ho hp hd ht (.inl hm)
    have ⟨u, hu, hπ, _⟩ := ho.type hT hp
    rw [Ty.mutable_append _ hπ, Bool.and_eq_true] at hm
    rw [Ty.mutable_append _ hu, hm', hm.2]; rfl
  | @ref r m p κ =>
    obtain ⟨u, hu, rfl, hp⟩ := Rvalue.ref_type hT
    rw [Ty.mutable_append (t := .ref r m u) (π := [.deref]) (u := u) _ rfl, Bool.and_eq_true] at hm
    have : m = .mut := by cases m <;> simp_all [Ty.mutable, Ty.at]
    rw [Ty.mutable_append _ hu, hp this, hm.2]; rfl

/-- Only a move gives away a box. -/
theorem owned (hm : T.mutable κ = true) (hv : T.viaMut κ = false) :
    (P.ty x).owned τ = true ∨ ∃ p, e.Takes P p ∧ x = p.var ∧ τ = κ ++ p.path := by
  cases h with
  | op ho hp hd =>
    have ⟨h', _, own⟩ := moved hT ho hp hd ht (.inl hm)
    rcases own with own | tk
    · have ⟨u, hu, hπ, _⟩ := ho.type hT hp
      rw [Ty.mutable_append _ hπ, Bool.and_eq_true] at hm
      rw [Ty.viaMut_append _ hπ, Bool.or_eq_false_iff] at hv
      rw [Ty.owned_append _ hu, own, Ty.owned_of_not_viaMut hm.2 hv.2]; exact .inl rfl
    · obtain ⟨rfl, _⟩ := id tk
      cases ho
      exact .inr ⟨_, tk, rfl, by simp⟩
  | @ref r m p κ =>
    obtain ⟨u, hu, rfl, hp⟩ := Rvalue.ref_type hT
    rw [Ty.mutable_append (t := .ref r m u) (π := [.deref]) (u := u) _ rfl, Bool.and_eq_true] at hm
    rw [Ty.viaMut_append (t := .ref r m u) (π := [.deref]) (u := u) _ rfl, Bool.or_eq_false_iff] at hv
    cases m <;> simp_all [Ty.mutable, Ty.viaMut, Ty.at]

omit ht in
/-- Two paths with the same source, which one of them may change, are the same: nothing is moved twice. -/
theorem same_path (alone : ∀ {π₁ π₂ p q}, e.Op π₁ (.move p) → e.Op π₂ (.move q) → π₁ ≠ π₂ → p.overlaps q = false)
    {κ' : List Proj} (h' : e.Src κ' x τ) (ht : T.at κ = some t) {t' : Ty} (ht' : T.at κ' = some t')
    (hm : T.mutable κ' = true) : κ = κ' := by
  have hτ := h'.mutS hT ht' hm
  generalize hx : x = x' at h'
  generalize hτ' : τ = τ' at h'
  cases h with
  | @op _ π₁ o₁ p κ₁ ho₁ hp₁ hd₁ =>
    cases h' with
    | @op _ π₂ o₂ q κ₂ ho₂ hp₂ hd₂ =>
      obtain ⟨rfl, _⟩ := moved hT ho₁ hp₁ hd₁ ht (.inr hτ)
      obtain ⟨rfl, _⟩ := moved hT ho₂ hp₂ hd₂ ht' (.inl hm)
      by_cases hπ : π₁ = π₂
      · subst hπ
        obtain ⟨_, _, h⟩ := ho₁.unique (κ₁ := []) (κ₂ := []) ho₂ rfl
        cases h; rw [List.append_cancel_right hτ']
      · have := alone ho₁ ho₂ hπ
        simp only [Place.overlaps, hx, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at this
        rcases List.suffix_or_suffix_of_suffix (List.suffix_append κ₁ p.path) (hτ' ▸ List.suffix_append κ₂ q.path)
          with h | h
        · simp [List.isSuffixOf_iff_suffix.2 h] at this
        · simp [List.isSuffixOf_iff_suffix.2 h] at this
    | ref => cases ho₁
  | ref =>
    cases h' with
    | op h => cases h
    | ref => rw [List.append_cancel_right hτ']

omit ht in
/-- What was moved away is not a source, but what is behind it can be one. -/
theorem not_moved (alone : ∀ {π₁ π₂ p q}, e.Op π₁ (.move p) → e.Op π₂ (.move q) → π₁ ≠ π₂ → p.overlaps q = false)
    {p : Place} (hp : e.Moves p) {ρ : List Proj} (hd : .deref ∉ ρ) (hx : x = p.var) (hτ : τ = ρ ++ p.path) : False := by
  have ⟨_, hm, ⟨v, hv⟩, _⟩ := hp.spec hT
  cases h with
  | @op _ π₁ o q κ ho hq hd' =>
    obtain ⟨π, hp⟩ : ∃ π, e.Op π (.move p) := by
      cases e with
      | make | box => exact hp
      | ref | compute | tag | input => cases ho
    have ⟨u, hu, _, _, hq'⟩ := ho.type hT hq
    rcases hq' with ⟨rfl, _⟩ | ⟨rfl, hc⟩
    · by_cases hπ : π₁ = π
      · subst hπ
        obtain ⟨_, _, h⟩ := ho.unique (κ₁ := []) (κ₂ := []) hp rfl
        cases h; exact hd (List.append_cancel_right hτ ▸ hd')
      · have := alone ho hp hπ
        simp only [Place.overlaps, hx, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at this
        rcases List.suffix_or_suffix_of_suffix (List.suffix_append κ q.path) (hτ ▸ List.suffix_append ρ p.path)
          with h | h
        · simp [List.isSuffixOf_iff_suffix.2 h] at this
        · simp [List.isSuffixOf_iff_suffix.2 h] at this
    · rcases List.append_eq_append_iff.1 hτ with ⟨ν, rfl, _⟩ | ⟨ν, rfl, hν⟩
      · exact hd (List.mem_append_left _ hd')
      · rw [hν, ← hx, Ty.mutable_append _ hu, Bool.and_eq_true] at hm
        rw [hν, ← hx, Ty.at_append _ hu] at hv
        have := Ty.isCopy_mutable hc hv ((List.mem_append.1 hd').resolve_left hd)
        rw [hm.2] at this; cases this
  | ref => obtain ⟨_, h⟩ := hp; cases h

variable (H : Laws P n) (hi : P.code n = some (.assign d e n'))
include H hi

omit hT ht in
/-- The instruction uses the place that the source is reached from. -/
theorem known : Known P (mid n) x τ := by
  cases h with
  | op ho hp _ => exact (known_used H hi (List.mem_append_left _ (ho.uses.1 _ (Operand.place_uses hp).1))).append _
  | @ref _ _ p => exact (known_used (p := p) H hi (List.mem_append_left _ (by simp [Rvalue.places]))).append _

/-- The instruction reads the source, and if the new value may change it, that counts as writing. -/
theorem noLoan {r : Region} {l : Node} {L : Loan}
    (mem : In P (start n) r l) (lv : Lv P r (start n)) (loan : P.loan l = some L) (var : L.place.var = x)
    (path : L.place.path <:+ τ) (hm : T.mutable κ = true ∨ L.kind = .mut) : False := by
  have key : ∀ {p b κ'} {u : Ty}, (⟨p, .deep, b⟩ : Access) ∈ e.accesses → (P.ty p.var).at p.path = some u →
      p.var = x → τ = κ' ++ p.path → b = true ∨ L.kind = .mut → False := fun {p b κ' u} ha hu hx hτ hb => by
    have := no_conflict H hi mem lv loan (a := ⟨p, .deep, b⟩) (List.mem_append_left _ ha)
    rw [Access.conflicts_of (a := ⟨p, .deep, b⟩) hu (hx.trans var.symm) hb (hτ ▸ path) fun _ _ => rfl] at this
    cases this
  cases h with
  | op ho hp hd =>
    have ⟨u, hu, _⟩ := ho.type hT hp
    have ⟨_, b, hb, hb'⟩ := Operand.place_uses hp
    exact key (ho.uses.2 _ hb) hu rfl rfl
      (hm.imp_left fun hm => hb' (moved hT ho hp hd ht (.inl hm)).1)
  | @ref r m p κ =>
    obtain ⟨u, hu, rfl, _⟩ := Rvalue.ref_type hT
    refine key (b := m = .mut) (by simp [Rvalue.accesses]) hu rfl rfl (hm.imp_left fun hm => ?_)
    rw [Ty.mutable_append (t := .ref r m u) (π := [.deref]) (u := u) _ rfl, Bool.and_eq_true] at hm
    cases m <;> simp_all [Ty.mutable, Ty.at]

/-- The loans of the source are in the lifetimes of the new value, except for those of a reference that `e` took the value
from behind. -/
theorem index {μ ρ : List Proj} {r : Region} {w : Mut} {u : Ty} (hτ : τ = μ ++ .deref :: ρ)
    (hr : (P.ty x).at ρ = some (.ref r w u)) (hu : u.mutable μ = true) :
    (∃ κ₁ κ₂ ν r₁ w₁ u₁, κ = κ₂ ++ .deref :: κ₁ ∧ μ = κ₂ ++ ν ∧ e.Src (.deref :: κ₁) x (ν ++ .deref :: ρ) ∧
      T.at κ₁ = some (.ref r₁ w₁ u₁) ∧ Le P (mid n) r r₁ ∧ u₁.mutable κ₂ = true) ∨
    ∃ p ν, e.Takes P p ∧ x = p.var ∧ μ = κ ++ ν ∧ p.path = ν ++ .deref :: ρ := by
  -- either the reference is behind the operand `p`, or `p` is behind the reference
  have split : ∀ {κ : List Proj} {p : Place}, κ ++ p.path = μ ++ .deref :: ρ →
      (∃ ν, κ = μ ++ .deref :: ν ∧ ρ = ν ++ p.path) ∨ ∃ ν, μ = κ ++ ν ∧ p.path = ν ++ .deref :: ρ := fun h => by
    rcases List.append_eq_append_iff.1 h with ⟨ν, h₁, h₂⟩ | ⟨ν, h₁, h₂⟩
    · exact .inr ⟨ν, h₁, h₂⟩
    · cases ν with
      | nil => exact .inr ⟨[], by simpa using h₁.symm, by simpa using h₂.symm⟩
      | cons τ ν =>
        simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, rfl⟩ := h₂
        exact .inl ⟨ν, h₁, rfl⟩
  have down : ∀ {p : Place} {v : Ty} {ν : List Proj}, (P.ty p.var).at p.path = some v → p.path = ν ++ .deref :: ρ →
      p.var = x → u.at ν = some v := fun {p v ν} hv hp hx => by
    rw [hp, hx, show ν ++ .deref :: ρ = ν ++ [.deref] ++ ρ by simp, Ty.at_append _ hr,
      Ty.at_append (t := .ref r w u) (u := u) ν rfl] at hv
    exact hv
  cases h with
  | @op _ π o p κ ho hp hd =>
    have ⟨v, hv, hπ, _, hp'⟩ := ho.type hT hp
    rcases split hτ with ⟨ν, rfl, rfl⟩ | ⟨ν, rfl, hν⟩
    · rw [Ty.at_append _ hv] at hr
      exact .inl ⟨ν ++ π, μ, [], r, w, u, by simp, by simp, .op (κ := .deref :: ν) ho hp (.head _),
        by rw [Ty.at_append _ hπ, hr], .refl _, hu⟩
    · rcases hp' with ⟨_, _, own | tk⟩ | ⟨_, hc⟩
      · rw [hν, Ty.not_owned hr] at own; cases own
      · obtain ⟨rfl, _⟩ := id tk
        cases ho
        exact .inr ⟨_, ν, tk, rfl, by simp, hν⟩
      · rw [Ty.at_append _ hπ] at ht
        rw [Ty.mutable_append _ (down hv hν rfl), Ty.isCopy_mutable hc ht hd] at hu; simp at hu
  | @ref r' m p κ =>
    obtain ⟨v, hv, rfl, _⟩ := Rvalue.ref_type hT
    rcases split hτ with ⟨ν, rfl, rfl⟩ | ⟨ν, rfl, hν⟩
    · rw [Ty.at_append _ hv] at hr
      exact .inl ⟨ν ++ [.deref], μ, [], r, w, u, by simp, by simp, .ref (κ := .deref :: ν),
        by rw [Ty.at_append (t := .ref r' m v) (u := v) ν rfl, hr], .refl _, hu⟩
    · rw [Ty.mutable_append _ (down hv hν rfl), Bool.and_eq_true] at hu
      refine .inl ⟨[], κ, ν, r', m, v, rfl, rfl, hν ▸ .ref (κ := []), rfl, le_base H hi ?_, hu.2⟩
      simp only [Instr.subsets, List.mem_append]
      exact .inr (hν ▸ Ty.reborrow_mem hr hu.1)

end Rvalue.Src
end Safety
