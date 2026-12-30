/-
# Names for the functions that are running at the same time

When a function calls another one, or itself, both have variables, lifetimes and nodes with the same numbers. For the
proof they get different names: `enc i x` stands for the number `x` of the function at level `i`, where `main` has level
0 and the function that it calls has level 1. This file shows that all definitions of `Safety/Facts.lean` and
`Safety/Lang.lean` that look at a function without running it do not depend on the names.
-/
import Safety.Types

namespace Safety

/-! ## Pairs of numbers as one number, which is never 0 or 1 -/

def enc (i x : Nat) : Nat := 2 ^ i * (2 * x + 1) + 1

def unpair (n : Nat) : Nat × Nat :=
  if h : n = 0 then (0, 0) else if n % 2 = 1 then (0, n / 2) else
    have : n / 2 < n := by omega
    ((unpair (n / 2)).1 + 1, (unpair (n / 2)).2)

def dec (v : Nat) : Nat × Nat := unpair (v - 1)

theorem unpair_pow (i x : Nat) : unpair (2 ^ i * (2 * x + 1)) = (i, x) := by
  induction i with
  | zero =>
    rw [unpair, dif_neg (by omega), if_pos (by omega)]
    simp only [Prod.mk.injEq, true_and]; omega
  | succ i ih =>
    have h : 2 ^ (i + 1) * (2 * x + 1) = 2 * (2 ^ i * (2 * x + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
    have pos : 0 < 2 ^ i * (2 * x + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have half : 2 * (2 ^ i * (2 * x + 1)) / 2 = 2 ^ i * (2 * x + 1) := by omega
    rw [h, unpair, dif_neg (by omega), if_neg (by omega), half, ih]

@[simp] theorem dec_enc (i x : Nat) : dec (enc i x) = (i, x) := by
  simp [dec, enc, unpair_pow]

@[simp] theorem enc_inj {i j x y : Nat} : enc i x = enc j y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    have := congrArg dec h
    simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem enc_beq (i x y : Nat) : (enc i x == enc i y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, enc_inj]; simp

theorem enc_big (i x : Nat) : 1 < enc i x := by
  have : 0 < 2 ^ i * (2 * x + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  simp only [enc]; omega

/-- Another value for one level. -/
def put {α : Type _} (f : Nat → α) (k : Nat) (a : α) : Nat → α := fun i => if i = k then a else f i

@[simp] theorem put_same {α : Type _} (f : Nat → α) (k : Nat) (a : α) : put f k a k = a := by simp [put]
theorem put_other {α : Type _} (f : Nat → α) {k i : Nat} (a : α) (h : i ≠ k) : put f k a i = f i := by simp [put, h]

/-! ## Types with other lifetimes -/

section types
variable (f : Region → Region)

theorem Ty.map_proj (t : Ty) (σ : Proj) : (t.map f).proj σ = (t.proj σ).map (Ty.map f) := by
  cases σ with
  | deref => cases t <;> rfl
  | _ => simp only [Ty.proj, ← Ty.map_unfold]; cases t.unfold <;> rfl

theorem Ty.map_at (t : Ty) (π : List Proj) : (t.map f).at π = (t.at π).map (Ty.map f) := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.at, ih]
    cases t.at π with
    | none => rfl
    | some u => exact u.map_proj f σ

theorem Ty.map_owned (t : Ty) (π : List Proj) : (t.map f).owned π = t.owned π := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.owned, ih, t.map_at]
    rcases t.at π with _ | u
    · rfl
    · cases u <;> rfl

theorem Ty.map_mutable (t : Ty) (π : List Proj) : (t.map f).mutable π = t.mutable π := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.mutable, ih, t.map_at]
    rcases t.at π with _ | u
    · rfl
    · cases u with
      | ref r m t => cases m <;> rfl
      | _ => rfl

theorem Ty.map_erase (t : Ty) : (t.map f).erase = t.erase := by
  induction t <;> simp_all [Ty.map, Ty.erase]

theorem Ty.map_isCopy (t : Ty) : (t.map f).isCopy = t.isCopy := by
  induction t with
  | ref r m t => cases m <;> rfl
  | _ => simp_all [Ty.map, Ty.isCopy]

theorem Ty.map_hasVariants (t : Ty) (values : List Int) : (t.map f).hasVariants values = t.hasVariants values := by
  induction values generalizing t with
  | nil => cases t <;> rfl
  | cons n ns ih =>
    cases ns with
    | nil => cases t <;> rfl
    | cons m ns => cases t <;> first | rfl | exact ih _

theorem Ty.map_regions (t : Ty) : (t.map f).regions = t.regions.map f := by
  induction t <;> simp_all [Ty.map, Ty.regions]

theorem Ty.map_varViaMut (m : Bool) (t : Ty) : (t.map f).varViaMut m = t.varViaMut m := by
  induction t generalizing m with
  | box t ih => exact ih m
  | ref r w t ih => exact ih _
  | pair t u iht ihu | sum t u iht ihu => simp only [Ty.map, Ty.varViaMut, iht m, ihu m]
  | _ => rfl

theorem Ty.map_mutRegions (t : Ty) : (t.map f).mutRegions = t.mutRegions.map f := by
  induction t with
  | ref r m t => cases m <;> simp_all [Ty.map, Ty.mutRegions, Ty.map_regions]
  | recur d i ih => simp only [Ty.map, Ty.mutRegions, Ty.map_varViaMut, Ty.map_regions, ih]; split <;> rfl
  | _ => simp_all [Ty.map, Ty.mutRegions]

theorem mem_relate {both : Bool} {as bs : List Region} {x y : Region} : (x, y) ∈ relate both as bs ↔
    (x, y) ∈ as.zip bs ∨ both = true ∧ (y, x) ∈ as.zip bs := by
  simp only [relate, List.mem_flatMap, Prod.exists, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, h, ⟨rfl, rfl⟩ | h'⟩
    · exact .inl h
    · cases both
      · cases h'
      · simp only [if_true, List.mem_singleton, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact .inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact ⟨x, y, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨y, x, h, .inr (by simp)⟩

theorem map_relate (both : Bool) (as bs : List Region) :
    relate both (as.map f) (bs.map f) = (relate both as bs).map fun (a, b) => (f a, f b) := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have := ih bs
      simp only [relate] at this
      cases both <;> simp_all [relate]

theorem Ty.map_sub (inv : Bool) (s t : Ty) :
    (s.map f).sub inv (t.map f) = (s.sub inv t).map fun (a, b) => (f a, f b) := by
  induction s generalizing inv t with
  | int => cases t <;> rfl
  | box s ih => cases t <;> first | rfl | exact ih ..
  | ref r m s ih => cases t <;> first | rfl | (cases inv <;> simp [Ty.map, Ty.sub, ih])
  | pair s s' ih ih' | sum s s' ih ih' => cases t <;> first | rfl | simp [Ty.map, Ty.sub, ih, ih']
  | named n co both => cases t <;> first | rfl | simp [Ty.map, Ty.sub, map_relate]
  | recur d i ih => cases t <;> first | rfl | simp only [Ty.map, Ty.sub, Ty.map_varViaMut, ih]
  | var => cases t <;> rfl

theorem Ty.map_reborrow (t : Ty) (r : Region) (π : List Proj) :
    (t.map f).reborrow (f r) π = (t.reborrow r π).map fun (a, b) => (f a, f b) := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.reborrow, t.map_at]
    rcases t.at π with _ | u
    · exact ih
    · cases u with
      | ref r m t => cases m <;> simp [Ty.map, ih]
      | _ => exact ih

theorem Ty.map_map (g : Region → Region) (t : Ty) : (t.map f).map g = t.map fun r => g (f r) := by
  induction t <;> simp_all [Ty.map]

theorem Ty.map_id (t : Ty) : t.map id = t := by
  induction t <;> simp_all [Ty.map]

theorem relate_maps {f g h h' : Region → Region} {both : Bool} {as bs : List Region} {x y : Region}
    (hxy : (x, y) ∈ relate both (as.map f) (bs.map g)) : ∃ a u, a ∈ as ∧ u ∈ bs ∧
      (x = f a ∧ y = g u ∧ (h a, h' u) ∈ relate both (as.map h) (bs.map h') ∨
        x = g u ∧ y = f a ∧ (h' u, h a) ∈ relate both (as.map h) (bs.map h')) := by
  simp only [mem_relate, List.zip_map, List.mem_map, Prod.exists, Prod.map_apply, Prod.mk.injEq] at hxy ⊢
  rcases hxy with ⟨a, u, hm, rfl, rfl⟩ | ⟨hb, a, u, hm, rfl, rfl⟩
  · exact ⟨a, u, (List.of_mem_zip hm).1, (List.of_mem_zip hm).2, .inl ⟨rfl, rfl, .inl ⟨a, u, hm, rfl, rfl⟩⟩⟩
  · exact ⟨a, u, (List.of_mem_zip hm).1, (List.of_mem_zip hm).2, .inr ⟨rfl, rfl, .inr ⟨hb, a, u, hm, rfl, rfl⟩⟩⟩

/-- If the lifetimes of both sides get different names, the same relations are required. -/
theorem Ty.sub_maps {g h h' : Region → Region} {inv : Bool} {s t : Ty} {x y : Region}
    (hxy : (x, y) ∈ (s.map f).sub inv (t.map g)) : ∃ a u, a ∈ s.regions ∧ u ∈ t.regions ∧
      (x = f a ∧ y = g u ∧ (h a, h' u) ∈ (s.map h).sub inv (t.map h') ∨
        x = g u ∧ y = f a ∧ (h' u, h a) ∈ (s.map h).sub inv (t.map h')) := by
  induction s generalizing inv t with
  | int => cases t <;> cases hxy
  | box s ih =>
    cases t <;> first | cases hxy | exact ih hxy
  | ref r m s ih =>
    cases t with
    | ref r' m' t =>
      simp only [Ty.map, Ty.sub, List.mem_cons, List.mem_append, Prod.mk.injEq] at hxy ⊢
      rcases hxy with ⟨rfl, rfl⟩ | hxy | hxy
      · exact ⟨r, r', .head _, .head _, .inl ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩
      · cases inv
        · cases hxy
        · simp only [if_true, List.mem_singleton, Prod.mk.injEq] at hxy
          obtain ⟨rfl, rfl⟩ := hxy
          exact ⟨r, r', .head _, .head _, .inr ⟨rfl, rfl, .inr (.inl (by simp))⟩⟩
      · obtain ⟨a, u, ha, hu, h⟩ := ih hxy
        exact ⟨a, u, .tail _ ha, .tail _ hu, h.imp (fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inr (.inr h₃)⟩)
          fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inr (.inr h₃)⟩⟩
    | _ => cases hxy
  | pair s s' ih ih' | sum s s' ih ih' =>
    cases t <;> first
      | cases hxy
      | (simp only [Ty.map, Ty.sub, Ty.regions, List.mem_append] at hxy ⊢
         rcases hxy with hxy | hxy
         · obtain ⟨a, u, ha, hu, h⟩ := ih hxy
           exact ⟨a, u, .inl ha, .inl hu, h.imp (fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inl h₃⟩)
             fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inl h₃⟩⟩
         · obtain ⟨a, u, ha, hu, h⟩ := ih' hxy
           exact ⟨a, u, .inr ha, .inr hu, h.imp (fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inr h₃⟩)
             fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inr h₃⟩⟩)
  | named n co both =>
    cases t with
    | named n' co' both' =>
      simp only [Ty.map, Ty.sub, Ty.regions, List.mem_append] at hxy ⊢
      rcases hxy with hxy | hxy
      · obtain ⟨a, u, ha, hu, h⟩ := relate_maps (h := h) (h' := h') hxy
        exact ⟨a, u, .inl ha, .inl hu, h.imp (fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inl h₃⟩)
          fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inl h₃⟩⟩
      · obtain ⟨a, u, ha, hu, h⟩ := relate_maps (h := h) (h' := h') hxy
        exact ⟨a, u, .inr ha, .inr hu, h.imp (fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inr h₃⟩)
          fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inr h₃⟩⟩
    | _ => cases hxy
  | recur d i ih =>
    cases t with
    | recur d' i' =>
      simp only [Ty.map, Ty.sub, Ty.map_varViaMut] at hxy ⊢
      exact ih hxy
    | _ => cases hxy
  | var => cases t <;> cases hxy

theorem Rvalue.map_goal (e : Rvalue) (t : Ty) : e.goal (t.map f) = (e.goal t).map f := by
  unfold Rvalue.goal; split <;> simp only [Ty.map_unfold]

end types

/-! ## Instructions with other names -/

section
variable (i : Nat)

def Place.ren (p : Place) : Place := ⟨enc i p.var, p.path⟩

def Operand.ren : Operand → Operand
  | .const n => .const n
  | .copy p => .copy (p.ren i)
  | .move p => .move (p.ren i)

def Expr.ren : Expr → Expr
  | .op o => .op (o.ren i)
  | .pair a b => .pair a.ren b.ren
  | .left a t => .left a.ren (t.map (enc i))
  | .right t a => .right (t.map (enc i)) a.ren

def Rvalue.ren : Rvalue → Rvalue
  | .make e => .make (e.ren i)
  | .ref r m p => .ref (enc i r) m (p.ren i)
  | .box o => .box (o.ren i)
  | .compute e two => .compute (e.ren i) two
  | .tag p values => .tag (p.ren i) values
  | .input => .input

/-- What happens at calls and at the end of a function is not described by one instruction with new names. -/
def Instr.ren : Instr → Instr
  | .assign p e n => .assign (p.ren i) (e.ren i) (enc i n)
  | .drop p n => .drop (p.ren i) (enc i n)
  | .storageLive x n => .storageLive (enc i x) (enc i n)
  | .storageDead x n => .storageDead (enc i x) (enc i n)
  | .goto n => .goto (enc i n)
  | .switch o cases other => .switch (o.ren i) (cases.map fun (n, a) => (n, enc i a)) (enc i other)
  | .test p yes no => .test (p.ren i) (enc i yes) (enc i no)
  | .unreachable => .unreachable
  | .call .. | .ret | .resume => .ret

def Access.ren (a : Access) : Access := ⟨a.place.ren i, a.depth, a.write⟩
def Loan.ren (l : Loan) : Loan := ⟨enc i l.region, l.kind, l.place.ren i⟩

end

/-- The instruction neither calls a function nor ends one. -/
def Instr.inner : Instr → Bool
  | .call .. | .ret | .resume => false
  | _ => true

/-- `Q` contains `P`, with the names of level `i`. -/
structure Contains (Q P : Program) (i : Nat) : Prop where
  ty : ∀ x, Q.ty (enc i x) = (P.ty x).map (enc i)
  code : ∀ n, Q.code (enc i n) = (P.code n).map (Instr.ren i)

section rename
variable {P Q : Program} {i : Nat} (h : Contains Q P i)

section
include h

theorem Place.ty_ren (p : Place) : (p.ren i).ty Q = (p.ty P).map (Ty.map (enc i)) := by
  simp only [Place.ty, Place.ren, h.ty, Ty.map_at]

theorem Place.owned_ren (p : Place) : (p.ren i).owned Q = p.owned P := by
  simp only [Place.owned, Place.ren, h.ty, Ty.map_owned]

theorem Place.mutable_ren (p : Place) : (p.ren i).mutable Q = p.mutable P := by
  simp only [Place.mutable, Place.ren, h.ty, Ty.map_mutable]

theorem Operand.ty_ren (o : Operand) : (o.ren i).ty Q = (o.ty P).map (Ty.map (enc i)) := by
  cases o with
  | const n => rfl
  | copy p =>
    simp only [Operand.ren, Operand.ty, Place.ty_ren h]
    cases p.ty P with
    | none => rfl
    | some t => simp only [Option.map_some, Option.filter_some, Ty.map_isCopy]; split <;> rfl
  | move p => simp only [Operand.ren, Operand.ty, Place.ty_ren h, Place.owned_ren h]; split <;> rfl

theorem Expr.ty_ren (e : Expr) : (e.ren i).ty Q = (e.ty P).map (Ty.map (enc i)) := by
  induction e with
  | op o => exact o.ty_ren h
  | pair a b iha ihb =>
    simp only [Expr.ren, Expr.ty, iha, ihb]
    cases a.ty P <;> cases b.ty P <;> rfl
  | left a t ih | right t a ih =>
    simp only [Expr.ren, Expr.ty, ih]
    cases a.ty P <;> rfl

theorem Rvalue.ty_ren (e : Rvalue) : (e.ren i).ty Q = (e.ty P).map (Ty.map (enc i)) := by
  cases e with
  | make e =>
    cases e with
    | op o =>
      cases o with
      | move p => simp only [Rvalue.ren, Expr.ren, Operand.ren, Rvalue.ty, Place.ty_ren h, Place.mutable_ren h]; split <;> rfl
      | const n => exact Expr.ty_ren h (.op (.const n))
      | copy p => exact Expr.ty_ren h (.op (.copy p))
    | pair a b => exact Expr.ty_ren h (.pair a b)
    | left a t => exact Expr.ty_ren h (.left a t)
    | right t a => exact Expr.ty_ren h (.right t a)
  | ref r m p =>
    cases m <;> simp only [Rvalue.ren, Rvalue.ty, Place.ty_ren h, Place.mutable_ren h]
    · cases p.ty P <;> rfl
    · split
      · cases p.ty P <;> rfl
      · rfl
  | box o =>
    simp only [Rvalue.ren, Rvalue.ty, Operand.ty_ren h]
    cases o.ty P <;> rfl
  | compute e two =>
    simp only [Rvalue.ren, Rvalue.ty, Expr.ty_ren h]
    cases e.ty P <;> cases two <;> rfl
  | tag p values =>
    simp only [Rvalue.ren, Rvalue.ty, Place.ty_ren h]
    rcases p.ty P with _ | t
    · rfl
    · simp only [Option.map_some, Option.any_some, ← Ty.map_unfold, Ty.map_hasVariants]; split <;> rfl
  | input => rfl

end

theorem Expr.moves_ren (e : Expr) : (e.ren i).moves = e.moves := by
  induction e with
  | op o => cases o <;> rfl
  | pair a b iha ihb => simp only [Expr.ren, Expr.moves, iha, ihb]
  | left a t ih | right t a ih => simpa only [Expr.ren, Expr.moves] using ih

theorem Place.ren_inj {p q : Place} : p.ren i = q.ren i ↔ p = q := by
  cases p; cases q; simp [Place.ren]

include h in
theorem filled_ren (p : Place) (n : Node) : Q.filled (p.ren i) (enc i n) = P.filled p n := by
  simp only [Program.filled, h.code]
  rcases P.code n with _ | c
  · rfl
  · cases c with
    | assign q e m =>
      cases e <;> simp only [Option.map_some, Instr.ren, Rvalue.ren, Place.ren_inj, Expr.moves_ren]
    | _ => rfl

theorem Rvalue.goal_ren (e : Rvalue) (t : Ty) : (e.ren i).goal t = e.goal t := by
  cases e with
  | make e => cases e <;> rfl
  | _ => rfl

theorem Rvalue.around_ren (e : Rvalue) (p : Place) : (e.ren i).around (p.ren i) = e.around p := by
  cases e <;> first | rfl | simp only [Rvalue.ren, Rvalue.around, Place.ren, enc_beq]

include h in
theorem Rvalue.taken_ren (e : Rvalue) : (e.ren i).taken Q = (e.taken P).map (Place.ren i) := by
  cases e with
  | make e =>
    cases e with
    | op o =>
      cases o with
      | move p => simp only [Rvalue.ren, Expr.ren, Operand.ren, Rvalue.taken, Place.owned_ren h]; split <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem Place.overlaps_ren (p q : Place) : (p.ren i).overlaps (q.ren i) = p.overlaps q := by
  simp only [Place.overlaps, Place.ren, enc_beq]

include h in
theorem Instr.wellTyped_ren (c : Instr) (ht : c.wellTyped P = true) : (c.ren i).wellTyped Q = true := by
  have erase : ∀ t : Option Ty, (t.map (Ty.map (enc i))).map Ty.erase = t.map Ty.erase := by
    rintro (_ | t)
    · rfl
    · simp [Ty.map_erase]
  cases c with
  | assign p e n =>
    have goal : (Option.map (Ty.map (enc i)) (p.ty P)).map (Ty.erase ∘ (e.ren i).goal) =
        (p.ty P).map (Ty.erase ∘ e.goal) := by
      cases p.ty P with
      | none => rfl
      | some t => simp only [Option.map_some, Function.comp, Rvalue.goal_ren, Rvalue.map_goal, Ty.map_erase]
    simpa only [Instr.ren, Instr.wellTyped, Place.mutable_ren h, Place.ty_ren h, Rvalue.ty_ren h, erase, goal,
      Rvalue.around_ren, Option.isSome_map, Rvalue.taken_ren h, Option.all_map, Function.comp, Place.overlaps_ren,
      filled_ren h] using ht
  | drop p n =>
    simpa only [Instr.ren, Instr.wellTyped, Place.mutable_ren h, Place.ty_ren h, Place.owned_ren h, filled_ren h,
      Option.isSome_map] using ht
  | switch o cases other =>
    simp only [Instr.wellTyped, beq_iff_eq] at ht
    simp [Instr.ren, Instr.wellTyped, Operand.ty_ren h, ht, Ty.map]
  | test p yes no =>
    simpa only [Instr.ren, Instr.wellTyped, Place.owned_ren h, Place.ty_ren h, Option.isSome_map] using ht
  | _ => rfl

theorem Operand.places_ren (o : Operand) : (o.ren i).places = o.places.map (Place.ren i) := by cases o <;> rfl

theorem Expr.places_ren (e : Expr) : (e.ren i).places = e.places.map (Place.ren i) := by
  induction e with
  | op o => exact o.places_ren
  | pair a b iha ihb => simp only [Expr.ren, Expr.places, iha, ihb, List.map_append]
  | left a t ih | right t a ih => simpa only [Expr.ren, Expr.places] using ih

theorem Instr.places_ren {c : Instr} (hc : c.inner = true) : (c.ren i).places = c.places.map (Place.ren i) := by
  cases c with
  | assign p e n =>
    have he : (e.ren i).places = e.places.map (Place.ren i) := by
      cases e <;> simp [Rvalue.ren, Rvalue.places, Expr.places_ren, Operand.places_ren]
    simp only [Instr.ren, Instr.places, he, List.map_append, Place.ren]
    split <;> rfl
  | drop p n => simp only [Instr.ren, Instr.places, Place.ren]; split <;> rfl
  | switch o cases other => exact o.places_ren
  | call | ret | resume => cases hc
  | _ => rfl

theorem Instr.defs_ren {c : Instr} (hc : c.inner = true) : (c.ren i).defs = c.defs.map (enc i) := by
  cases c with
  | assign p e n => simp only [Instr.ren, Instr.defs, Place.ren]; split <;> rfl
  | call | ret | resume => cases hc
  | _ => rfl

theorem Instr.succs_ren {c : Instr} (hc : c.inner = true) : (c.ren i).succs = c.succs.map (enc i) := by
  cases c with
  | switch o cases other => simp [Instr.ren, Instr.succs]
  | call | ret | resume => cases hc
  | _ => rfl

theorem Instr.kills_ren {c : Instr} (hc : c.inner = true) (L : Loan) :
    (c.ren i).kills.any (·.overlaps (L.ren i).place) = c.kills.any (·.overlaps L.place) := by
  cases c with
  | call | ret | resume => cases hc
  | assign p e n => exact p.overlaps_ren L.place
  | storageDead x n => exact Place.overlaps_ren ⟨x, []⟩ L.place
  | _ => rfl

theorem Operand.accesses_ren (o : Operand) : (o.ren i).accesses = o.accesses.map (Access.ren i) := by cases o <;> rfl

theorem Expr.accesses_ren (e : Expr) : (e.ren i).accesses = e.accesses.map (Access.ren i) := by
  induction e with
  | op o => exact o.accesses_ren
  | pair a b iha ihb => simp only [Expr.ren, Expr.accesses, iha, ihb, List.map_append]
  | left a t ih | right t a ih => simpa only [Expr.ren, Expr.accesses] using ih

theorem Instr.accesses_ren {c : Instr} (hc : c.inner = true) : (c.ren i).accesses = c.accesses.map (Access.ren i) := by
  cases c with
  | assign p e n =>
    have he : (e.ren i).accesses = e.accesses.map (Access.ren i) := by
      cases e <;> simp [Rvalue.ren, Rvalue.accesses, Expr.accesses_ren, Operand.accesses_ren, Access.ren]
    have hd : (e.ren i).writeDepth = e.writeDepth := by cases e <;> rfl
    simp [Instr.ren, Instr.accesses, he, hd, Access.ren]
  | switch o cases other => exact o.accesses_ren
  | call | ret | resume => cases hc
  | _ => rfl

include h in
theorem Access.conflicts_ren (a : Access) (L : Loan) : (a.ren i).conflicts Q (L.ren i) = a.conflicts P L := by
  have hd : ∀ π, (a.ren i).depth.reaches ((((a.ren i).place).ty Q).getD .int) π =
      a.depth.reaches ((a.place.ty P).getD .int) π := by
    intro π
    simp only [Access.ren, Place.ty_ren h]
    cases a.depth with
    | drop =>
      cases a.place.ty P with
      | none => rfl
      | some t => exact Ty.map_owned ..
    | _ => rfl
  simp only [Access.conflicts, hd]
  simp only [Access.ren, Loan.ren, Place.ren, enc_beq]

include h in
theorem Instr.invalidates_ren {c : Instr} (hc : c.inner = true) (L : Loan) :
    (c.ren i).invalidates Q (L.ren i) = c.invalidates P L := by
  have : (c.ren i).accesses.any (·.conflicts Q (L.ren i)) = c.accesses.any (·.conflicts P L) := by
    rw [Instr.accesses_ren hc, List.any_map]
    exact congrArg (List.any _) (funext fun a => a.conflicts_ren h L)
  cases c with
  | call | ret | resume => cases hc
  | _ => exact congrArg (· || false) this

include h in
theorem Instr.subsets_ren {c : Instr} (hc : c.inner = true) :
    (c.ren i).subsets Q = (c.subsets P).map fun (a, b) => (enc i a, enc i b) := by
  cases c with
  | assign p e n =>
    have h₁ : (match (e.ren i).ty Q, (p.ren i).ty Q with
        | some s, some t => s.sub false ((e.ren i).goal t)
        | _, _ => []) = (match e.ty P, p.ty P with
        | some s, some t => s.sub false (e.goal t)
        | _, _ => []).map fun (a, b) => (enc i a, enc i b) := by
      rw [Rvalue.ty_ren h, Place.ty_ren h]
      cases e.ty P <;> cases p.ty P <;> first
        | rfl
        | (simp only [Option.map_some, Rvalue.goal_ren, Rvalue.map_goal]; exact Ty.map_sub ..)
    simp only [Instr.ren, Instr.subsets]
    rw [List.map_append]
    refine congr (congrArg HAppend.hAppend h₁) ?_
    cases e <;> first | rfl | (simp only [Rvalue.ren, Place.ren, h.ty, Ty.map_reborrow])
  | call | ret | resume => cases hc
  | _ => rfl

include h in
theorem loan_ren (n : Node) : Q.loan (enc i n) = (P.loan n).map (Loan.ren i) := by
  simp only [Program.loan, h.code]
  rcases P.code n with _ | c
  · rfl
  · cases c with
    | assign p e m =>
      cases e <;> try rfl
      simp only [Option.map_some, Instr.ren, Rvalue.ren, Place.mutable_ren h]
      split <;> rfl
    | _ => rfl

end rename
end Safety
