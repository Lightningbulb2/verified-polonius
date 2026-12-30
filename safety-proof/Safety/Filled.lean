/-
# Values that are missing, at run time

`Safety/Gaps.lean` finds out which places may have no value. Here `Filled` says that this is right for a state: a place that
a variable owns has a value, or it is one of those. (What is behind a reference always has a value, see `Inv.init`.) Then
an instruction that passed the check does not end with the error `uninit` (`step_ready`).
-/
import Safety.Eval
import Safety.Names
import Safety.Gaps

namespace Safety

/-- What may be missing. `live x`: there surely is storage for `x`. `hole p`: there may be no value in `p`. -/
structure Lack where
  live : Var → Prop
  hole : Place → Prop

/-- Nothing is missing that `m` does not mention, except for values at the addresses in `E`. -/
structure Filled (P : Program) (E : Addr → Prop) (m : Lack) (s : State) : Prop where
  live : ∀ {x}, m.live x → s.env x ≠ none
  hole : ∀ {x π a}, (P.ty x).owned π = true → At s x π a → s.val a = some .uninit → m.hole ⟨x, π⟩ ∨ E a

theorem Filled.mono {P : Program} {E E' : Addr → Prop} {m m' : Lack} {s : State} (F : Filled P E m s)
    (live : ∀ {x}, m'.live x → m.live x) (hole : ∀ {p}, s.env p.var ≠ none → m.hole p → m'.hole p)
    (hE : ∀ {a}, E a → E' a) : Filled P E' m' s :=
  ⟨fun h => F.live (live h), fun ho ha hu => (F.hole ho ha hu).imp
    (hole (by obtain ⟨b, hb, _⟩ := ha; simp [hb])) hE⟩

/-! ## Places and lists of places -/

theorem Place.within_iff {q p : Place} : q.within p = true ↔ q.var = p.var ∧ p.path <:+ q.path := by
  simp [Place.within, List.isSuffixOf_iff_suffix]

theorem Place.within_refl (p : Place) : p.within p = true := Place.within_iff.2 ⟨rfl, List.suffix_refl _⟩

theorem Place.within_ren {i : Nat} {q p : Place} : (q.ren i).within (p.ren i) = q.within p := by
  simp [Place.within, Place.ren, enc_beq]

theorem Place.mem_insert {p q : Place} {l : List Place} : q ∈ p.insert l ↔ q = p ∨ q ∈ l := by
  induction l with
  | nil => simp [Place.insert]
  | cons r l ih =>
    simp only [Place.insert]
    split
    · next h => subst h; simp
    · split
      · simp
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

namespace Gaps
variable {g g' : Gaps}

def lack (g : Gaps) : Lack := ⟨fun x => g.live.testBit x = true, fun p => p ∈ g.holes⟩

theorem way_iff {p : Place} : g.way p = true ↔
    g.live.testBit p.var = true ∧ ∀ q ∈ g.holes, p.within q = true → q.within p = true := by
  simp only [way, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun _ => ?_
  cases p.within q <;> simp

theorem full_iff {p : Place} : g.full p = true ↔
    g.live.testBit p.var = true ∧ ∀ q ∈ g.holes, p.within q = false ∧ q.within p = false := by
  simp [full]

theorem mem_fill {p q : Place} : q ∈ (g.fill p).holes ↔ q ∈ g.holes ∧ q.within p = false := by
  simp [fill]

theorem mem_take {p q : Place} : q ∈ (g.take p).holes ↔ q = p ∨ q ∈ g.holes ∧ q.within p = false := by
  simp only [take, Place.mem_insert, mem_fill]

/-- A place that can be reached stays so for a shorter path. -/
theorem way_prefix {x : Var} {κ π : List Proj} (h : g.way ⟨x, κ ++ π⟩ = true) : g.way ⟨x, π⟩ = true := by
  rw [way_iff] at h ⊢
  refine ⟨h.1, fun q hq hw => ?_⟩
  rw [Place.within_iff] at hw ⊢
  have := Place.within_iff.1 (h.2 q hq (Place.within_iff.2 ⟨hw.1, hw.2.trans (List.suffix_append κ π)⟩))
  exact ⟨this.1, (List.suffix_append κ π).trans this.2⟩

end Gaps

/-- What may be missing for the functions of all levels: `G i` says it for level `i`. -/
def lacks (G : Nat → Lack) : Lack where
  live v := ∃ i x, v = enc i x ∧ (G i).live x
  hole p := ∃ i q, p = q.ren i ∧ (G i).hole q

theorem lacks_live {G : Nat → Lack} {i : Nat} {x : Var} : (lacks G).live (enc i x) ↔ (G i).live x :=
  ⟨fun ⟨j, y, h, hl⟩ => by obtain ⟨rfl, rfl⟩ := enc_inj.1 h; exact hl, fun h => ⟨i, x, rfl, h⟩⟩

theorem lacks_hole {G : Nat → Lack} {i : Nat} {x : Var} {π : List Proj} :
    (lacks G).hole ⟨enc i x, π⟩ ↔ (G i).hole ⟨x, π⟩ := by
  refine ⟨fun ⟨j, q, h, hl⟩ => ?_, fun h => ⟨i, ⟨x, π⟩, rfl, h⟩⟩
  simp only [Place.ren, Place.mk.injEq, enc_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact hl

/-! ## Where the error comes from -/

section errors
variable {P : System} {s : State}

theorem read_uninit {a : Addr} : s.read a ≠ .error .uninit := by
  unfold State.read
  split
  · simp
  · split <;> simp

theorem write_uninit {a : Addr} {w : Val} : s.write a w ≠ .error .uninit := by
  unfold State.write
  split
  · simp
  · split <;> simp

theorem free_uninit {b : Block} : s.free b ≠ .error .uninit := by
  unfold State.free; split <;> simp

theorem dropVal_uninit {n : Nat} {v : Val} : s.dropVal n v ≠ .error .uninit := by
  induction n, v using Val.boundRec generalizing s with
  | uninit | int | ref => simp [State.dropVal]
  | zero b => simp [State.dropVal]
  | box n b ih =>
    simp only [State.dropVal, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨read_uninit, fun w _ => ⟨ih w, fun _ _ => free_uninit⟩⟩
  | pair n v w ih₁ ih₂ =>
    simp only [State.dropVal, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨ih₁, fun _ _ => ih₂⟩
  | left n v ih | right n v ih => simp only [State.dropVal]; exact ih

theorem addr_uninit {x : Var} {π : List Proj} (h : s.addr P x π = .error .uninit) : s.env x = none ∨
    ∃ σ ρ a, σ :: ρ <:+ π ∧ (P.ty x).owned ρ = true ∧ At s x ρ a ∧ s.val a = some .uninit := by
  induction π with
  | nil =>
    simp only [State.addr] at h
    split at h
    · next h' => exact .inl h'
    · cases h
  | cons σ π ih =>
    simp only [State.addr, bind_err] at h
    rcases h with h | ⟨a, ha, h | ⟨v, hv, h⟩⟩
    · exact (ih h).imp_right fun ⟨τ, ρ, a, hs, h⟩ => ⟨τ, ρ, a, hs.trans (List.suffix_cons σ π), h⟩
    · exact (read_uninit h).elim
    · split at h <;> simp only [reduceCtorEq, Except.error.injEq] at h
      refine .inr ⟨σ, π, a, List.suffix_refl _, ?_, addr_ok ha, read_ok.1 hv⟩
      unfold Place.missing at h
      split at h
      · next own => exact own
      · cases h

theorem check_uninit {e : Err} {a : Addr} {n : Nat} {v : Val} (hv : s.val a = some v)
    (h : s.check e n v = .error .uninit) : e = .uninit ∧ ∃ κ b, Own s a κ b ∧ s.val b = some .uninit := by
  induction n, v using Val.boundRec generalizing a with
  | uninit n => simp only [State.check, Except.error.injEq] at h; exact ⟨h, [], a, rfl, hv⟩
  | int | ref => simp [State.check] at h
  | zero b => simp [State.check] at h
  | box n b ih =>
    simp only [State.check, bind_err] at h
    rcases h with h | ⟨w, hw, h⟩
    · exact (read_uninit h).elim
    · obtain ⟨he, κ, b', ho, hu⟩ := ih w (read_ok.1 hw) h
      exact ⟨he, _, b', ho.first (.ptr hv rfl) (by simp [hv]), hu⟩
  | pair n v w ih₁ ih₂ =>
    have h₁ := part_val (σ := .fst) hv rfl
    have h₂ := part_val (σ := .snd) hv rfl
    simp only [State.check, bind_err] at h
    rcases h with h | ⟨_, _, h⟩
    · obtain ⟨he, κ, b, ho, hu⟩ := ih₁ h₁ h
      exact ⟨he, _, b, ho.first (.part (by simp [h₁])) (by simp [hv]), hu⟩
    · obtain ⟨he, κ, b, ho, hu⟩ := ih₂ h₂ h
      exact ⟨he, _, b, ho.first (.part (by simp [h₂])) (by simp [hv]), hu⟩
  | left n v ih =>
    have h₁ := part_val (σ := .left) hv rfl
    simp only [State.check] at h
    obtain ⟨he, κ, b, ho, hu⟩ := ih h₁ h
    exact ⟨he, _, b, ho.first (.part (by simp [h₁])) (by simp [hv]), hu⟩
  | right n v ih =>
    have h₁ := part_val (σ := .right) hv rfl
    simp only [State.check] at h
    obtain ⟨he, κ, b, ho, hu⟩ := ih h₁ h
    exact ⟨he, _, b, ho.first (.part (by simp [h₁])) (by simp [hv]), hu⟩

theorem load_uninit {S : Block → Ty} (typed : Typed P S s) {p : Place} {T : Ty} (hT : (P.ty p.var).at p.path = some T)
    (h : s.load P p = .error .uninit) : s.env p.var = none ∨ ∃ ρ a, (ρ <:+ p.path ∨ p.path <:+ ρ) ∧
      (P.ty p.var).owned ρ = true ∧ At s p.var ρ a ∧ s.val a = some .uninit := by
  simp only [State.load, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
  rcases h with h | ⟨a, ha, h | ⟨v, hv, h⟩⟩
  · exact (addr_uninit h).imp_right fun ⟨σ, ρ, a, hs, h⟩ => ⟨ρ, a, .inl ((List.suffix_cons σ ρ).trans hs), h⟩
  · exact (read_uninit h).elim
  · obtain ⟨he, κ, b, ho, hu⟩ := check_uninit (read_ok.1 hv) h
    have ha := addr_ok ha
    have own : (P.ty p.var).owned p.path = true := by
      unfold Place.missing at he
      split at he
      · next h => exact h
      · cases he
    refine .inr ⟨κ ++ p.path, b, .inr (List.suffix_append ..), ?_, At.append.2 ⟨a, ha, ho.walk⟩, hu⟩
    rw [Ty.owned_append _ hT, own, (own_iff typed (ha.shape typed hT) ho.walk).2 ho]; rfl

end errors

/-! ## What a variable owns -/

section
variable {P : System} {E : Addr → Prop}

/-- No two places that variables own are at the same address. -/
def Separate (P : Program) (s : State) : Prop := ∀ {x π y μ a}, (P.ty x).owned π = true → (P.ty y).owned μ = true →
  At s x π a → At s y μ a → x = y ∧ π = μ

theorem Inv.separate {n : Node} {s : State} {S : Block → Ty} (h : Inv P n s S) : Separate P s := by
  intro x π y μ a hx hy ax ay
  rcases h.order (.inr hx) (.inr hy) ax ay (Ty.owned_mutable hy) with
    h | ⟨ρ, σ, μ', _, _, _, _, _, _, left, _, _, _, type, _⟩ | ⟨_, ρ, σ, μ', _, _, _, _, _, _, left, _, _, _, type, _⟩
  · exact h
  · rw [left, Ty.not_owned type] at hx; cases hx
  · rw [left, Ty.not_owned type] at hy; cases hy

theorem Separate.mono {s s' : State} (h : Separate P s) (old : ∀ {x π a}, At s' x π a → At s x π a) : Separate P s' :=
  fun hx hy ax ay => h hx hy (old ax) (old ay)

/-- If the places in `M` lose their values, then these are missing, too, but no other ones. For those behind references,
only the addresses are known. -/
theorem Filled.taken {m : Lack} {M : Place → Prop} {s s' : State} (F : Filled P E m s) (sep : Separate P s)
    (env : s'.env = s.env) (old : ∀ {x π a}, At s' x π a → At s x π a)
    (val : ∀ {x π a}, At s x π a → Alike (s'.val a) (s.val a) ∨
      ∃ p ρ b, M p ∧ At s p.var p.path b ∧ a = b.sub ρ ∧ s'.val b = some .uninit) :
    Filled P (fun a => E a ∨ ∃ p, M p ∧ p.owned P = false ∧ At s p.var p.path a)
      ⟨m.live, fun p => m.hole p ∨ M p⟩ s' where
  live h := by rw [env]; exact F.live h
  hole {x π a} ho ha hu := by
    rcases val (old ha) with h | ⟨p, ρ, b, hp, hb, rfl, hu'⟩
    · exact (F.hole ho (old ha) (h.uninit_iff.1 hu)).imp .inl .inl
    · -- where nothing is, there are no parts
      obtain ⟨rfl, _⟩ := (Walk.sub (by rw [hu]; simp)).stop (.inr hu')
      cases own : p.owned P with
      | true =>
        obtain ⟨rfl, rfl⟩ := sep ho own (old ha) hb
        exact .inl (.inr hp)
      | false => exact .inr (.inr ⟨p, hp, own, hb⟩)

/-- The same if variables own all of them. -/
theorem Filled.moved {m : Lack} {M : Place → Prop} {s s' : State} (F : Filled P E m s) (sep : Separate P s)
    (env : s'.env = s.env) (old : ∀ {x π a}, At s' x π a → At s x π a) (own : ∀ {p}, M p → p.owned P = true)
    (val : ∀ {x π a}, At s x π a → Alike (s'.val a) (s.val a) ∨
      ∃ p ρ b, M p ∧ At s p.var p.path b ∧ a = b.sub ρ ∧ s'.val b = some .uninit) :
    Filled P E ⟨m.live, fun p => m.hole p ∨ M p⟩ s' :=
  have F' := F.taken sep env old val
  ⟨F'.live, fun ho ha hu => (F'.hole ho ha hu).imp_right (·.resolve_right fun ⟨_, hp, h, _⟩ => by
    rw [own hp] at h; cases h)⟩

/-! ## Evaluation -/

/-- What `x` owns on the way to the place, or behind it, is not at an address in `E`. -/
def Apart (P : Program) (E : Addr → Prop) (s : State) (p : Place) : Prop := ∀ {π a},
  (π <:+ p.path ∨ p.path <:+ π) → (P.ty p.var).owned π = true → At s p.var π a → ¬ E a

variable {G : Nat → Lack} {k : Nat} {g g' : Gaps} {s : State}

theorem Filled.not_hole (F : Filled P E (lacks G) s) (hG : G k = g.lack) {x : Var} {π : List Proj} {a : Addr}
    (ho : (P.ty (enc k x)).owned π = true) (ha : At s (enc k x) π a) (hu : s.val a = some .uninit) (hE : ¬ E a) :
    ⟨x, π⟩ ∈ g.holes := by
  have := lacks_hole.1 ((F.hole ho ha hu).resolve_right hE)
  rwa [hG] at this

theorem Filled.storage (F : Filled P E (lacks G) s) (hG : G k = g.lack) {x : Var} (h : g.live.testBit x = true) :
    s.env (enc k x) ≠ none := F.live (lacks_live.2 (by rw [hG]; exact h))

theorem Filled.way (F : Filled P E (lacks G) s) (hG : G k = g.lack) {p : Place} (h : g.way p = true)
    (apart : ∀ {π a}, π <:+ p.path → π ≠ p.path → (P.ty (enc k p.var)).owned π = true → At s (enc k p.var) π a → ¬ E a) :
    s.addr P (enc k p.var) p.path ≠ .error .uninit := by
  intro h'
  rw [Gaps.way_iff] at h
  rcases addr_uninit h' with h₀ | ⟨σ, ρ, a, hs, ho, ha, hu⟩
  · exact F.storage hG h.1 h₀
  · have hl : ρ.length < p.path.length := by have := hs.length_le; simpa using this
    have hs := (List.suffix_cons σ ρ).trans hs
    have := F.not_hole hG ho ha hu (apart hs (by rintro rfl; omega) ho ha)
    have := (Place.within_iff.1 (h.2 _ this (Place.within_iff.2 ⟨rfl, hs⟩))).2.length_le
    simp only at this; omega

theorem Filled.load (F : Filled P E (lacks G) s) (hG : G k = g.lack) {S : Block → Ty} (typed : Typed P S s)
    {p : Place} {T : Ty} (hT : (p.ren k).ty P = some T) (h : g.full p = true) (apart : Apart P E s (p.ren k)) :
    s.load P (p.ren k) ≠ .error .uninit := by
  intro h'
  rw [Gaps.full_iff] at h
  rcases load_uninit typed hT h' with h₀ | ⟨ρ, a, hs, ho, ha, hu⟩
  · exact F.storage hG h.1 h₀
  · have := h.2 _ (F.not_hole hG ho ha hu (apart hs ho ha))
    rcases hs with hs | hs
    · exact Bool.eq_false_iff.1 this.1 (Place.within_iff.2 ⟨rfl, hs⟩)
    · exact Bool.eq_false_iff.1 this.2 (Place.within_iff.2 ⟨rfl, hs⟩)

theorem Filled.operand (F : Filled P E (lacks G) s) (hG : G k = g.lack) {S : Block → Ty} (typed : Typed P S s)
    {o : Operand} {T : Ty} (hT : (o.ren k).ty P = some T) (h : g.operand o = some g')
    (apart : ∀ p ∈ o.places, Apart P E s (p.ren k)) : s.operand P (o.ren k) ≠ .error .uninit := by
  cases o with
  | const => simp [Operand.ren, State.operand]
  | copy p =>
    simp only [Gaps.operand, Option.ite_none_right_eq_some] at h
    simp only [Operand.ren, State.operand, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨F.load hG typed (Operand.ty_place hT (p := p.ren k) rfl).1 h.1 (apart p (.head _)), fun _ _ => by simp⟩
  | move p =>
    simp only [Gaps.operand, Option.ite_none_right_eq_some] at h
    simp only [Operand.ren, State.operand, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨F.load hG typed (Operand.ty_place hT (p := p.ren k) rfl).1 h.1 (apart p (.head _)),
      fun _ _ => ⟨write_uninit, fun _ _ => by simp⟩⟩

/-! ## What the check finds out about an expression -/

theorem Expr.op_ren {e : Expr} {π : List Proj} {o' : Operand} (h : (e.ren k).Op π o') : ∃ o, o' = o.ren k ∧ e.Op π o := by
  induction e generalizing π with
  | op o => cases h; exact ⟨o, rfl, .op⟩
  | pair a b iha ihb =>
    cases h with
    | fst h => obtain ⟨o, ho, h⟩ := iha h; exact ⟨o, ho, .fst h⟩
    | snd h => obtain ⟨o, ho, h⟩ := ihb h; exact ⟨o, ho, .snd h⟩
  | left a t ih => cases h with | left h => obtain ⟨o, ho, h⟩ := ih h; exact ⟨o, ho, .left h⟩
  | right t a ih => cases h with | right h => obtain ⟨o, ho, h⟩ := ih h; exact ⟨o, ho, .right h⟩

theorem Operand.move_ren {o : Operand} {p : Place} (h : .move p = o.ren k) : ∃ q, p = q.ren k ∧ o = .move q := by
  cases o <;> simp only [Operand.ren, reduceCtorEq, Operand.move.injEq] at h
  exact ⟨_, h, rfl⟩

theorem Rvalue.moves_ren {e : Rvalue} {p : Place} (h : (e.ren k).Moves p) : ∃ q, p = q.ren k ∧ e.Moves q := by
  have ex : ∀ {a : Expr} {π}, (a.ren k).Op π (.move p) → ∃ q, p = q.ren k ∧ a.Op π (.move q) := fun h => by
    obtain ⟨o, ho, h⟩ := Expr.op_ren h
    obtain ⟨q, hq, rfl⟩ := Operand.move_ren ho
    exact ⟨q, hq, h⟩
  cases e with
  | make a | compute a => obtain ⟨π, h⟩ := h; obtain ⟨q, hq, h⟩ := ex h; exact ⟨q, hq, π, h⟩
  | box o =>
    obtain ⟨π, hπ, h⟩ := h
    obtain ⟨q, hq, rfl⟩ := Operand.move_ren h
    exact ⟨q, hq, π, hπ, rfl⟩
  | ref | tag | input => obtain ⟨_, h⟩ := h; cases h

theorem Gaps.operand_holes {o : Operand} (h : g.operand o = some g') : g'.live = g.live ∧
    ∀ {p}, p ∈ g.holes ∨ o = .move p → p ∈ g'.holes := by
  cases o with
  | const => cases h; exact ⟨rfl, fun h => h.resolve_right (by simp)⟩
  | copy =>
    simp only [Gaps.operand, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, fun h => h.resolve_right (by simp)⟩
  | move q =>
    simp only [Gaps.operand, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hf, rfl⟩ := h
    refine ⟨rfl, fun {p} h => Gaps.mem_take.2 ?_⟩
    rcases h with h | h
    · exact .inr ⟨h, ((Gaps.full_iff.1 hf).2 p h).2⟩
    · cases h; exact .inl rfl

theorem Gaps.expr_holes {e : Expr} (h : g.expr e = some g') : g'.live = g.live ∧
    ∀ {p}, (p ∈ g.holes ∨ ∃ π, e.Op π (.move p)) → p ∈ g'.holes := by
  induction e generalizing g g' with
  | op o =>
    have ⟨h₁, h₂⟩ := operand_holes h
    exact ⟨h₁, fun h => h₂ (h.imp_right fun ⟨_, h⟩ => by cases h; rfl)⟩
  | pair a b iha ihb =>
    simp only [Gaps.expr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g₁, h₁, h₂⟩ := h
    have ⟨a₁, a₂⟩ := iha h₁
    have ⟨b₁, b₂⟩ := ihb h₂
    refine ⟨b₁.trans a₁, fun h => b₂ ?_⟩
    rcases h with h | ⟨π, h⟩
    · exact .inl (a₂ (.inl h))
    · cases h with
      | fst h => exact .inl (a₂ (.inr ⟨_, h⟩))
      | snd h => exact .inr ⟨_, h⟩
  | left a t ih =>
    have ⟨h₁, h₂⟩ := ih h
    exact ⟨h₁, fun h => h₂ (h.imp_right fun ⟨_, h⟩ => by cases h with | left h => exact ⟨_, h⟩)⟩
  | right t a ih =>
    have ⟨h₁, h₂⟩ := ih h
    exact ⟨h₁, fun h => h₂ (h.imp_right fun ⟨_, h⟩ => by cases h with | right h => exact ⟨_, h⟩)⟩

theorem Gaps.rvalue_holes {e : Rvalue} (h : g.rvalue e = some g') : g'.live = g.live ∧
    ∀ {p}, (p ∈ g.holes ∨ e.Moves p) → p ∈ g'.holes := by
  cases e with
  | make a => exact expr_holes h
  | compute a => exact expr_holes h
  | box o =>
    have ⟨h₁, h₂⟩ := operand_holes h
    exact ⟨h₁, fun h => h₂ (h.imp_right fun ⟨_, _, h⟩ => h.symm)⟩
  | ref | tag =>
    simp only [Gaps.rvalue, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, fun h => h.resolve_right fun ⟨_, h⟩ => by cases h⟩
  | input => cases h; exact ⟨rfl, fun h => h.resolve_right fun ⟨_, h⟩ => by cases h⟩

/-- `Filled` for more places that may be missing at level `k`. -/
theorem Filled.level {M : Place → Prop} (F : Filled P E ⟨(lacks G).live, fun p => (lacks G).hole p ∨ M p⟩ s)
    (hG : G k = g.lack) (live : g'.live = g.live) (hole : ∀ {p}, p ∈ g.holes → p ∈ g'.holes)
    (hM : ∀ {p}, M p → ∃ q, p = q.ren k ∧ q ∈ g'.holes) : Filled P E (lacks (put G k g'.lack)) s := by
  refine F.mono (fun ⟨i, x, e, h⟩ => ⟨i, x, e, ?_⟩) (fun _ h => ?_) id
  · by_cases hi : i = k
    · subst hi; rw [put_same] at h; rw [hG]; simpa only [Gaps.lack, live] using h
    · rwa [put_other _ _ hi] at h
  · rcases h with ⟨i, q, e, h⟩ | h
    · refine ⟨i, q, e, ?_⟩
      by_cases hi : i = k
      · subst hi; rw [put_same]; rw [hG] at h; exact hole h
      · rwa [put_other _ _ hi]
    · obtain ⟨q, e, h⟩ := hM h
      exact ⟨k, q, e, by rw [put_same]; exact h⟩

theorem Filled.expr {e : Expr} {T : Ty} (hT : (e.ren k).ty P = some T) {S : Block → Ty} (typed : Typed P S s)
    (sep : Separate P s) (F : Filled P E (lacks G) s) (hG : G k = g.lack) (h : g.expr e = some g')
    (apart : ∀ p ∈ e.places, Apart P E s (p.ren k)) : s.expr P (e.ren k) ≠ .error .uninit := by
  induction e generalizing T g g' s G with
  | op o => exact F.operand hG typed hT h apart
  | pair a b iha ihb =>
    simp only [Gaps.expr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g₁, h₁, h₂⟩ := h
    simp only [Expr.ren, Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, U, hU, rfl⟩ := hT
    simp only [Expr.ren, State.expr, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨iha hT typed sep F hG h₁ fun p hp => apart p (List.mem_append_left _ hp), fun ⟨v, s₁⟩ hv =>
      ⟨?_, fun _ _ => by simp⟩⟩
    have M := (expr_ok hT typed hv).moved
    have holes := Gaps.expr_holes h₁
    have F₁ := F.moved sep M.env M.at (fun ⟨_, h⟩ => by
      obtain ⟨t, ht, _⟩ := h.type hT
      exact ((Operand.ty_place ht rfl).2.resolve_right (by simp)).2) fun _ => M.val _
    refine ihb hU (M.typed typed) (sep.mono M.at) (F₁.level (g' := g₁) hG holes.1 (fun h => holes.2 (.inl h))
      fun ⟨π, h⟩ => ?_) (put_same ..) h₂ fun p hp _ _ hπ ho ha => apart p (List.mem_append_right _ hp) hπ ho (M.at ha)
    obtain ⟨o, ho, h⟩ := Expr.op_ren h
    obtain ⟨q, rfl, rfl⟩ := Operand.move_ren ho
    exact ⟨q, rfl, holes.2 (.inr ⟨π, h⟩)⟩
  | left a t ih | right t a ih =>
    simp only [Expr.ren, Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [Expr.ren, State.expr, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨ih hT typed sep F hG h apart, fun _ _ => by simp⟩

theorem Filled.tag (F : Filled P E (lacks G) s) (hG : G k = g.lack) (values : List Int) : ∀ {p : Place},
    g.way ⟨p.var, List.replicate (values.length - 1) .right ++ p.path⟩ = true → Apart P E s (p.ren k) →
    s.tag P (p.ren k) values ≠ .error .uninit := by
  induction values with
  | nil => intro p _ _; simp [State.tag]
  | cons n ns ih =>
    intro p h apart
    cases ns with
    | nil => simp [State.tag]
    | cons m ns =>
      have e : List.replicate ((n :: m :: ns).length - 1) Proj.right ++ p.path =
          List.replicate ((m :: ns).length - 1) .right ++ (.right :: p.path) := by
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [e] at h
      have h₁ := Gaps.way_prefix h
      simp only [State.tag, ne_eq, bind_err, not_or, not_exists, not_and]
      refine ⟨F.way hG (Gaps.way_prefix (κ := [.right]) h₁) fun hπ _ ho ha => apart (.inl hπ) ho ha, fun a ha =>
        ⟨read_uninit, fun v hv => ?_⟩⟩
      split
      · simp
      · refine ih (p := ⟨p.var, .right :: p.path⟩) h fun {π a} hπ ho ha => apart ?_ ho ha
        rcases hπ with hπ | hπ
        · exact (List.suffix_cons_iff.1 hπ).elim (fun h => .inr (h ▸ List.suffix_cons ..)) .inl
        · exact .inr ((List.suffix_cons ..).trans hπ)
      · intro h'
        have ho : (P.ty (enc k p.var)).owned p.path = true := by
          simp only [Except.error.injEq] at h'
          unfold Place.missing at h'
          split at h'
          · next own => exact own
          · cases h'
        have := F.not_hole hG ho (addr_ok ha) (read_ok.1 hv) (apart (.inl (List.suffix_refl _)) ho (addr_ok ha))
        have := (Place.within_iff.1 ((Gaps.way_iff.1 h₁).2 _ this
          (Place.within_iff.2 ⟨rfl, List.suffix_cons ..⟩))).2.length_le
        simp only [List.length_cons] at this; omega
      · simp

theorem Filled.rvalue {e : Rvalue} {T : Ty} (hT : (e.ren k).ty P = some T) {S : Block → Ty} (typed : Typed P S s)
    (sep : Separate P s) (F : Filled P E (lacks G) s) (hG : G k = g.lack) (h : g.rvalue e = some g')
    (apart : ∀ p ∈ e.places, Apart P E s (p.ren k)) : s.rvalue P (e.ren k) ≠ .error .uninit := by
  cases e with
  | make a =>
    rcases Rvalue.make_ty hT with hT | ⟨q, hq, _, _, ht⟩
    · exact F.expr hT typed sep hG h apart
    · obtain ⟨p, rfl, rfl⟩ : ∃ p, a = .op (.move p) ∧ q = p.ren k := by
        cases a with
        | op o => cases o <;> simp_all [Expr.ren, Operand.ren]
        | _ => simp [Expr.ren] at hq
      simp only [Gaps.rvalue, Gaps.expr, Gaps.operand, Option.ite_none_right_eq_some] at h
      simp only [Rvalue.ren, Expr.ren, Operand.ren, State.rvalue, State.expr, State.operand, ne_eq, bind_err, not_or,
        not_exists, not_and]
      exact ⟨F.load hG typed ht h.1 (apart p (.head _)), fun _ _ => ⟨write_uninit, fun _ _ => by simp⟩⟩
  | input => simp [Rvalue.ren, State.rvalue]
  | ref r w p =>
    simp only [Gaps.rvalue, Option.ite_none_right_eq_some] at h
    obtain ⟨u, hu, _⟩ := Rvalue.ref_type hT
    simp only [Rvalue.ren, State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨F.load hG typed hu h.1 (apart p (.head _)), fun _ _ => by simp⟩
  | tag p values =>
    simp only [Gaps.rvalue, Option.ite_none_right_eq_some] at h
    simp only [Rvalue.ren, State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨F.tag hG values h.1 (apart p (.head _)), fun _ _ => by simp⟩
  | box o =>
    simp only [Rvalue.ren, Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [Rvalue.ren, State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨F.operand hG typed hT h apart, fun _ _ => by simp⟩
  | compute a two =>
    simp only [Rvalue.ren, Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T', hT, _⟩ := hT
    simp only [Rvalue.ren, State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨F.expr hT typed sep hG h apart, fun _ _ => by simp⟩

/-! ## A place behind a reference that is filled again -/

/-- What was at the address `a` was dropped or moved just now, through a reference. The instruction at `n` puts a new value
there. -/
def Refill (P : System) (n : Node) (s : State) (a : Addr) : Prop :=
  ∃ d e n', P.code n = some (.assign d (.make e) n') ∧ e.moves = true ∧ d.owned P = false ∧ At s d.var d.path a

theorem Refill.not {n : Node} {i : Instr} (hi : P.code n = some i) (hn : ∀ d e n', i ≠ .assign d (.make e) n')
    (a : Addr) : ¬ Refill P n s a := by
  rintro ⟨d, e, n', h, _⟩; exact hn d e n' (Option.some.inj (hi.symm.trans h))

theorem Expr.moves_op {e : Expr} (h : e.moves = true) {π : List Proj} {o : Operand} (ho : e.Op π o) (p : Place) :
    o ≠ .copy p := by
  induction ho with
  | op => rintro rfl; simp [Expr.moves] at h
  | fst _ ih => simp only [Expr.moves, Bool.and_eq_true] at h; exact ih h.1
  | snd _ ih => simp only [Expr.moves, Bool.and_eq_true] at h; exact ih h.2
  | left _ ih | right _ ih => exact ih h

theorem Expr.place_op {e : Expr} {p : Place} (h : p ∈ e.places) : ∃ π o, e.Op π o ∧ o.place = some p := by
  induction e with
  | op o =>
    refine ⟨[], o, .op, ?_⟩
    cases o <;> simp_all [Expr.places, Operand.places, Operand.place]
  | pair a b iha ihb =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨π, o, h, hp⟩ := iha h; exact ⟨_, o, .fst h, hp⟩
    · obtain ⟨π, o, h, hp⟩ := ihb h; exact ⟨_, o, .snd h, hp⟩
  | left a t ih => obtain ⟨π, o, h, hp⟩ := ih h; exact ⟨_, o, .left h, hp⟩
  | right t a ih => obtain ⟨π, o, h, hp⟩ := ih h; exact ⟨_, o, .right h, hp⟩

/-- The new value does not come from there: the reference is still in use, so what it leads to cannot be moved. -/
theorem Refill.apart {n n' : Node} {S : Block → Ty} (H : Laws P n) (h : Inv P n s S) {d : Place} {e : Rvalue}
    (hi : P.code n = some (.assign d e n')) {p : Place} (hp : p ∈ e.places) : Apart P (Refill P n s) s p := by
  rintro π a hπ own ha ⟨d', e', n'', hi', mv, ho, hd⟩
  cases hi.symm.trans hi'
  have wt := H.typed hi
  simp only [Instr.wellTyped, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at wt
  obtain ⟨⟨⟨⟨_, _, tyD⟩, _⟩, wt⟩, _⟩ := wt
  rw [tyD, Option.map_some, Option.map_eq_some_iff] at wt
  obtain ⟨T, hT, _⟩ := wt
  obtain ⟨κ, o, op, place⟩ := Expr.place_op hp
  obtain ⟨t, tyP, _, _, kind⟩ := Rvalue.Op.type (e := .make e') hT op place
  obtain ⟨rfl, _⟩ := kind.resolve_right fun h => Expr.moves_op mv op p h.1
  have acc : (⟨p, .deep, true⟩ : Access) ∈ (Instr.assign d (.make e') n').accesses :=
    List.mem_append_left _ (op.uses.2 _ (by simp [Operand.accesses]))
  have rel : Rel P n d.var d.path := rel_used H hi (p := d) (by
    have : d.path ≠ [] := fun h => by rw [Place.owned, h] at ho; cases ho
    simp [Instr.places, this]) (.inl ⟨[], rfl⟩)
  rcases h.order rel (.inr own) hd ha (Ty.owned_mutable own) with
    ⟨h₁, h₂⟩ | ⟨ρ, σ, μ, b, r, w, t, l, L, left, rfl, _, _, type, _, mem, loan, var, path, _⟩ |
      ⟨_, ρ, σ, μ, b, r, w, t, l, L, left, _, _, _, type, _⟩
  · rw [Place.owned, h₁, h₂, own] at ho; cases ho
  · have := no_conflict H hi mem (Rel.lv H (left ▸ rel) type) loan acc
    have reach : ∃ κ, L.place.path <:+ κ ++ p.path := by
      have := path.trans (List.suffix_append μ σ)
      rcases hπ with hπ | ⟨κ, hκ⟩
      · exact ⟨[], this.trans hπ⟩
      · exact ⟨κ, hκ ▸ this⟩
    obtain ⟨κ, reach⟩ := reach
    rw [Access.conflicts_of (a := ⟨p, .deep, true⟩) tyP var.symm (.inl rfl) reach (fun _ _ => rfl)] at this
    cases this
  · rw [left, Ty.not_owned type] at own; cases own

/-- The way to the place does not go through it. -/
theorem Refill.way {n n' : Node} {S : Block → Ty} (h : Inv P n s S) {d : Place} {e : Rvalue}
    (hi : P.code n = some (.assign d e n')) {π : List Proj} {a : Addr} (hπ : π <:+ d.path) (hne : π ≠ d.path)
    (ha : At s d.var π a) : ¬ Refill P n s a := by
  rintro ⟨d', e', n'', hi', _, _, hd⟩
  cases hi.symm.trans hi'
  obtain ⟨ν, hν⟩ := hπ
  have := ha.once h.acyclic (ρ := ν) (hν ▸ hd)
  subst this; exact hne hν

/-! ## Instructions -/

/-- What may be missing after the instruction, if `m` says what may be missing before. -/
def Instr.lack (m : Lack) : Instr → Lack
  | .assign d e _ => ⟨m.live, fun p => (m.hole p ∨ e.Moves p) ∧ p.within d = false⟩
  | .drop d _ => ⟨m.live, fun p => p = d ∨ m.hole p ∧ p.within d = false⟩
  | .storageLive x _ => ⟨fun y => m.live y ∨ y = x, fun p => p = ⟨x, []⟩ ∨ m.hole p ∧ p.within ⟨x, []⟩ = false⟩
  | .storageDead x _ => ⟨fun y => m.live y ∧ y ≠ x, fun p => m.hole p ∧ p.within ⟨x, []⟩ = false⟩
  | .switch o _ _ => ⟨m.live, fun p => m.hole p ∨ o = .move p⟩
  | _ => m

theorem holds_uninit {p : Place} : s.holds P p ≠ .error .uninit := by
  unfold State.holds
  split
  · simp only [ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨read_uninit, fun _ _ => by simp⟩
  · simp
  · simp
  · next h _ _ => simp only [ne_eq, Except.error.injEq]; exact h

theorem Rvalue.places_ren (e : Rvalue) : (e.ren k).places = e.places.map (Place.ren k) := by
  cases e with
  | make a | compute a => exact Expr.places_ren a
  | box o => exact Operand.places_ren o
  | _ => rfl

/-- **An instruction that passed the check** does not need anything that is missing. -/
theorem step_ready {n : Node} {S : Block → Ty} (H : Laws P n) (h : Inv P n s S) {c : Instr}
    (hi : P.code n = some (c.ren k)) {l : List (Node × Gaps)} (hc : g.after c = some l)
    (F : Filled P (Refill P n s) (lacks G) s) (hG : G k = g.lack) : step P ⟨n, s⟩ ≠ .error .uninit := by
  have wt := H.typed hi
  have typed := h.typed
  have sep : Separate P s := h.separate
  simp only [step, hi]
  cases c with
  | assign d e n' =>
    simp only [Gaps.after, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
    obtain ⟨g₁, hg, hw, _⟩ := hc
    simp only [Instr.ren, Instr.wellTyped, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at wt
    obtain ⟨⟨⟨⟨mutD, _, tyD⟩, _⟩, wt⟩, tk⟩ := wt
    rw [tyD, Option.map_some, Option.map_eq_some_iff] at wt
    obtain ⟨T, hT, _⟩ := wt
    simp only [Instr.ren, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨F.rvalue hT typed sep hG hg fun p hp => Refill.apart H h hi (by
      rw [Rvalue.places_ren]; exact List.mem_map_of_mem hp), fun ⟨v, s₁⟩ hr => ⟨?_, fun _ _ =>
        ⟨write_uninit, fun _ _ => by simp⟩⟩⟩
    obtain ⟨S', E⟩ := rvalue_eval typed hT hr
    have holes := Gaps.rvalue_holes hg
    have F₁ := F.taken sep E.env (E.old typed) fun ha => E.val _ (ha.typed typed).1
    refine (F₁.level (g' := g₁) hG holes.1 (fun h => holes.2 (.inl h)) fun h => ?_).way (put_same ..) hw
      fun hπ hne _ ha hE => hE.elim (Refill.way h hi hπ hne (E.old typed ha)) fun ⟨p, hp, ho, hb⟩ => by
        have hp' := (hp.spec hT).2.2.2.resolve_left (by simp [ho])
        exact take_apart H h hi hp' hT tyD mutD (Rvalue.taken_ok tk hp').1 (.inl (List.suffix_refl _)) hπ
          (.inl (List.suffix_refl _)) hb (E.old typed ha)
    obtain ⟨q, hq, h⟩ := Rvalue.moves_ren h
    exact ⟨q, hq, holes.2 (.inr h)⟩
  | drop p n' =>
    simp only [Gaps.after, Option.ite_none_right_eq_some] at hc
    have drops : ∀ {a} v, (do
        let s ← s.dropVal s.next v
        let s ← s.write a .uninit
        .ok (some ⟨enc k n', s⟩) : Except Err (Option Config)) ≠ .error .uninit := fun v => by
      simp only [ne_eq, bind_err, not_or, not_exists, not_and]
      exact ⟨dropVal_uninit, fun _ _ => ⟨write_uninit, fun _ _ => by simp⟩⟩
    simp only [Instr.ren, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨F.way hG hc.1 fun _ _ _ _ => Refill.not hi (by simp [Instr.ren]) _, fun a ha => ⟨read_uninit, fun v hv => ?_⟩⟩
    split
    · simp only [bind, Except.bind]
      exact drops v
    · rw [bind_err, not_or]
      refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => drops v h⟩
      cases (check_uninit (read_ok.1 hv) h).1
  | storageLive x n' => simp only [Instr.ren]; split <;> simp
  | storageDead x n' =>
    simp only [Instr.ren]
    split
    · simp
    · simp only [ne_eq, bind_err, not_or, not_exists, not_and]; exact ⟨free_uninit, fun _ _ => by simp⟩
  | goto n' => simp [Instr.ren]
  | switch o cs b =>
    simp only [Gaps.after, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨g₁, hg, _⟩ := hc
    have hT : (o.ren k).ty P = some .int := by simpa [Instr.ren, Instr.wellTyped] using wt
    simp only [Instr.ren, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨F.operand hG typed hT hg fun _ _ _ _ _ _ _ => Refill.not hi (by simp [Instr.ren]) _, fun _ _ => ?_⟩
    split <;> simp
  | test p a b =>
    simp only [Instr.ren, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨holds_uninit, fun _ _ => by simp⟩
  | call | ret | resume => simp [Instr.ren]
  | unreachable => simp [Instr.ren]

/-- After an assignment only that is missing which was missing before or was moved, and it is not a part of `d`. -/
theorem Assign.filled {n n' : Node} {s s' : State} {S S' : Block → Ty} {d : Place} {e : Rvalue} {T Td : Ty} {c : Addr}
    (A : Assign P n n' s s' S S' d e T Td c) {m : Lack} (F : Filled P (Refill P n s) m s) :
    Filled P (Refill P n' s') ((Instr.assign d e n').lack m) s' where
  live h := by rw [A.env]; exact F.live h
  hole {y π a} ho ha hu := by
    -- a place that was to be filled is `d`, and now it has a value
    have filled : (∀ ρ, a ≠ c.sub ρ) → ¬ Refill P n s a := by
      rintro hac ⟨d', e', n'', hi', _, _, hc'⟩
      cases A.hi.symm.trans hi'
      exact hac [] (hc'.det A.atC)
    have hole : (∀ ρ, a ≠ c.sub ρ) → ¬ Hole P n s a := by
      rintro hac ⟨d', e', n'', hi', _, hc'⟩
      cases A.hi.symm.trans hi'
      exact hac [] (hc'.det A.atC)
    rcases A.path (.inr ho) ha with ⟨b, hc, hn⟩ | ⟨κ, ρ, rfl, _, ⟨t, ht⟩, ⟨h, _⟩ | ⟨x, τ, hs, b⟩⟩
    · have hw : (⟨y, π⟩ : Place).within d = false := Bool.eq_false_iff.2 fun h => by
        obtain ⟨h₁, hs⟩ := Place.within_iff.1 h
        exact hn _ hs (by rw [show y = d.var from h₁]; exact A.atC)
      rcases A.kept (.inr ho) b hc with h' | ⟨p, ρ, π₀, b', hp, rfl, _, h₀, hb', rfl, hu', ⟨rfl, rfl, _⟩ | tk⟩
      · exact .inl ⟨.inl ((F.hole ho b (h'.uninit_iff.1 hu)).resolve_right (filled hc)), hw⟩
      · obtain ⟨rfl, _⟩ := (Walk.sub (by rw [hu]; simp)).stop (.inr hu')
        exact .inl ⟨.inr hp, hw⟩
      · obtain ⟨b₁, h₁, h₂, _⟩ := A.left tk
        cases hb'.det h₁
        cases A.gone tk (.inr ho) ha hn h₀ hb'
        obtain ⟨e', n'', hi', hm⟩ := Program.filled_iff.1 (A.taken tk).2
        exact .inr ⟨p, e', n'', hi', hm, tk.2, by simpa using h₂⟩
    · exact absurd hu (A.new h)
    · have hu := (A.keptS hs ht b).uninit_iff.1 hu
      by_cases ho' : (P.ty x).owned τ = true
      · exact absurd hu (A.full hs ht b ho')
      · exact absurd (A.inv.init (A.relS hs) b (by simpa using ho') hu) (hole (A.apart hs ht b))

end

end Safety
