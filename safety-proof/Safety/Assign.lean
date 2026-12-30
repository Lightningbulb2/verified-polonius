/-
# Assignments keep the invariant

An assignment `d = e` writes a new value to one address, `c`. A place that did not go through `c` is where it was
before. One that goes through `c` is now in the new value, or where another place led to before the assignment, its
source (`Safety/Source.lean`).

So for two places at the same address there are four cases: each goes through `c`, or not.
-/
import Safety.Source

namespace Safety

variable {P : System}

/-- The instruction `d = move p` writes to both places. So, if they are not parts of each other, no place on the way to one
of them and none behind `p` is at the address of the other one. -/
theorem take_apart {n n' : Node} {s : State} {S : Block → Ty} (H : Laws P n) (h : Inv P n s S) {d p : Place} {e : Rvalue}
    (hi : P.code n = some (.assign d e n')) (tk : e.Takes P p) {T Td : Ty} (ty : e.ty P = some T)
    (tyD : (P.ty d.var).at d.path = some Td) (mutD : (P.ty d.var).mutable d.path = true) (hov : d.overlaps p = false)
    {π ρ : List Proj} {a : Addr} (hπ : π <:+ p.path ∨ p.path <:+ π) (hρ : ρ <:+ d.path)
    (hd : p.path <:+ π ∨ ρ = d.path) (h₁ : At s p.var π a) (h₂ : At s d.var ρ a) : False := by
  obtain ⟨acc, _, ⟨t, tyP⟩, _⟩ := tk.moves.spec ty
  have relP : Rel P n p.var π := rel_used H hi (List.mem_append_left _ tk.places)
    (hπ.symm.imp_left fun ⟨κ, h⟩ => ⟨κ, h.symm⟩)
  have relD : Rel P n d.var ρ := by
    by_cases h₀ : d.path = []
    · rw [h₀] at hρ; rw [List.suffix_nil.1 hρ]; exact .inr rfl
    · exact rel_used H hi (p := d) (by simp [Instr.places, h₀]) (.inr hρ)
  have mutρ : (P.ty d.var).mutable ρ = true := by obtain ⟨ν, hν⟩ := hρ; exact Ty.mutable_prefix (hν ▸ mutD)
  rcases h.order relP relD h₁ h₂ mutρ with ⟨hv, rfl⟩ |
    ⟨ρ', σ, μ, _, r, w, _, l, L, left, right, _, _, type, _, mem, loan, var, path, _⟩ |
      ⟨_, ρ', σ, μ, _, r, w, _, l, L, left, right, _, _, type, _, mem, loan, var, path, _⟩
  · refine Bool.eq_false_iff.1 hov (Place.overlaps_iff.2 ⟨hv.symm, ?_⟩)
    rcases hd with hd | rfl
    · exact .inr (hd.trans hρ)
    · exact hπ
  · -- `p` would come from a loan of `d`
    have := no_conflict H hi mem ((left ▸ relP).lv H type) loan (a := ⟨d, e.writeDepth, true⟩) (by simp [Instr.accesses])
    rw [Access.conflicts_of (a := ⟨d, e.writeDepth, true⟩) (κ := []) tyD var.symm (.inl rfl)
      ((right ▸ path.trans (List.suffix_append μ σ)).trans hρ) fun κ' h => by
        obtain rfl := List.suffix_nil.1 h
        cases e <;> simp [Rvalue.writeDepth, Depth.reaches]] at this
    cases this
  · -- `d` would come from a loan of `p`
    have := no_conflict H hi mem ((left ▸ relD).lv H type) loan (List.mem_append_left _ acc)
    have reach : ∃ κ, L.place.path <:+ κ ++ p.path := by
      have := path.trans (List.suffix_append μ σ)
      rw [← right] at this
      rcases hπ with hπ | ⟨κ, hκ⟩
      · exact ⟨[], this.trans hπ⟩
      · exact ⟨κ, hκ ▸ this⟩
    obtain ⟨κ, reach⟩ := reach
    rw [Access.conflicts_of (a := ⟨p, .deep, true⟩) tyP var.symm (.inl rfl) reach (fun _ _ => rfl)] at this
    cases this

/-- Everything the proof needs to know about an assignment `d = e` at node `n`, from state `s` to `s'`. `T` is
the type of `e`. -/
structure Assign (P : System) (n n' : Node) (s s' : State) (S S' : Block → Ty) (d : Place) (e : Rvalue)
    (T Td : Ty) (c : Addr) : Prop where
  H : Laws P n
  inv : Inv P n s S
  hi : P.code n = some (.assign d e n')
  ty : e.ty P = some T
  tyD : (P.ty d.var).at d.path = some Td
  mutD : (P.ty d.var).mutable d.path = true
  le : TyLe (Le P (mid n)) true T Td
  atC : At s d.var d.path c
  env : s'.env = s.env
  typed' : Typed P S' s'
  /-- Outside of `c`, only the values that `e` moved away are missing. -/
  old : ∀ {a}, (∀ ρ, a ≠ c.sub ρ) → a.block < s.next → Alike (s'.val a) (s.val a) ∨
    ∃ p ρ b, e.Moves p ∧ At s p.var p.path b ∧ a = b.sub ρ ∧ s'.val b = some .uninit
  newC : s'.val c ≠ none
  /-- The new value is complete. -/
  new : ∀ {κ a}, New e c s.next κ a → s'.val a ≠ some .uninit
  /-- Pointers in the new value lead to sources, or to the new block. -/
  next : ∀ {κ a b v}, New e c s.next κ a → s'.val a = some v → v.target = some b →
    (New e c s.next (.deref :: κ) b ∧ s'.val b ≠ none) ∨ ∃ x τ, e.Src (.deref :: κ) x τ ∧ At s x τ b
  /-- What a variable owns of its source has values. (What lies behind a reference has, by `Inv.init`.) -/
  full : ∀ {κ x τ t a}, e.Src κ x τ → T.at κ = some t → At s x τ a → (P.ty x).owned τ = true →
    s.val a ≠ some .uninit
  /-- Nothing is moved twice. -/
  alone : ∀ {π₁ π₂ p q}, e.Op π₁ (.move p) → e.Op π₂ (.move q) → π₁ ≠ π₂ → p.overlaps q = false
  emptied : ∀ {p}, e.Moves p → ∃ a, At s p.var p.path a ∧ (s'.empty a ∨ ∃ ρ, a = c.sub ρ)
  /-- If `e` takes a value from behind a reference, then the next instruction puts a new one there. -/
  taken : ∀ {p}, e.Takes P p → d.overlaps p = false ∧ P.filled p n' = true
  /-- What was moved away does not lead to `d` any more. -/
  stays : ∀ {p κ}, e.Moves p → d.var = p.var → d.path = κ ++ p.path → κ = []
  /-- `e` is not a borrow of something that `d` is a part of. -/
  around : e.around d = false
  typeC : (S' c.block).at c.path = some Td.erase
  typeN : ∀ {o}, e = .box o → ∃ t, T = .box t ∧ S' s.next = t.erase
  /-- There are no other new blocks. -/
  fresh : ∀ {a}, s.next ≤ a.block → s'.val a ≠ none → ∃ κ, New e c s.next κ a
  /-- The number for the variant of an enum is the right one. -/
  tags : ∀ {p vs}, e = .tag p vs → ∃ j z, s'.val c = some (.int z) ∧ vs[j]? = some z ∧ Variant s p vs.length j

theorem TyLe.le_trans {p : Nat} {s t u : Ty} {full : Bool} (h₁ : TyLe (Le P p) full s t)
    (h₂ : TyLe (Le P p) full t u) : TyLe (Le P p) full s u :=
  TyLe.trans (R := Le P p) Le.trans h₁ h₂

theorem Ty.reg_of_at {t u : Ty} {π : List Proj} {r : Region} {w : Mut} (h : t.at π = some (.ref r w u)) :
    t.reg π = some r := by simp [Ty.reg, h]

namespace Assign

variable {n n' : Node} {s s' : State} {S S' : Block → Ty} {d : Place} {e : Rvalue} {T Td : Ty} {c : Addr}
  (A : Assign P n n' s s' S S' d e T Td c)
include A

omit A in
theorem succ : n' ∈ (Instr.assign d e n').succs := by simp [Instr.succs]

omit A in
theorem defs {y : Var} : y ∈ (Instr.assign d e n').defs ↔ d.path = [] ∧ y = d.var := by
  simp only [Instr.defs]; split <;> simp_all

omit A in
theorem write_mem : (⟨d, e.writeDepth, true⟩ : Access) ∈ (Instr.assign d e n').accesses := by simp [Instr.accesses]

theorem leads : (P.sure (start n)).Leads P (.assign d e n') n' (P.sure (start n')) :=
  Safety.leads A.H A.hi succ A.inv.sure

/-- No live loan of a place that the assignment writes. -/
theorem noWrite {r : Region} {l : Node} {L : Loan} (h : In P (start n) r l) (hr : Lv P r (start n))
    (hl : P.loan l = some L) (hv : L.place.var = d.var) (hp : L.place.path <:+ d.path) : False := by
  have := no_conflict A.H A.hi h hr hl write_mem
  rw [Access.conflicts_of (a := ⟨d, e.writeDepth, true⟩) (κ := []) A.tyD hv.symm (.inl rfl) hp fun κ' h => by
    obtain rfl := List.suffix_nil.1 h
    cases e <;> simp [Rvalue.writeDepth, Depth.reaches]] at this
  cases this

theorem shapeC {y : Var} {ρ : List Proj} {t : Ty} (hy : At s y ρ c) (ht : (P.ty y).at ρ = some t) :
    T.Like t :=
  A.le.1.trans (.of_eq (A.atC.same_shape A.inv.typed hy A.tyD ht))

/-- Two places on the same path that are both at `c` are the same. -/
theorem onceC {y : Var} {ρ ρ' π : List Proj} (h₁ : At s y ρ c) (h₂ : At s y ρ' c) (h₃ : ρ <:+ π) (h₄ : ρ' <:+ π) :
    ρ = ρ' := h₁.once_on A.inv.acyclic h₂ h₃ h₄

/-- What counts and is at a part of `c` goes through `c`, as the assignment destroys this part. -/
theorem partC {y : Var} {π ρ : List Proj} (hr : Rel P n y π) (h : At s y π (c.sub ρ)) :
    .deref ∉ ρ ∧ ∃ π₀, π = ρ ++ π₀ ∧ At s y π₀ c := by
  have hv := A.inv.there hr h
  have hd := (State.val_prefix hv).2
  have hw := Walk.sub hv
  have ⟨u, hu⟩ := A.atC.walk_typed A.inv.typed A.tyD hw
  refine ⟨hd, ?_⟩
  rcases through A.H A.hi A.inv write_mem A.tyD A.mutD A.atC hw (Ty.fields_owned hu hd) (fun κ' h => by
    cases e <;> simp only [Rvalue.writeDepth, Depth.reaches, decide_eq_true_eq] <;>
      exact fun h' => hd (h.subset h')) hr h with ⟨rfl, rfl⟩ | ⟨_, h⟩
  · exact ⟨_, rfl, A.atC⟩
  · exact h

/-- If a variable owns `d`, nothing else that counts is at its address. -/
theorem only {y : Var} {π : List Proj} (h : Rel P n y π) (hy : At s y π c) (ho : (P.ty d.var).owned d.path = true) :
    y = d.var ∧ π = d.path := by
  rcases through A.H A.hi A.inv write_mem A.tyD A.mutD A.atC (κ := []) (a := c) rfl rfl (fun κ' h => by
    obtain rfl := List.suffix_nil.1 h
    cases e <;> simp [Rvalue.writeDepth, Depth.reaches]) h hy with h | ⟨h, _⟩
  · exact h
  · rw [Place.owned, ho] at h; cases h

section source
variable {κ : List Proj} {x : Var} {τ : List Proj} (h : e.Src κ x τ) {t : Ty} (ht : T.at κ = some t)
include h

/-- Sources count. -/
theorem relS : Rel P n x τ := ((h.known A.H A.hi).start A.H A.hi).rel

include ht
/-- A place derived from the source would be invalid now, so there is none. -/
theorem noSource {y : Var} {π : List Proj} (hr : Rel P n y π) (h' : Der P (start n) s y π x τ)
    (hm : T.mutable κ = true ∨ (P.ty y).mutable π = true) : False := by
  obtain ⟨ρ, σ, μ, _, r, w, _, l, L, rfl, rfl, _, _, type, _, mem, loan, var, path, kind⟩ := h'
  exact h.noLoan A.ty ht A.H A.hi mem (hr.lv A.H type) loan var
    (path.trans (List.suffix_append ..)) (hm.imp_right fun hm => (kind hm).1)

/-- A source that is at the address of `d` is `d` itself. -/
theorem sourceC (hx : At s x τ c) : x = d.var ∧ τ = d.path := by
  have rel : Rel P n d.var d.path := by
    by_cases h₀ : d.path = []
    · rw [h₀]; exact .inr rfl
    · exact ((known_used (p := d) A.H A.hi (by simp [Instr.places, h₀])).start A.H A.hi).rel
  rcases A.inv.order (A.relS h) rel hx A.atC A.mutD with h' | h' | ⟨_, h'⟩
  · exact h'
  · -- the source would come from a loan of `d`
    obtain ⟨ρ, σ, μ, _, r, w, _, l, L, rfl, right, _, _, type, _, mem, loan, var, path, _⟩ := h'
    exact (A.noWrite mem ((A.relS h).lv A.H type) loan var (right ▸ path.trans (List.suffix_append ..))).elim
  · exact (A.noSource h ht rel h' (.inr A.mutD)).elim

/-- A source is not a part of what is overwritten. -/
theorem apart {a : Addr} (ha : At s x τ a) (ρ : List Proj) : a ≠ c.sub ρ := by
  rintro rfl
  obtain ⟨hd, μ, rfl, hc⟩ := A.partC (A.relS h) ha
  have hT := h.type A.ty ht
  -- the path `ρ` begins behind a pointer in the new value: so `c` itself is a source
  have split : ∀ {κ' π ν : List Proj}, κ' ++ π = ρ ++ μ → (∃ κ₂, κ' = ρ ++ κ₂ ∧ μ = κ₂ ++ π) ∨
      ∃ ν, ν ≠ [] ∧ ρ = κ' ++ ν ∧ π = ν ++ μ := fun {κ' π _} h => by
    rcases List.append_eq_append_iff.1 h with ⟨ν, h₁, h₂⟩ | ⟨ν, h₁, h₂⟩
    · cases ν with
      | nil => exact .inl ⟨[], by simpa using h₁.symm, by simpa using h₂.symm⟩
      | cons σ ν => exact .inr ⟨_, by simp, h₁, h₂⟩
    · exact .inl ⟨ν, h₁, h₂⟩
  generalize hτ : ρ ++ μ = τ at h hT
  cases h with
  | @op _ π o p κ' ho hp hd' =>
    rcases split (ν := []) hτ.symm with ⟨κ₂, rfl, rfl⟩ | ⟨ν, _, rfl, _⟩
    · have hd₂ := (List.mem_append.1 hd').resolve_left hd
      have h₂ : e.Src (κ₂ ++ π) p.var (κ₂ ++ p.path) := .op ho hp hd₂
      obtain ⟨t₂, ht₂⟩ : ∃ t₂, T.at (κ₂ ++ π) = some t₂ := Ty.at_prefix (ρ := ρ) (by rwa [← List.append_assoc])
      obtain ⟨hv, hp'⟩ := A.sourceC h₂ ht₂ hc
      obtain ⟨rfl, _⟩ := Rvalue.Src.moved A.ty ho hp hd₂ ht₂ (.inr (by rw [hv, hp']; exact A.mutD))
      have hm : e.Moves p := by
        cases e with
        | make | box => exact ⟨π, ho⟩
        | ref | compute | tag | input => cases ho
      cases A.stays hm hv.symm hp'.symm
      cases hd₂
    · exact hd (List.mem_append_left _ hd')
  | @ref r m p κ' =>
    rcases split (ν := []) hτ.symm with ⟨κ₂, rfl, rfl⟩ | ⟨ν, hν, rfl, hp⟩
    · have h₂ : (Rvalue.ref r m p).Src (κ₂ ++ [.deref]) p.var (κ₂ ++ p.path) := .ref
      obtain ⟨t₂, ht₂⟩ : ∃ t₂, T.at (κ₂ ++ [.deref]) = some t₂ :=
        Ty.at_prefix (ρ := ρ) (by rwa [← List.append_assoc])
      obtain ⟨hv, hp'⟩ := A.sourceC h₂ ht₂ hc
      have := A.around
      rw [Rvalue.around, hv, ← hp', List.isSuffixOf_iff_suffix.2 (List.suffix_append ..)] at this
      simp at this
    · -- a reference has no parts
      obtain ⟨u, hu, rfl, _⟩ := Rvalue.ref_type A.ty
      obtain ⟨_, v, hv, _⟩ := hc.typed A.inv.typed
      obtain ⟨r', u', rfl, _⟩ := Ty.erase_ref (A.shapeC hc hv)
      rw [hp, Ty.at_append _ hv] at hu
      rcases List.eq_nil_or_concat ν with rfl | ⟨ν, σ, rfl⟩
      · exact hν rfl
      · rw [List.concat_eq_append] at hu
        obtain ⟨w, hw⟩ := Ty.at_prefix hu
        cases σ <;> simp [Ty.at, Ty.proj, Ty.unfold] at hw hd

end source

/-- What was at the address of a place that counts is still there, or it was moved away: with the place, or from behind
a reference. -/
theorem kept {y : Var} {π : List Proj} {a : Addr} (hr : Rel P n y π) (h : At s y π a) (hc : ∀ ρ, a ≠ c.sub ρ) :
    Alike (s'.val a) (s.val a) ∨ ∃ p ρ π₀ b, e.Moves p ∧ π = ρ ++ π₀ ∧ .deref ∉ ρ ∧ At s y π₀ b ∧ At s p.var p.path b ∧
      a = b.sub ρ ∧ s'.val b = some .uninit ∧
      ((y = p.var ∧ π₀ = p.path ∧ (P.ty y).owned π = true) ∨ e.Takes P p) := by
  refine (A.old hc (h.typed A.inv.typed).1).imp_right ?_
  rintro ⟨p, ρ, b, hp, hb, rfl, hu⟩
  have hv := A.inv.there hr h
  have hd := (State.val_prefix hv).2
  have hw := Walk.sub hv
  have ⟨acc, hm, ⟨t, ht⟩, own⟩ := hp.spec A.ty
  have ⟨u, hu'⟩ := hb.walk_typed A.inv.typed ht hw
  have ho := Ty.fields_owned hu' hd
  rcases through A.H A.hi A.inv (List.mem_append_left _ acc) ht hm hb hw ho
    (fun _ _ => rfl) hr h with ⟨rfl, rfl⟩ | ⟨ho', π₀, rfl, h₀⟩
  · exact ⟨p, ρ, _, b, hp, rfl, hd, hb, hb, rfl, hu, own.imp_left fun own =>
      ⟨rfl, rfl, by rw [Ty.owned_append _ ht, ho, Bool.and_true]; exact own⟩⟩
  · exact ⟨p, ρ, π₀, b, hp, rfl, hd, h₀, hb, rfl, hu, .inr (own.resolve_left (by simp [ho']))⟩

/-- Sources are still there. -/
theorem keptS {κ : List Proj} {x : Var} {τ : List Proj} {t : Ty} {a : Addr} (hs : e.Src κ x τ) (ht : T.at κ = some t)
    (h : At s x τ a) : Alike (s'.val a) (s.val a) := by
  refine (A.kept (A.relS hs) h (A.apart hs ht h)).resolve_right ?_
  rintro ⟨p, ρ, π₀, b, hp, hτ, hd, h₀, hb, _, _, ⟨hx, rfl, _⟩ | tk⟩
  · exact hs.not_moved A.ty A.alone hp hd hx hτ
  · obtain ⟨rfl, h'⟩ := tk.src hs
    cases h₀.once_on A.inv.acyclic hb (hτ ▸ List.suffix_append ..) (h' ▸ List.suffix_append ..)
    exact hs.not_moved A.ty A.alone hp hd rfl hτ

/-- A step from an address that is not a part of `c` was possible before. -/
theorem stepOld {σ : Proj} {a b : Addr} (h : Step s' σ a b) (hc : ∀ ρ, a ≠ c.sub ρ) (hb : a.block < s.next) :
    Step s σ a b := by
  rcases A.old hc hb with h' | ⟨_, ρ, a', _, _, rfl, hu⟩
  · exact h.alike h'.symm
  · exact absurd (State.empty_sub (.inr hu) ρ) h.not_empty

/-- What counts after the assignment did so before, except for `d` itself. -/
theorem relC {y : Var} {ρ : List Proj} (h : Rel P n' y ρ) (hy : At s y ρ c) : Rel P n y ρ := by
  by_cases hd : y ∈ (Instr.assign d e n').defs
  · obtain ⟨h₀, rfl⟩ := defs.1 hd
    cases A.onceC hy (h₀ ▸ A.atC) (List.suffix_refl _) List.nil_suffix
    exact .inr rfl
  · exact h.back A.H A.hi succ hd

theorem notDef {y : Var} {π : List Proj} (hn : ∀ ρ, ρ <:+ π → ¬ At s y ρ c) : y ∉ (Instr.assign d e n').defs := by
  intro hd
  obtain ⟨h₀, rfl⟩ := defs.1 hd
  exact hn [] List.nil_suffix (h₀ ▸ A.atC)

theorem relO {y : Var} {π : List Proj} (h : Rel P n' y π) (hn : ∀ ρ, ρ <:+ π → ¬ At s y ρ c) : Rel P n y π :=
  h.back A.H A.hi succ (A.notDef hn)

/-- Where a place is after the assignment, in terms of the state before. -/
theorem path {y : Var} {π : List Proj} {a : Addr} (hr : Rel P n' y π) (h : At s' y π a) :
    (At s y π a ∧ (∀ ρ, a ≠ c.sub ρ) ∧ ∀ ρ, ρ <:+ π → ¬ At s y ρ c) ∨
    ∃ κ ρ, π = κ ++ ρ ∧ At s y ρ c ∧ (∃ t, T.at κ = some t) ∧
      ((New e c s.next κ a ∧ s'.val a ≠ none) ∨ ∃ x τ, e.Src κ x τ ∧ At s x τ a) := by
  induction π generalizing a with
  | nil =>
    obtain ⟨b, hb, rfl⟩ := h
    rw [A.env] at hb
    have h : At s y [] ⟨b, []⟩ := ⟨b, hb, rfl⟩
    by_cases hc : (⟨b, []⟩ : Addr) = c
    · subst hc
      exact .inr ⟨[], [], rfl, h, ⟨T, rfl⟩, .inl ⟨.nil, A.newC⟩⟩
    · refine .inl ⟨h, fun ρ hρ => hc ?_, fun ρ hρ h' => ?_⟩
      · cases ρ with
        | nil => exact hρ
        | cons σ ρ => simp [Addr.sub] at hρ
      · obtain rfl := List.suffix_nil.1 hρ
        exact hc (h.det h')
  | cons σ π ih =>
    obtain ⟨b, hb, hs⟩ := At.cons.1 h
    rcases ih (hr.prefix (μ := [σ])) hb with ⟨h₀, hc, hn⟩ | ⟨κ, ρ, rfl, hc, ⟨t, ht⟩, hq⟩
    · have h₁ : At s y (σ :: π) a := At.cons.2 ⟨b, h₀, A.stepOld hs hc (h₀.typed A.inv.typed).1⟩
      have hr' : Rel P n y (σ :: π) := hr.back A.H A.hi succ (A.notDef hn)
      by_cases hc' : ∃ ρ, a = c.sub ρ
      · obtain ⟨ρ, rfl⟩ := hc'
        obtain ⟨_, π₀, hπ, h₂⟩ := A.partC hr' h₁
        cases ρ with
        | nil => exact .inr ⟨[], σ :: π, rfl, h₁, ⟨T, rfl⟩, .inl ⟨.nil, A.newC⟩⟩
        | cons σ' ρ =>
          simp only [List.cons_append, List.cons.injEq] at hπ
          exact absurd h₂ (hn π₀ ⟨ρ, hπ.2.symm⟩)
      · refine .inl ⟨h₁, fun ρ hρ => hc' ⟨ρ, hρ⟩, fun ρ hρ h₂ => ?_⟩
        rcases List.suffix_cons_iff.1 hρ with rfl | hρ
        · exact hc' ⟨[], h₁.det h₂⟩
        · exact hn ρ hρ h₂
    · have pass : ∃ t, T.at (σ :: κ) = some t := by
        obtain ⟨_, t', ht', _⟩ := h.typed A.typed'
        obtain ⟨_, u, hu, _⟩ := hc.typed A.inv.typed
        rw [← List.cons_append, Ty.at_append _ hu] at ht'
        have ⟨t, ht, _, _⟩ := Ty.erase_at_some (A.shapeC hc hu).symm ht'
        exact ⟨t, ht⟩
      refine .inr ⟨σ :: κ, ρ, rfl, hc, pass, ?_⟩
      rcases hq with ⟨hq, _⟩ | ⟨x, τ, hx, hq⟩
      · cases hs with
        | part hs => exact .inl ⟨hq.part (State.no_deref hs), hs⟩
        | ptr h₁ h₂ => exact A.next hq h₁ h₂
      · exact .inr ⟨x, σ :: τ, hx.step σ, At.cons.2 ⟨b, hq, A.stepOld hs (A.apart hx ht hq) (hq.typed A.inv.typed).1⟩⟩

theorem pathOld {y : Var} {π : List Proj} {a : Addr} (hr : Rel P n' y π) (h : At s' y π a)
    (hn : ∀ ρ, ρ <:+ π → ρ ≠ π → ¬ At s y ρ c) : At s y π a := by
  rcases A.path hr h with h | ⟨κ, ρ, rfl, hc, _, hq⟩
  · exact h.1
  · cases κ with
    | nil =>
      rcases hq with ⟨⟨_, rfl⟩ | ⟨_, _, _, _, h, _⟩, _⟩ | ⟨_, _, h, _⟩
      · exact hc
      · simp at h
      · exact absurd h.deref (by simp)
    | cons σ κ =>
      refine absurd hc (hn ρ (List.suffix_append ..) fun h => ?_)
      have := congrArg List.length h
      simp only [List.length_append, List.length_cons] at this; omega

theorem pathNew {y x : Var} {κ ρ τ : List Proj} {a : Addr} (hr : Rel P n' y (κ ++ ρ)) (h : At s' y (κ ++ ρ) a)
    (hc : At s y ρ c) (hs : e.Src κ x τ) : At s x τ a := by
  rcases A.path hr h with h | ⟨κ', ρ', hκ, hc', _, hq⟩
  · exact absurd hc (h.2.2 ρ (List.suffix_append ..))
  · cases A.onceC hc hc' (List.suffix_append ..) (by rw [hκ]; exact List.suffix_append ..)
    cases List.append_cancel_right hκ
    rcases hq with ⟨hq, _⟩ | ⟨x', τ', hq, h⟩
    · exact (hq.no_src hs).elim
    · obtain ⟨rfl, rfl⟩ := hs.unique hq; exact h

/-! ### A value that is taken from behind a reference -/

section take
variable {p : Place} (tk : e.Takes P p)
include tk

theorem apartP {π : List Proj} (hπ : π <:+ p.path ∨ p.path <:+ π) : ¬ At s p.var π c := fun h =>
  take_apart A.H A.inv A.hi tk A.ty A.tyD A.mutD (A.taken tk).1 hπ (List.suffix_refl _) (.inr rfl) h A.atC

/-- The way to `p` is as before, but there is no value any more. -/
theorem left : ∃ b, At s p.var p.path b ∧ At s' p.var p.path b ∧ s'.val b = some .uninit ∧ ∀ ρ, b ≠ c.sub ρ := by
  have rel : ∀ {π}, π <:+ p.path → Rel P n p.var π := fun h =>
    rel_used A.H A.hi (List.mem_append_left _ tk.places) (.inr h)
  have apart : ∀ {π a}, π <:+ p.path → At s p.var π a → ∀ ρ, a ≠ c.sub ρ := by
    rintro π _ hπ ha ρ rfl
    obtain ⟨_, π₁, rfl, h₁⟩ := A.partC (rel hπ) ha
    exact A.apartP tk (.inl ((List.suffix_append ..).trans hπ)) h₁
  obtain ⟨b, hb, he⟩ := A.emptied tk.moves
  have hc := apart (List.suffix_refl _) hb
  have he := he.resolve_right fun ⟨ρ, h⟩ => hc ρ h
  -- what else was moved away is a part of `p`
  have old : ∀ {π a}, π <:+ p.path → At s p.var π a → Alike (s'.val a) (s.val a) ∨ ∃ ρ, a = b.sub ρ := fun hπ ha => by
    refine (A.old (apart hπ ha) (ha.typed A.inv.typed).1).imp_right ?_
    rintro ⟨q, ρ, b', hq, hb', rfl, _⟩
    cases tk.unique hq
    exact ⟨ρ, by rw [hb.det hb']⟩
  have way : ∀ {π a}, π <:+ p.path → At s p.var π a → At s' p.var π a := by
    intro π
    induction π with
    | nil => rintro a _ ⟨b', hb', h⟩; exact ⟨b', by rwa [A.env], h⟩
    | cons σ π ih =>
      intro a hπ ha
      obtain ⟨a₀, ha₀, hs⟩ := At.cons.1 ha
      have hπ' := (List.suffix_cons σ π).trans hπ
      refine At.cons.2 ⟨a₀, ih hπ' ha₀, ?_⟩
      refine (old hπ' ha₀).elim (fun h => hs.alike h) ?_
      rintro ⟨ρ, rfl⟩
      -- the way to `p` would go through `p`
      exfalso
      have hv := A.inv.there (rel hπ') ha₀
      rcases through A.H A.hi A.inv (List.mem_append_left _ (tk.moves.spec A.ty).1) (tk.type A.ty).1 (tk.type A.ty).2 hb
        (Walk.sub hv) (by
          have ⟨u, hu⟩ := hb.walk_typed A.inv.typed (tk.type A.ty).1 (Walk.sub hv)
          exact Ty.fields_owned hu (State.val_prefix hv).2) (fun _ _ => rfl) (rel hπ') ha₀ with ⟨_, h⟩ | ⟨_, π₀, h, h₀⟩
      · have := hπ.length_le
        rw [h] at this; simp only [List.length_cons, List.length_append] at this; omega
      · have hπ₀ : π₀ <:+ p.path := (h ▸ List.suffix_append ρ π₀).trans hπ'
        have := h₀.once_on A.inv.acyclic hb hπ₀ (List.suffix_refl _)
        have h' := hπ.length_le
        rw [h, this] at h'; simp only [List.length_cons, List.length_append] at h'; omega
  refine ⟨b, hb, way (List.suffix_refl _) hb, ?_, hc⟩
  rcases he with he | he
  · rcases A.old hc (hb.typed A.inv.typed).1 with h | ⟨q, ρ, b', hq, hb', h, hu⟩
    · exact absurd (h.none_iff.1 he) (A.inv.there (rel (List.suffix_refl _)) hb)
    · cases tk.unique hq
      rw [hb.det hb']; exact hu
  · exact he

/-- Whoever was at `p` finds nothing behind it any more. -/
theorem gone {y : Var} {κ π : List Proj} {a b : Addr} (hr : Rel P n' y (κ ++ π)) (ha : At s' y (κ ++ π) a)
    (hn : ∀ ρ, ρ <:+ κ ++ π → ¬ At s y ρ c) (h₀ : At s y π b) (hb : At s p.var p.path b) : κ = [] := by
  obtain ⟨b', hb', w⟩ := At.append.1 ha
  cases (A.pathOld hr.prefix hb' fun ρ h _ => hn ρ (h.trans (List.suffix_append ..))).det h₀
  obtain ⟨b₁, h₁, _, hu, _⟩ := A.left tk
  cases hb.det h₁
  exact (w.stop (.inr hu)).1

end take

/-- A part of the type of a place at the written address agrees with this part of the type of `d`, if its lifetimes are
live. -/
theorem target {y : Var} {κ ρ : List Proj} {t u : Ty} (hl : Known P (start n') y (κ ++ ρ)) (hy : At s y ρ c)
    (ht : (P.ty y).at (κ ++ ρ) = some t) (hu : Td.at κ = some u) : TyLe (Le P (mid n)) true u t ∧
      ((P.ty y).mutable ρ = true → TyLe (Le P (mid n)) ((P.ty y).viaMut (κ ++ ρ)) t u) := by
  have hu' : (P.ty d.var).at (κ ++ d.path) = some u := by rw [Ty.at_append _ A.tyD, hu]
  have same : y = d.var ∧ ρ = d.path → TyLe (Le P (mid n)) true u t ∧
      ((P.ty y).mutable ρ = true → TyLe (Le P (mid n)) ((P.ty y).viaMut (κ ++ ρ)) t u) := by
    rintro ⟨rfl, rfl⟩
    cases ht.symm.trans hu'
    exact ⟨.refl .refl _, fun _ => .refl .refl _⟩
  by_cases h₀ : d.path = []
  · exact same (A.only (A.relC hl.rel.prefix hy) hy (by simp [h₀, Ty.owned]))
  · have ld := (known_used (p := d) A.H A.hi (by simp [Instr.places, h₀])).append κ
    have ly := hl.mid A.H A.hi succ fun h => h₀ (defs.1 h).1
    have sd := ld.start A.H A.hi
    have sy := ly.start A.H A.hi
    cases hv : (P.ty d.var).viaMut d.path with
    | false => exact same (A.only sy.rel.prefix hy (Ty.owned_of_not_viaMut A.mutD hv))
    | true =>
      have hv' : (P.ty d.var).viaMut (κ ++ d.path) = true := by rw [Ty.viaMut_append _ A.tyD, hv, Bool.true_or]
      have := A.inv.types κ sy sd hy A.atC A.mutD ht hu'
      rw [hv'] at this
      exact ⟨tyLe_mid A.H A.hi this (fun _ => hv') ld ly hu' ht,
        fun hm => tyLe_mid A.H A.hi (A.inv.types κ sd sy A.atC hy hm hu' ht) id ly ld ht hu'⟩

/-- A loan of a place that does not go through `c` is not killed. -/
theorem notKilled {y : Var} {π : List Proj} {r : Region} {l : Node} {L : Loan}
    (hn : ∀ ρ, ρ <:+ π → At s y ρ c → ρ <:+ L.place.path → L.place.path <:+ ρ)
    (mem : In P (start n) r l) (hr : Lv P r (start n)) (loan : P.loan l = some L) (var : L.place.var = y)
    (hp : L.place.path <:+ π) : (Instr.assign d e n').kills.any (·.overlaps L.place) = false := by
  simp only [Instr.kills, Option.any_some, Place.overlaps, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    Bool.or_eq_false_iff]
  by_cases hv : d.var = L.place.var
  · have h₂ : ¬ L.place.path <:+ d.path := fun h => A.noWrite mem hr loan hv.symm h
    refine .inr ⟨Bool.eq_false_iff.2 fun h => ?_, Bool.eq_false_iff.2 fun h => h₂ (List.isSuffixOf_iff_suffix.1 h)⟩
    have h := List.isSuffixOf_iff_suffix.1 h
    exact h₂ (hn d.path (h.trans hp) (var ▸ hv ▸ A.atC) h)
  · exact .inl hv

/-- What was borrowed with a `&mut` that can still be used stays free: the assignment does not find out anything about it. -/
theorem stillFree {x : Var} {π π' : List Proj} {r : Region} {l : Node} {L : Loan}
    (h : L.kind = .mut ∧ ¬ (P.sure (start n)).fixed x π) (mem : In P (start n) r l) (hr : Lv P r (start n))
    (loan : P.loan l = some L) (var : L.place.var = x) (path : L.place.path <:+ π) (hπ : π <:+ π') :
    L.kind = .mut ∧ ¬ (P.sure (start n')).fixed x π' :=
  ⟨h.1, fun h' => not_fixed A.H A.hi A.leads mem hr loan h.1 var path h.2 (h'.prefix hπ)⟩

/-- Neither place goes through `c`. -/
theorem derOld {x₁ x₂ : Var} {π₁ π₂ : List Proj} {a : Addr} (h₁ : Rel P n' x₁ π₁) (h₂ : Rel P n' x₂ π₂)
    (a₁ : At s' x₁ π₁ a) (a₂ : At s' x₂ π₂ a) (n₁ : ∀ ρ, ρ <:+ π₁ → ¬ At s x₁ ρ c)
    (n₂ : ∀ ρ, ρ <:+ π₂ → ¬ At s x₂ ρ c) (h : Der P (start n) s x₁ π₁ x₂ π₂) :
    Der P (start n') s' x₁ π₁ x₂ π₂ := by
  obtain ⟨ρ, σ, μ, b, r, w, t, l, L, rfl, rfl, at₁, at₂, type, mutable, mem, loan, var, path, kind⟩ := h
  have ⟨b₁, hb₁⟩ := a₁.prefix
  have ⟨b₂, hb₂⟩ := a₂.prefix
  cases (A.pathOld h₁.prefix hb₁ fun ρ h _ => n₁ ρ (h.trans (List.suffix_append ..))).det at₁
  cases (A.pathOld h₂.prefix hb₂ fun ρ h _ => n₂ ρ (h.trans (List.suffix_append ..))).det at₂
  exact ⟨ρ, σ, μ, _, r, w, t, l, L, rfl, rfl, hb₁, hb₂, type, mutable,
    In.step A.H A.hi succ mem (h₁.lv_mid A.H A.hi succ (A.notDef n₁) type) (.refl _) (h₁.lv A.H type) loan
      (A.notKilled (fun ρ h h' => absurd h' (n₂ ρ (h.trans (List.suffix_append ..)))) mem
        ((A.relO h₁ n₁).lv A.H type) loan var path),
    loan, var, path, fun hm => A.stillFree (kind hm) mem ((A.relO h₁ n₁).lv A.H type) loan var
      (path.trans (List.suffix_append ..)) (List.suffix_refl _)⟩

/-- The first place goes through `c`, and its source was derived from the second one. -/
theorem derSource {x₁ x₂ x : Var} {κ ρ₁ π₂ τ : List Proj} {a : Addr} {t : Ty} (h₁ : Rel P n' x₁ (κ ++ ρ₁))
    (h₂ : Rel P n' x₂ π₂) (a₁ : At s' x₁ (κ ++ ρ₁) a) (a₂ : At s' x₂ π₂ a) (c₁ : At s x₁ ρ₁ c)
    (n₂ : ∀ ρ, ρ <:+ π₂ → ¬ At s x₂ ρ c) (hs : e.Src κ x τ) (ht : T.at κ = some t)
    (h : Der P (start n) s x τ x₂ π₂) : Der P (start n') s' x₁ (κ ++ ρ₁) x₂ π₂ := by
  obtain ⟨ρ, σ, μ, b, r, w, u, l, L, left, rfl, at₁, at₂, type, mutable, mem, loan, var, path, kind⟩ := h
  have hmS := hs.mutS A.ty ht
  have relS := A.relS hs
  have lx := hs.known A.H A.hi
  rw [left] at relS lx
  have lr := (lx.before type).lv A.H type (.head _)
  rcases hs.index A.ty ht A.H A.hi left type mutable with
    ⟨κ₁, κ₂, ν, r₁, w₁, u₁, rfl, rfl, hs', hT, hle, hu⟩ | ⟨p, ν, tk, rfl, rfl, hp⟩
  case inr =>
    -- the second place goes through the one that the value was taken from
    exfalso
    obtain ⟨b', hb', _⟩ := A.left tk
    have h₀ := at₁.shift at₂ (ρ := ν) (by rw [← hp]; exact hb')
    rw [List.append_assoc] at h₂ a₂ n₂
    have := hs.deref
    rw [A.gone tk h₂ a₂ n₂ h₀ hb'] at this; cases this
  obtain ⟨_, t₁, ht₁, _⟩ := c₁.typed A.inv.typed
  have shape := A.shapeC c₁ ht₁
  obtain ⟨v, hv, he, _⟩ := Ty.erase_at_some shape hT
  obtain ⟨r₂, u₂, rfl, hu₂⟩ := Ty.erase_ref he
  have type' : (P.ty x₁).at (κ₁ ++ ρ₁) = some (.ref r₂ w₁ u₂) := by rw [Ty.at_append _ ht₁, hv]
  have assoc : κ₂ ++ .deref :: κ₁ ++ ρ₁ = κ₂ ++ .deref :: (κ₁ ++ ρ₁) := by simp
  rw [assoc] at h₁ a₁ ⊢
  obtain ⟨w, hw, _⟩ := Ty.erase_at_some A.le.1 hT
  have le₂ := ((A.le.at hT hw).1.le_trans (A.target (h₁.known type') c₁ type' hw).1).2 [] r₁ r₂ rfl rfl
  rw [List.append_assoc] at h₂ a₂ n₂ ⊢
  have ⟨b₁, hb₁⟩ := a₁.prefix
  have ⟨b₂, hb₂⟩ := a₂.prefix
  have e₁ := A.pathNew (κ := .deref :: κ₁) h₁.prefix hb₁ c₁ hs'
  have e₂ := A.pathOld h₂.prefix hb₂ fun ρ h _ => n₂ ρ (h.trans (List.suffix_append ..))
  cases e₂.det (at₁.shift at₂ e₁)
  refine ⟨κ₁ ++ ρ₁, ν ++ σ, κ₂, _, r₂, w₁, u₂, l, L, rfl, rfl, hb₁, hb₂, type', ?_, ?_, loan, var,
    path.trans (List.suffix_append ..), fun hm => ?_⟩
  · rwa [← Ty.erase_mutable (.of_eq hu₂)]
  · exact In.step A.H A.hi succ mem lr (hle.trans (le₂.1 (.inl rfl))) (h₁.lv A.H type') loan
      (A.notKilled (fun ρ h h' => absurd h' (n₂ ρ ((h.trans (List.suffix_append ..)).trans (List.suffix_append ..))))
        mem (relS.lv A.H type) loan var path)
  · rw [← List.append_assoc]
    refine A.stillFree (kind (hmS ?_)) mem (relS.lv A.H type) loan var (path.trans (List.suffix_append ..))
      (List.suffix_refl _)
    rw [← assoc, Ty.mutable_append _ ht₁, Bool.and_eq_true] at hm
    rw [Ty.erase_mutable shape]; exact hm.2

/-- If the source itself can still be used, then `e` was a borrow of it. -/
theorem borrowed {x : Var} {κ τ : List Proj} {a : Addr} {t : Ty} (hr : Rel P n' x τ) (ha : At s' x τ a)
    (hn : ∀ ρ, ρ <:+ τ → ¬ At s x ρ c) (hs : e.Src κ x τ) (ht : T.at κ = some t)
    (hm : T.mutable κ = true ∨ (P.ty x).mutable τ = true) :
    ∃ r w p κ' u, e = .ref r w p ∧ κ = κ' ++ [.deref] ∧ x = p.var ∧ τ = κ' ++ p.path ∧ (P.ty p.var).at p.path = some u ∧
      T = .ref r w u ∧ P.loan n = some ⟨r, w, p⟩ ∧ (T.mutable κ = true → w = .mut) := by
  cases hs with
  | @op _ π o p κ ho hp hd =>
    exfalso
    obtain ⟨rfl, _⟩ := Rvalue.Src.moved A.ty ho hp hd ht hm
    have hmv : e.Moves p := by
      cases e with
      | make | box => exact ⟨π, ho⟩
      | ref | compute | tag | input => cases ho
    obtain ⟨b, hb, w⟩ := At.append.1 ha
    have hn' := fun ρ (h : ρ <:+ p.path) => hn ρ (h.trans (List.suffix_append ..))
    rcases A.path hr.prefix hb with ⟨h₀, hc, _⟩ | ⟨κ', ρ, h₀, hc, _⟩
    · obtain ⟨b', hb', h⟩ := A.emptied hmv
      cases h₀.det hb'
      rcases h with h | ⟨ρ, h⟩
      · rw [(w.stop h).1] at hd; cases hd
      · exact hc ρ h
    · exact hn' ρ (h₀ ▸ List.suffix_append ..) hc
  | @ref r m p κ =>
    obtain ⟨u, hu, rfl, hmut⟩ := Rvalue.ref_type A.ty
    have key : (Ty.ref r m u).mutable (κ ++ [.deref]) = true → m = .mut := fun h => by
      rw [Ty.mutable_append (t := .ref r m u) (π := [.deref]) (u := u) κ rfl, Bool.and_eq_true] at h
      cases m <;> simp_all [Ty.mutable, Ty.at]
    refine ⟨r, m, p, κ, u, rfl, rfl, rfl, rfl, hu, rfl, ?_, key⟩
    have : p.mutable P = true := hm.elim (fun h => hmut (key h)) Ty.mutable_prefix
    simp [Program.loan, A.hi, this]

/-- The first place goes through `c`, and the second one is its source: this is a new borrow. -/
theorem derNew {x₁ x : Var} {κ ρ₁ τ : List Proj} {a : Addr} {t : Ty} (h₁ : Rel P n' x₁ (κ ++ ρ₁))
    (h₂ : Rel P n' x τ) (a₁ : At s' x₁ (κ ++ ρ₁) a) (a₂ : At s' x τ a) (c₁ : At s x₁ ρ₁ c)
    (n₂ : ∀ ρ, ρ <:+ τ → ¬ At s x ρ c) (hs : e.Src κ x τ) (ht : T.at κ = some t)
    (hm : T.mutable κ = true ∨ (P.ty x).mutable τ = true) : Der P (start n') s' x₁ (κ ++ ρ₁) x τ := by
  obtain ⟨r, w, p, κ, u, rfl, rfl, rfl, rfl, hu, rfl, loan, kind⟩ := A.borrowed h₂ a₂ n₂ hs ht hm
  have hum : u.mutable κ = true := by
    rcases hm with hm | hm
    · rw [Ty.mutable_append (t := .ref r w u) (π := [.deref]) (u := u) _ rfl, Bool.and_eq_true] at hm; exact hm.2
    · rw [Ty.mutable_append _ hu, Bool.and_eq_true] at hm; exact hm.2
  obtain ⟨_, t₁, ht₁, _⟩ := c₁.typed A.inv.typed
  have shape := A.shapeC c₁ ht₁
  obtain ⟨r₂, u₂, rfl, hu₂⟩ := Ty.erase_ref shape
  have assoc : κ ++ [.deref] ++ ρ₁ = κ ++ .deref :: ρ₁ := by simp
  rw [assoc] at h₁ a₁ ⊢
  have le₂ := (A.le.le_trans (A.target (κ := []) (h₁.known ht₁) c₁ ht₁ rfl).1).2 [] r r₂ rfl rfl
  have ⟨b₁, hb₁⟩ := a₁.prefix
  have ⟨b₂, hb₂⟩ := a₂.prefix
  have e₁ := A.pathNew (κ := [.deref]) h₁.prefix hb₁ c₁ (.ref (κ := []))
  have e₂ := A.pathOld h₂.prefix hb₂ fun ρ h _ => n₂ ρ (h.trans (List.suffix_append ..))
  cases e₁.det e₂
  refine ⟨ρ₁, p.path, κ, _, r₂, w, u₂, n, _, rfl, rfl, hb₁, hb₂, ht₁, ?_, ?_, loan, rfl, List.suffix_refl _,
    fun hm => ?_⟩
  · rwa [← Ty.erase_mutable (.of_eq hu₂)]
  · refine in_succ A.H A.hi succ ((in_issued A.H loan).le (le₂.1 (.inl rfl))) (h₁.lv A.H ht₁) loan ?_
    simp only [Instr.kills, Option.any_some, Place.overlaps, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      Bool.or_eq_false_iff]
    by_cases hv : d.var = p.var
    · refine .inr ⟨?_, ?_⟩
      · refine Bool.eq_false_iff.2 fun h => ?_
        exact n₂ d.path ((List.isSuffixOf_iff_suffix.1 h).trans (List.suffix_append ..)) (hv ▸ A.atC)
      · refine Bool.eq_false_iff.2 fun h => ?_
        have := A.around
        simp [Rvalue.around, hv, h] at this
    · exact .inl hv
  · have : w = .mut := by
      refine kind ?_
      rw [← assoc, Ty.mutable_append _ ht₁, Bool.and_eq_true] at hm
      rw [Ty.erase_mutable shape]; exact hm.2
    subst this
    exact ⟨rfl, fun h => A.leads.borrowed rfl h (List.suffix_append ..)⟩

/-- Both places go through `c`. -/
theorem derBoth {x₁ x₂ : Var} {κ ρ₁ ρ₂ : List Proj} {a : Addr} (h₁ : Rel P n' x₁ (κ ++ ρ₁))
    (h₂ : Rel P n' x₂ (κ ++ ρ₂)) (a₁ : At s' x₁ (κ ++ ρ₁) a) (a₂ : At s' x₂ (κ ++ ρ₂) a) (c₁ : At s x₁ ρ₁ c)
    (c₂ : At s x₂ ρ₂ c) (hT : T.mutable κ = true) (h : Der P (start n) s x₁ ρ₁ x₂ ρ₂) :
    Der P (start n') s' x₁ (κ ++ ρ₁) x₂ (κ ++ ρ₂) := by
  obtain ⟨ρ, σ, μ, b, r, w, t, l, L, rfl, rfl, at₁, at₂, type, mutable, mem, loan, var, path, kind⟩ := h
  rw [← List.append_assoc] at h₁ h₂ a₁ a₂ ⊢
  rw [← List.append_assoc]
  have hd : x₁ ∉ (Instr.assign d e n').defs := fun hd => by
    obtain ⟨h₀, rfl⟩ := defs.1 hd
    have := A.onceC c₁ (h₀ ▸ A.atC) (List.suffix_refl _) List.nil_suffix
    simp at this
  have ⟨b₁, hb₁⟩ := a₁.prefix
  have ⟨b₂, hb₂⟩ := a₂.prefix
  -- the way to `c` does not go through `c`
  have way : ∀ {y : Var} {π : List Proj}, At s y (μ ++ π) c → ∀ ρ, ρ <:+ π → ρ ≠ π → ¬ At s y ρ c := by
    intro y π hc ρ h hne hc'
    obtain rfl := A.onceC hc hc' (List.suffix_refl _) (h.trans (List.suffix_append ..))
    have := h.length_le
    simp only [List.length_append] at this
    obtain rfl : μ = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hne rfl
  cases (A.pathOld h₁.prefix hb₁ (way c₁)).det at₁
  cases (A.pathOld h₂.prefix hb₂ (way c₂)).det at₂
  refine ⟨ρ, σ, κ ++ μ, _, r, w, t, l, L, rfl, rfl, hb₁, hb₂, type, ?_,
    In.step A.H A.hi succ mem (h₁.lv_mid A.H A.hi succ hd type) (.refl _) (h₁.lv A.H type) loan ?_,
    loan, var, path, fun hm => A.stillFree (kind (Ty.mutable_prefix (ρ := κ) (by rwa [← List.append_assoc]))) mem
      ((h₁.back A.H A.hi succ hd).lv A.H type) loan var (path.trans (List.suffix_append ..))
      (by rw [List.append_assoc]; exact List.suffix_append ..)⟩
  · obtain ⟨_, t₁, ht₁, _⟩ := c₁.typed A.inv.typed
    have shape := A.shapeC c₁ ht₁
    have htm : t.at μ = some t₁ := by
      rw [show μ ++ .deref :: ρ = μ ++ [.deref] ++ ρ by simp, Ty.at_append _ type,
        Ty.at_append (t := .ref r w t) (u := t) μ rfl] at ht₁
      exact ht₁
    rw [Ty.mutable_append _ htm, mutable, Bool.true_and, ← Ty.erase_mutable shape]
    exact hT
  · refine A.notKilled (π := μ ++ σ) (fun ρ h hc _ => ?_) mem ((h₁.back A.H A.hi succ hd).lv A.H type) loan var
      (path.trans (List.suffix_append ..))
    cases A.onceC c₂ hc (List.suffix_refl _) h
    exact path.trans (List.suffix_append ..)

/-- `T` may be changed where the place that goes through `c` may be. -/
theorem mutT {y : Var} {κ ρ : List Proj} (hc : At s y ρ c) (hm : (P.ty y).mutable (κ ++ ρ) = true) :
    T.mutable κ = true := by
  obtain ⟨_, t, ht, _⟩ := hc.typed A.inv.typed
  rw [Ty.mutable_append _ ht, Bool.and_eq_true] at hm
  rw [Ty.erase_mutable (A.shapeC hc ht)]; exact hm.2

omit A in
/-- New addresses are not where a place was before, except for parts of `c`. -/
theorem newOld {κ : List Proj} {a : Addr} (h : New e c s.next κ a) (hc : ∀ ρ, a ≠ c.sub ρ) (ha : a.block < s.next) :
    False := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact hc κ rfl
  · exact Nat.lt_irrefl _ ha

/-- If two paths of the new value lead to the same address, and what is there may be changed through one of them, then
they are the same. -/
theorem same_path {κ₁ κ₂ : List Proj} {a : Addr} {t₁ t₂ : Ty} (h₁ : T.at κ₁ = some t₁) (h₂ : T.at κ₂ = some t₂)
    (hm : T.mutable κ₂ = true)
    (p₁ : (New e c s.next κ₁ a ∧ s'.val a ≠ none) ∨ ∃ x τ, e.Src κ₁ x τ ∧ At s x τ a)
    (p₂ : (New e c s.next κ₂ a ∧ s'.val a ≠ none) ∨ ∃ x τ, e.Src κ₂ x τ ∧ At s x τ a) : κ₁ = κ₂ := by
  rcases p₁ with ⟨p₁, _⟩ | ⟨x₁, τ₁, p₁, q₁⟩ <;> rcases p₂ with ⟨p₂, _⟩ | ⟨x₂, τ₂, p₂, q₂⟩
  · exact p₁.inj (Nat.ne_of_lt (A.atC.typed A.inv.typed).1) p₂
  · exact (newOld p₁ (A.apart p₂ h₂ q₂) (q₂.typed A.inv.typed).1).elim
  · exact (newOld p₂ (A.apart p₁ h₁ q₁) (q₁.typed A.inv.typed).1).elim
  · have hm₂ := p₂.mutS A.ty h₂ hm
    rcases A.inv.order (A.relS p₁) (A.relS p₂) q₁ q₂ hm₂ with ⟨rfl, rfl⟩ | h | ⟨_, h⟩
    · exact p₁.same_path A.ty A.alone p₂ h₁ h₂ hm
    · exact (A.noSource p₂ h₂ (A.relS p₁) h (.inl hm)).elim
    · exact (A.noSource p₁ h₁ (A.relS p₂) h (.inr hm₂)).elim

theorem order {x₁ x₂ : Var} {π₁ π₂ : List Proj} {a : Addr} (h₁ : Rel P n' x₁ π₁) (h₂ : Rel P n' x₂ π₂)
    (a₁ : At s' x₁ π₁ a) (a₂ : At s' x₂ π₂ a) (hm : (P.ty x₂).mutable π₂ = true) :
    (x₁ = x₂ ∧ π₁ = π₂) ∨ Der P (start n') s' x₁ π₁ x₂ π₂ ∨
      ((P.ty x₁).mutable π₁ = true ∧ Der P (start n') s' x₂ π₂ x₁ π₁) := by
  rcases A.path h₁ a₁ with ⟨b₁, m₁, n₁⟩ | ⟨κ₁, ρ₁, rfl, c₁, ⟨t₁, ht₁⟩, p₁⟩ <;>
    rcases A.path h₂ a₂ with ⟨b₂, m₂, n₂⟩ | ⟨κ₂, ρ₂, rfl, c₂, ⟨t₂, ht₂⟩, p₂⟩
  · rcases A.inv.order (A.relO h₁ n₁) (A.relO h₂ n₂) b₁ b₂ hm with h | h | ⟨h', h⟩
    · exact .inl h
    · exact .inr (.inl (A.derOld h₁ h₂ a₁ a₂ n₁ n₂ h))
    · exact .inr (.inr ⟨h', A.derOld h₂ h₁ a₂ a₁ n₂ n₁ h⟩)
  · obtain ⟨x, τ, hs, b₂⟩ := p₂.resolve_left fun h => newOld h.1 m₁ (b₁.typed A.inv.typed).1
    have hT := A.mutT c₂ hm
    have hx := hs.mutS A.ty ht₂ hT
    rcases A.inv.order (A.relO h₁ n₁) (A.relS hs) b₁ b₂ hx with ⟨rfl, rfl⟩ | h | ⟨h', h⟩
    · exact .inr (.inr ⟨hx, A.derNew h₂ h₁ a₂ a₁ c₂ n₁ hs ht₂ (.inl hT)⟩)
    · exact (A.noSource hs ht₂ (A.relO h₁ n₁) h (.inl hT)).elim
    · exact .inr (.inr ⟨h', A.derSource h₂ h₁ a₂ a₁ c₂ n₁ hs ht₂ h⟩)
  · obtain ⟨x, τ, hs, b₁⟩ := p₁.resolve_left fun h => newOld h.1 m₂ (b₂.typed A.inv.typed).1
    rcases A.inv.order (A.relS hs) (A.relO h₂ n₂) b₁ b₂ hm with ⟨rfl, rfl⟩ | h | ⟨h', h⟩
    · exact .inr (.inl (A.derNew h₁ h₂ a₁ a₂ c₁ n₂ hs ht₁ (.inr hm)))
    · exact .inr (.inl (A.derSource h₁ h₂ a₁ a₂ c₁ n₂ hs ht₁ h))
    · exact (A.noSource hs ht₁ (A.relO h₂ n₂) h (.inr hm)).elim
  · have hT := A.mutT c₂ hm
    obtain rfl := A.same_path ht₁ ht₂ hT p₁ p₂
    rcases A.inv.order (A.relC h₁.prefix c₁) (A.relC h₂.prefix c₂) c₁ c₂ (Ty.mutable_prefix hm) with
      ⟨rfl, rfl⟩ | h | ⟨h', h⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl (A.derBoth h₁ h₂ a₁ a₂ c₁ c₂ hT h))
    · refine .inr (.inr ⟨?_, A.derBoth h₂ h₁ a₂ a₁ c₂ c₁ hT h⟩)
      obtain ⟨_, t, ht, _⟩ := c₁.typed A.inv.typed
      rw [Ty.mutable_append _ ht, h', Bool.true_and, ← Ty.erase_mutable (A.shapeC c₁ ht)]
      exact hT

theorem types {x₁ x₂ : Var} {π₁ π₂ : List Proj} {a : Addr} {t₁ t₂ : Ty} (κ : List Proj)
    (l₁ : Known P (start n') x₁ (κ ++ π₁)) (l₂ : Known P (start n') x₂ (κ ++ π₂)) (a₁ : At s' x₁ π₁ a)
    (a₂ : At s' x₂ π₂ a) (hm : (P.ty x₂).mutable π₂ = true) (h₁ : (P.ty x₁).at (κ ++ π₁) = some t₁)
    (h₂ : (P.ty x₂).at (κ ++ π₂) = some t₂) : TyLe (Le P (start n')) ((P.ty x₂).viaMut (κ ++ π₂)) t₂ t₁ := by
  refine tyLe_succ A.H A.hi succ ?_ id l₂ l₁ h₂ h₁
  -- the same part of the new value, and of the type of `d`
  have part : ∀ {y : Var} {κ' ρ : List Proj} {t : Ty}, At s y ρ c → (P.ty y).at (κ ++ (κ' ++ ρ)) = some t →
      ∃ v w, T.at (κ ++ κ') = some v ∧ Td.at (κ ++ κ') = some w := fun hc h => by
    obtain ⟨_, u, hu, _⟩ := hc.typed A.inv.typed
    rw [← List.append_assoc, Ty.at_append _ hu] at h
    obtain ⟨v, hv, _⟩ := Ty.erase_at_some (A.shapeC hc hu).symm h
    obtain ⟨w, hw, _⟩ := Ty.erase_at_some A.le.1 hv
    exact ⟨v, w, hv, hw⟩
  rcases A.path l₁.rel.prefix a₁ with ⟨b₁, o₁, n₁⟩ | ⟨κ₁, ρ₁, rfl, c₁, ⟨v₁, hv₁⟩, p₁⟩ <;>
    rcases A.path l₂.rel.prefix a₂ with ⟨b₂, o₂, n₂⟩ | ⟨κ₂, ρ₂, rfl, c₂, ⟨v₂, hv₂⟩, p₂⟩
  · have m₁ := l₁.mid A.H A.hi succ (A.notDef n₁)
    have m₂ := l₂.mid A.H A.hi succ (A.notDef n₂)
    exact tyLe_mid A.H A.hi (A.inv.types κ (m₁.start A.H A.hi) (m₂.start A.H A.hi) b₁ b₂ hm h₁ h₂) id m₂ m₁ h₂ h₁
  · obtain ⟨x, τ, hs, b₂⟩ := p₂.resolve_left fun h => newOld h.1 o₁ (b₁.typed A.inv.typed).1
    have hT := A.mutT c₂ hm
    have hx := hs.type A.ty hv₂
    have hxm := hs.mutS A.ty hv₂ hT
    have lx := (hs.known A.H A.hi).append κ
    have sx := lx.start A.H A.hi
    have m₁ := l₁.mid A.H A.hi succ (A.notDef n₁)
    have s₁ := m₁.start A.H A.hi
    obtain ⟨v, w, hv, hw⟩ := part c₂ h₂
    have hvx : (P.ty x).at (κ ++ τ) = some v := by rw [Ty.at_append _ hx, ← hv, Ty.at_append _ hv₂]
    -- if a variable owns the source, then `x₁` is the source itself
    have source : (P.ty x).owned τ = true → x₁ = x ∧ π₁ = τ := fun own => by
      rcases A.inv.order s₁.rel.prefix (.inr own) b₁ b₂ hxm with h | h | ⟨_, h⟩
      · exact h
      · exact (A.noSource hs hv₂ s₁.rel.prefix h (.inl hT)).elim
      · obtain ⟨ρ, _, μ, _, r, w, _, l, L, rfl, _, _, _, type, _⟩ := h
        rw [Ty.not_owned type] at own; cases own
    rw [← List.append_assoc] at h₂ l₂ ⊢
    have t₂v : TyLe (Le P (mid n)) ((P.ty x₂).viaMut (κ ++ κ₂ ++ ρ₂)) t₂ v := by
      refine ((A.target l₂ c₂ h₂ hw).2 (Ty.mutable_prefix hm)).le_trans ((A.le.at hv hw).2 ?_).weaken
      rw [Ty.viaMut_append _ hv₂]
      cases hv' : T.viaMut κ₂ with
      | true => rfl
      | false =>
        have own := (hs.owned A.ty hv₂ hT hv').resolve_right ?_
        case refine_1 =>
          -- `x₁` went through the place that the value was taken from
          rintro ⟨p, tk, rfl, rfl⟩
          obtain ⟨b, hb, w⟩ := At.append.1 b₂
          have := hs.deref
          rcases through A.H A.hi A.inv (List.mem_append_left _ (tk.moves.spec A.ty).1) (tk.type A.ty).1 (tk.type A.ty).2 hb w
            (Ty.owned_of_not_viaMut hT hv') (fun _ _ => rfl) s₁.rel.prefix b₁ with ⟨rfl, rfl⟩ | ⟨_, π₀, rfl, h₀⟩
          · rw [A.gone tk l₁.rel.prefix a₁ n₁ hb hb] at this; cases this
          · rw [A.gone tk l₁.rel.prefix a₁ n₁ h₀ hb] at this; cases this
        obtain ⟨rfl, rfl⟩ := source own
        obtain ⟨r, w, p, κ, u, _, rfl, _, _, _, rfl, _, hw⟩ := A.borrowed l₁.rel.prefix a₁ n₁ hs hv₂ (.inl hT)
        rw [Ty.viaMut_append (t := .ref r w u) (π := [.deref]) (u := u) κ rfl, hw hT] at hv'
        simp [Ty.viaMut, Ty.at] at hv'
    refine t₂v.le_trans ?_
    cases hv' : (P.ty x).viaMut τ with
    | true =>
      have hv' : (P.ty x).viaMut (κ ++ τ) = true := by rw [Ty.viaMut_append _ hx, hv', Bool.true_or]
      have := A.inv.types κ s₁ sx b₁ b₂ hxm h₁ hvx
      rw [hv'] at this
      exact (tyLe_mid A.H A.hi this (fun _ => hv') lx m₁ hvx h₁).weaken
    | false =>
      obtain ⟨rfl, rfl⟩ := source (Ty.owned_of_not_viaMut hxm hv')
      cases h₁.symm.trans hvx
      exact .refl .refl _
  · obtain ⟨x, τ, hs, b₁⟩ := p₁.resolve_left fun h => newOld h.1 o₂ (b₂.typed A.inv.typed).1
    have hx := hs.type A.ty hv₁
    have lx := (hs.known A.H A.hi).append κ
    have sx := lx.start A.H A.hi
    have m₂ := l₂.mid A.H A.hi succ (A.notDef n₂)
    obtain ⟨v, w, hv, hw⟩ := part c₁ h₁
    have hvx : (P.ty x).at (κ ++ τ) = some v := by rw [Ty.at_append _ hx, ← hv, Ty.at_append _ hv₁]
    rw [← List.append_assoc] at h₁ l₁
    refine (tyLe_mid A.H A.hi (A.inv.types κ sx (m₂.start A.H A.hi) b₁ b₂ hm hvx h₂) id m₂ lx h₂ hvx).le_trans ?_
    exact ((A.le.at hv hw).1.le_trans (A.target l₁ c₁ h₁ hw).1).weaken
  · obtain rfl := A.same_path hv₁ hv₂ (A.mutT c₂ hm) p₁ p₂
    obtain ⟨_, w, _, hw⟩ := part c₂ h₂
    rw [← List.append_assoc] at h₁ l₁ h₂ l₂ ⊢
    exact ((A.target l₂ c₂ h₂ hw).2 (Ty.mutable_prefix hm)).le_trans (A.target l₁ c₁ h₁ hw).1.weaken

/-! ### No address leads to itself -/

/-- The type of what is at a new address. -/
theorem typeNew {κ : List Proj} {a : Addr} (h : New e c s.next κ a) (hv : s'.val a ≠ none) :
    ∃ t u, T.at κ = some t ∧ (S' a.block).at a.path = some u ∧ u.Like t := by
  rcases h with ⟨_, rfl⟩ | ⟨o, κ, he, _, rfl, rfl⟩
  · obtain ⟨u, hu, h⟩ := (Walk.sub hv).typed A.typed' A.typeC
    rw [Ty.at_erase, Option.map_eq_some_iff] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨t, ht, hl, _⟩ := Ty.erase_at_some A.le.1.symm hu
    exact ⟨t, _, ht, h, .trans (.of_eq (Ty.erase_erase u)) hl⟩
  · obtain ⟨t, rfl, hS⟩ := A.typeN he
    have e : (⟨s.next, κ⟩ : Addr) = (⟨s.next, []⟩ : Addr).sub κ := by simp [Addr.sub]
    rw [e] at hv
    obtain ⟨u, hu, h⟩ := (Walk.sub hv).typed A.typed' (t := t.erase) (by simp [Ty.at, hS])
    rw [Ty.at_erase, Option.map_eq_some_iff] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    exact ⟨u, _, by rw [Ty.at_append (t := .box t) (π := [.deref]) (u := t) κ rfl, hu], by rwa [← e] at h,
      .of_eq (Ty.erase_erase u)⟩

/-- A path from the new value stays in it, or goes on from a source. -/
theorem walkNew {κ ρ : List Proj} {a b : Addr} (h : New e c s.next κ a) (hv : s'.val a ≠ none) (hw : Walk s' a ρ b) :
    (New e c s.next (ρ ++ κ) b ∧ s'.val b ≠ none) ∨
      ∃ x τ t, e.Src (ρ ++ κ) x τ ∧ At s x τ b ∧ T.at (ρ ++ κ) = some t := by
  induction ρ generalizing b with
  | nil => cases hw; exact .inl ⟨h, hv⟩
  | cons σ ρ ih =>
    obtain ⟨b', hw, hs⟩ := hw
    rcases ih hw with ⟨hn, hv'⟩ | ⟨x, τ, t, hx, hb, ht⟩
    · cases hs with
      | part hs => exact .inl ⟨hn.part (State.no_deref hs), hs⟩
      | ptr h₁ h₂ =>
        refine (A.next hn h₁ h₂).imp id fun ⟨x, τ, hx, hb⟩ => ?_
        obtain ⟨t, u, ht, hS, hl⟩ := A.typeNew hn hv'
        obtain ⟨w, hw, _⟩ := (Step.ptr h₁ h₂).typed A.typed' hS
        obtain ⟨t', ht', _⟩ := hl.proj hw
        exact ⟨x, τ, t', hx, hb, by simp [Ty.at, ht, ht']⟩
    · have hs := A.stepOld hs (A.apart hx ht hb) (hb.typed A.inv.typed).1
      have hb' : At s x (σ :: τ) b := At.cons.2 ⟨_, hb, hs⟩
      obtain ⟨_, t', ht', _⟩ := hb'.typed A.inv.typed
      refine .inr ⟨x, σ :: τ, t', hx.step σ, hb', ?_⟩
      simpa [Ty.at, hx.type A.ty ht, ht] using ht'

/-- An assignment makes no address lead to itself. -/
theorem acyclic : Acyclic s' := by
  intro a ρ hw
  -- a path from a new address leads away from it
  have key : ∀ {κ ρ a}, New e c s.next κ a → s'.val a ≠ none → Walk s' a ρ a → ρ = [] := by
    intro κ ρ a h hv hw
    rcases A.walkNew h hv hw with ⟨h', _⟩ | ⟨x, τ, t, hx, hb, ht⟩
    · simpa using h'.inj (Nat.ne_of_lt (A.atC.typed A.inv.typed).1) h
    · exact (newOld h (A.apart hx ht hb) (hb.typed A.inv.typed).1).elim
  -- a path that goes through no new address was there before
  have split : ∀ {ρ b}, Walk s' a ρ b → (∃ ρ₁ ρ₂ a' κ, ρ = ρ₂ ++ ρ₁ ∧ ρ₂ ≠ [] ∧ New e c s.next κ a' ∧ s'.val a' ≠ none ∧
      Walk s' a ρ₁ a' ∧ Walk s' a' ρ₂ b) ∨ Walk s a ρ b := by
    intro ρ
    induction ρ with
    | nil => intro b h; exact .inr h
    | cons σ ρ ih =>
      rintro b ⟨b', h, hs⟩
      rcases ih h with ⟨ρ₁, ρ₂, a', κ, rfl, _, hn, hv, h₁, h₂⟩ | h₀
      · exact .inl ⟨ρ₁, σ :: ρ₂, a', κ, rfl, by simp, hn, hv, h₁, ⟨b', h₂, hs⟩⟩
      · have hv : s'.val b' ≠ none := fun h => hs.not_empty (.inl h)
        by_cases hn : ∃ κ, New e c s.next κ b'
        · obtain ⟨κ, hn⟩ := hn
          exact .inl ⟨ρ, [σ], b', κ, rfl, by simp, hn, hv, h, ⟨b', rfl, hs⟩⟩
        · exact .inr ⟨b', h₀, A.stepOld hs (fun ρ' e => hn ⟨ρ', .inl ⟨(State.val_prefix (e ▸ hv)).2, e⟩⟩)
            (Nat.lt_of_not_le fun hl => hn (A.fresh hl hv))⟩
  rcases split hw with ⟨ρ₁, ρ₂, a', κ, rfl, hne, hn, hv, h₁, h₂⟩ | h
  · exact absurd (List.append_eq_nil_iff.1 (key hn hv (Walk.append.2 ⟨a, h₂, h₁⟩))).2 hne
  · exact A.inv.acyclic h

/-! ### What is sure about enums stays right -/

/-- What was known about a place before is not known any more if the place goes through `c`. -/
theorem lost {x : Var} {κ ρ : List Proj} (hr : Rel P n' x ρ) (hc : At s x ρ c) :
    ¬ (P.sure (start n')).fixed x (κ ++ ρ) := by
  intro h
  have h := h.prefix (List.suffix_append κ ρ)
  have rel : Rel P n d.var d.path := by
    by_cases h₀ : d.path = []
    · rw [h₀]; exact .inr rfl
    · exact ((known_used (p := d) A.H A.hi (by simp [Instr.places, h₀])).start A.H A.hi).rel
  have hx := A.relC hr hc
  rcases A.inv.order hx rel hc A.atC A.mutD with ⟨rfl, rfl⟩ | h' | ⟨_, h'⟩
  · exact A.leads.assigned rfl h (List.suffix_refl _)
  · obtain ⟨ρ, σ, μ, _, r, w, _, l, L, rfl, right, _, _, type, _, mem, loan, var, path, _⟩ := h'
    exact A.noWrite mem (hx.lv A.H type) loan var (right ▸ path.trans (List.suffix_append ..))
  · obtain ⟨ρ, σ, μ, _, r, w, _, l, L, left, rfl, _, _, type, _, mem, loan, var, path, kind⟩ := h'
    have k := kind A.mutD
    exact not_fixed A.H A.hi A.leads mem ((left ▸ rel).lv A.H type) loan k.1 var (path.trans (List.suffix_append ..)) k.2 h

/-- If `d` is a whole variable and `e` moves nothing, then all other places are where they were, with the same values. -/
theorem others (hd : d.path = []) (he : ∀ p, ¬ e.Moves p) {y : Var} (hy : y ≠ d.var) {π : List Proj} {a : Addr}
    (hr : Rel P n y π) (h : At s y π a) : At s' y π a ∧ Alike (s'.val a) (s.val a) := by
  have like : ∀ {π a}, Rel P n y π → At s y π a → Alike (s'.val a) (s.val a) := fun {π a} hr h => by
    refine (A.old (fun ρ e => ?_) (h.typed A.inv.typed).1).resolve_right fun ⟨p, _, _, hp, _⟩ => he p hp
    subst e
    obtain ⟨_, π₀, rfl, hc⟩ := A.partC hr h
    exact hy (A.only hr.prefix hc (by simp [hd, Ty.owned])).1
  refine ⟨?_, like hr h⟩
  induction π generalizing a with
  | nil => obtain ⟨b, hb, h⟩ := h; exact ⟨b, by rwa [A.env], h⟩
  | cons σ π ih =>
    obtain ⟨b, hb, hs⟩ := At.cons.1 h
    have hr := hr.prefix (μ := [σ])
    exact At.cons.2 ⟨b, ih hr hb, hs.alike (like hr hb)⟩

theorem sure : (P.sure (start n')).Right P n' s' where
  known := by
    intro x σ π a v hk hr ha hv
    have hf : (P.sure (start n')).fixed x π := .inl ⟨σ, π, hk, List.suffix_refl _⟩
    have hk : (P.sure (start n)).known ⟨x, σ :: π⟩ := by
      rcases A.leads.known hk with h | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩
      · exact h
      · cases h
      · cases h
    rcases A.path hr ha with ⟨b, hc, hn⟩ | ⟨κ, ρ, rfl, hc, _⟩
    · have hr := A.relO hr hn
      rcases A.kept hr b hc with h | ⟨_, ρ, _, b', _, _, _, _, _, rfl, hu, _⟩
      · cases hw : s.val a with
        | none => exact absurd hw (A.inv.there hr b)
        | some w =>
          rw [hv, hw] at h
          refine (A.inv.sure.known hk hr b hw).imp (fun hu => ?_) fun hp hq => hp ?_
          · simpa using h.uninit_iff.2 (congrArg some hu)
          · simpa using (h.part σ).1 (by simpa using hq)
      · rw [State.val_sub, hu] at hv
        exact .inl (Val.uninit_at hv)
    · exact (A.lost hr.prefix hc hf).elim
  tagged := by
    intro t p vs ht
    rcases A.leads.tagged ht with ⟨h, _⟩ | ⟨h, hne⟩
    · cases h
    · simp only [Instr.assign.injEq] at h
      obtain ⟨hd, he, _⟩ := h
      obtain ⟨j, z, hz, hj, hv⟩ := A.tags he
      obtain ⟨b, hb, hcb⟩ := A.atC
      rw [hd] at hb hcb
      cases hcb
      have mv : ∀ q, ¬ e.Moves q := fun q h => by rw [he] at h; obtain ⟨_, h⟩ := h; cases h
      have go : ∀ {i a w}, At s p.var (List.replicate i .right ++ p.path) a → s.val a = some w →
          At s' p.var (List.replicate i .right ++ p.path) a ∧ Alike (s'.val a) (some w) := fun {i a w} h hw => by
        have := A.others (by rw [hd]) mv (by rw [hd]; exact Ne.symm hne) (rel_used (p := p) A.H A.hi
          (by rw [he]; exact List.mem_append_left _ (.head _)) (.inl ⟨_, rfl⟩)) h
        rwa [hw] at this
      refine ⟨b, j, z, by rw [A.env]; exact hb, hz, hj, fun i hi => ?_, fun hj => ?_⟩
      · obtain ⟨a, w, h, hw⟩ := hv.1 i hi
        obtain ⟨h, hl⟩ := go h hw
        obtain ⟨w, hw⟩ := hl.right
        exact ⟨a, w, h, hw⟩
      · obtain ⟨a, w, h, hw⟩ := hv.2 hj
        obtain ⟨h, hl⟩ := go h hw
        obtain ⟨w, hw⟩ := hl.left
        exact ⟨a, w, h, hw⟩
  free := by
    intro x hx
    rcases A.leads.free hx with ⟨h, _⟩ | ⟨_, h⟩
    · rw [A.env]; exact A.inv.sure.free h
    · cases h
  never := A.leads.never

/-- An assignment keeps the invariant. -/
theorem result : Inv P n' s' S' where
  sure := A.sure
  typed := A.typed'
  order := A.order
  acyclic := A.acyclic
  types := A.types
  there := by
    intro y π a h ha
    rcases A.path h ha with ⟨b, hc, hn⟩ | ⟨κ, ρ, rfl, _, ⟨t, ht⟩, ⟨_, h⟩ | ⟨x, τ, hs, b⟩⟩
    · have hr := A.relO h hn
      rcases A.kept hr b hc with h' | ⟨p, ρ, π₀, b', _, rfl, _, hb', _, rfl, hu, _⟩
      · exact fun h₀ => A.inv.there hr b (h'.none_iff.1 h₀)
      · -- the way to the place would go on from where nothing is any more
        obtain ⟨b'', hb'', w⟩ := At.append.1 ha
        cases (A.pathOld h.prefix hb'' fun ρ h _ => hn ρ (h.trans (List.suffix_append ..))).det hb'
        rw [(w.stop (.inr hu)).2, hu]; simp
    · exact h
    · exact fun h₀ => A.inv.there (A.relS hs) b ((A.keptS hs ht b).none_iff.1 h₀)
  init := by
    intro y π a h ha ho hu
    -- a place that was to be filled is `d`, and now it has a value
    have hole : (∀ ρ, a ≠ c.sub ρ) → ¬ Hole P n s a := by
      rintro hac ⟨d', e', n'', hi', _, hc'⟩
      cases A.hi.symm.trans hi'
      exact hac [] (hc'.det A.atC)
    rcases A.path h ha with ⟨b, hc, hn⟩ | ⟨κ, ρ, rfl, _, ⟨t, ht⟩, ⟨h, _⟩ | ⟨x, τ, hs, b⟩⟩
    · have hr := A.relO h hn
      rcases A.kept hr b hc with h' | ⟨p, ρ, π₀, b', _, rfl, _, h₀, hb', rfl, _, ⟨_, _, own⟩ | tk⟩
      · exact (hole hc (A.inv.init hr b ho (h'.uninit_iff.1 hu))).elim
      · rw [ho] at own; cases own
      · -- this is where the value was taken from, and the next instruction puts a new one there
        obtain ⟨b₁, h₁, h₂, _⟩ := A.left tk
        cases hb'.det h₁
        cases A.gone tk h ha hn h₀ hb'
        obtain ⟨e', n'', hi', hm⟩ := Program.filled_iff.1 (A.taken tk).2
        exact ⟨p, e', n'', hi', hm, by simpa using h₂⟩
    · exact (A.new h hu).elim
    · have hu := (A.keptS hs ht b).uninit_iff.1 hu
      by_cases ho' : (P.ty x).owned τ = true
      · exact (A.full hs ht b ho' hu).elim
      · exact (hole (A.apart hs ht b) (A.inv.init (A.relS hs) b (by simpa using ho') hu)).elim

end Assign
end Safety
