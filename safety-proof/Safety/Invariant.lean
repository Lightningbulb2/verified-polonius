/-
# The invariant

What is true at the start of every node, if both rule sets have no error in common. Its core is `order`: if two
places are at the same address and one of them may change it, then one was derived from the other, and a live
lifetime still contains the loan that shows it, for both rule sets. Then an instruction that would destroy what is
there under the other one's feet invalidates that loan, and that is an error for both.

It also contains what the check in `Safety/Variants.lean` says about enums (`Sure.Right`). This stays right because nothing
that is `fixed` was borrowed with a `&mut` that can still be used: see `kind` in `Der`.

`Inv.shrink` says that the invariant is kept by all instructions that only remove pointers.
-/
import Safety.Memory
import Safety.System

namespace Safety

/-- The place `(x₁, π₁)` was derived from `(x₂, π₂)`: one of the references it goes through, the one at the end of
`ρ`, was borrowed from `(x₂, σ)` or a place that leads there, and the rest `μ` of both paths is the same. The
lifetime `r` of this reference contains the loan `l`. If the first place may be changed, then nothing is known about what is
in the second one. -/
inductive Der (P : System) (p : Nat) (s : State) (x₁ : Var) (π₁ : List Proj) (x₂ : Var) (π₂ : List Proj) : Prop
  | mk (ρ σ μ : List Proj) (b : Addr) (r : Region) (w : Mut) (t : Ty) (l : Node) (L : Loan)
    (left : π₁ = μ ++ .deref :: ρ) (right : π₂ = μ ++ σ)
    (at₁ : At s x₁ (.deref :: ρ) b) (at₂ : At s x₂ σ b)
    (type : (P.ty x₁).at ρ = some (.ref r w t)) (mutable : t.mutable μ = true)
    (mem : In P p r l) (loan : P.loan l = some L) (var : L.place.var = x₂) (path : L.place.path <:+ σ)
    (kind : (P.ty x₁).mutable π₁ = true → L.kind = .mut ∧ ¬ (P.sure p).fixed x₂ π₂)

/-- The lifetimes in the type of the place are live, either with its variable, or because they are always live: then the
place is plain, or it is reached from one that is. -/
def Known (P : System) (p : Nat) (x : Var) (π : List Proj) : Prop :=
  Live P x p ∨ ∃ κ ρ, π = κ ++ ρ ∧ Plain P ⟨x, ρ⟩ p

/-- The places that count at a node: those that are known, and what a variable owns. -/
def Rel (P : System) (n : Node) (x : Var) (π : List Proj) : Prop :=
  Known P (start n) x π ∨ (P.ty x).owned π = true

/-- The next instruction moves a new value to the address `a`. -/
def Hole (P : System) (n : Node) (s : State) (a : Addr) : Prop :=
  ∃ d e n', P.code n = some (.assign d (.make e) n') ∧ e.moves = true ∧ At s d.var d.path a

/-- The enum in `p` is in its variant number `j` of `n`. -/
def Variant (s : State) (p : Place) (n j : Nat) : Prop :=
  (∀ i < j, ∃ a w, At s p.var (List.replicate i .right ++ p.path) a ∧ s.val a = some (.right w)) ∧
    (j + 1 < n → ∃ a w, At s p.var (List.replicate j .right ++ p.path) a ∧ s.val a = some (.left w))

/-- What is `Sure` is right in the state `s`. For what lies behind references, only as long as the place counts. -/
structure Sure.Right (P : System) (n : Node) (k : Sure) (s : State) : Prop where
  known : ∀ {x σ π a v}, k.known ⟨x, σ :: π⟩ → Rel P n x π → At s x π a → s.val a = some v →
    v = .uninit ∨ v.part σ ≠ none
  tagged : ∀ {t p vs}, k.tagged t p vs → ∃ (b : Block) (j : Nat) (v : Int), s.env t = some b ∧
    s.val ⟨b, []⟩ = some (.int v) ∧ vs[j]? = some v ∧ Variant s p vs.length j
  free : ∀ {x}, k.free x → s.env x = none
  never : ¬ k.never

structure Inv (P : System) (n : Node) (s : State) (S : Block → Ty) : Prop where
  typed : Typed P S s
  /-- What a place that counts leads to is there. -/
  there : ∀ {x π a}, Rel P n x π → At s x π a → s.val a ≠ none
  /-- Nothing that counts and lies behind a reference is without a value, except for a place whose value was
  dropped or moved away and that is filled again at once. -/
  init : ∀ {x π a}, Rel P n x π → At s x π a → (P.ty x).owned π = false → s.val a = some .uninit → Hole P n s a
  order : ∀ {x₁ π₁ x₂ π₂ a}, Rel P n x₁ π₁ → Rel P n x₂ π₂ → At s x₁ π₁ a → At s x₂ π₂ a →
    (P.ty x₂).mutable π₂ = true → (x₁ = x₂ ∧ π₁ = π₂) ∨ Der P (start n) s x₁ π₁ x₂ π₂ ∨
      ((P.ty x₁).mutable π₁ = true ∧ Der P (start n) s x₂ π₂ x₁ π₁)
  acyclic : Acyclic s
  /-- What is written through one place has a type that is right for all others at the same address. This is said for each
  part `κ` of the type, as the lifetimes in the other parts may have ended. The value does not need to have this part. For
  the rules of `VP/Alpha.lean` all this is only true for lifetimes behind `&mut`. It is enough: a place that is not behind
  `&mut` is owned, and before something is written there, all others are gone. -/
  types : ∀ {x₁ π₁ x₂ π₂ a t₁ t₂} (κ), Known P (start n) x₁ (κ ++ π₁) → Known P (start n) x₂ (κ ++ π₂) →
    At s x₁ π₁ a → At s x₂ π₂ a → (P.ty x₂).mutable π₂ = true →
    (P.ty x₁).at (κ ++ π₁) = some t₁ → (P.ty x₂).at (κ ++ π₂) = some t₂ →
    TyLe (Le P (start n)) ((P.ty x₂).viaMut (κ ++ π₂)) t₂ t₁
  sure : (P.sure (start n)).Right P n s

variable {P : System}

theorem Variant.known {s : State} {p : Place} {n j : Nat} (h : Variant s p n j) {x : Var} {σ : Proj} {π : List Proj}
    (hq : InVariant p n j ⟨x, σ :: π⟩) {a : Addr} (ha : At s x π a) {v : Val} (hv : s.val a = some v) : v.part σ ≠ none := by
  obtain ⟨rfl : x = p.var, ⟨i, hi, hq⟩ | ⟨hj, hq⟩⟩ := hq <;> obtain ⟨rfl, rfl⟩ := List.cons.inj hq
  · obtain ⟨b, w, hb, h⟩ := h.1 i hi
    cases ha.det hb; cases hv.symm.trans h; simp [Val.part]
  · obtain ⟨b, w, hb, h⟩ := h.2 hj
    cases ha.det hb; cases hv.symm.trans h; simp [Val.part]

theorem Inv.fine {n : Node} {s : State} {S : Block → Ty} (h : Inv P n s S) {x : Var} {π : List Proj} {a : Addr}
    (hr : Rel P n x π) (ha : At s x π a) (hh : ¬ Hole P n s a) : Fine P s x π a :=
  ⟨h.there hr ha, fun ho hu => hh (h.init hr ha ho hu)⟩

theorem Known.append {p : Nat} {x : Var} {π : List Proj} (h : Known P p x π) (κ : List Proj) : Known P p x (κ ++ π) :=
  h.imp_right fun ⟨μ, ρ, e, h⟩ => ⟨κ ++ μ, ρ, by rw [e, List.append_assoc], h⟩

/-- A variable owns nothing behind a reference. So, if something behind it is known, the reference is, too. -/
theorem Known.before {p : Nat} {x : Var} {μ ρ : List Proj} {σ : Proj} {r : Region} {w : Mut} {t : Ty}
    (h : Known P p x (μ ++ σ :: ρ)) (ht : (P.ty x).at ρ = some (.ref r w t)) : Known P p x ρ := by
  refine h.imp_right ?_
  rintro ⟨κ, ρ₀, e, h⟩
  rcases List.suffix_or_suffix_of_suffix (⟨κ, e.symm⟩ : ρ₀ <:+ μ ++ σ :: ρ)
    (⟨μ ++ [σ], by simp⟩ : ρ <:+ μ ++ σ :: ρ) with ⟨ν, h'⟩ | ⟨ν, h'⟩
  · exact ⟨ν, ρ₀, h'.symm, h⟩
  · rcases List.eq_nil_or_concat ν with rfl | ⟨ν, τ, rfl⟩
    · exact ⟨[], ρ₀, h', h⟩
    · have := h.1
      rw [Place.owned, ← h', List.concat_eq_append, List.append_assoc, List.singleton_append, Ty.not_owned ht] at this
      cases this

theorem Known.rel {n : Node} {x : Var} {π : List Proj} (h : Known P (start n) x π) : Rel P n x π := .inl h

theorem Rel.prefix {n : Node} {x : Var} {μ π : List Proj} (h : Rel P n x (μ ++ π)) : Rel P n x π := by
  rcases h with (h | ⟨κ, ρ, e, h⟩) | h
  · exact .inl (.inl h)
  · rcases List.suffix_or_suffix_of_suffix ⟨κ, e.symm⟩ (List.suffix_append μ π) with ⟨ν, h'⟩ | ⟨ν, h'⟩
    · exact .inl (.inr ⟨ν, ρ, h'.symm, h⟩)
    · exact .inr (Ty.owned_prefix (ρ := ν) (by rw [h']; exact h.1))
  · exact .inr (Ty.owned_prefix h)

/-- A place that goes through a reference only counts if this reference is known. -/
theorem Rel.known {n : Node} {x : Var} {μ ρ : List Proj} {σ : Proj} {r : Region} {w : Mut} {t : Ty}
    (h : Rel P n x (μ ++ σ :: ρ)) (ht : (P.ty x).at ρ = some (.ref r w t)) : Known P (start n) x ρ :=
  (h.resolve_right (by simp [Ty.not_owned ht])).before ht

/-! ## Accesses and loans -/

/-- An access conflicts with the loans of all places on the way, and of those further on that it reaches. -/
theorem Access.conflicts_of {a : Access} {L : Loan} {κ : List Proj} {T : Ty} (hT : a.place.ty P = some T)
    (hv : a.place.var = L.place.var) (hw : a.write = true ∨ L.kind = .mut)
    (hp : L.place.path <:+ κ ++ a.place.path) (hd : ∀ κ', κ' <:+ κ → a.depth.reaches T κ' = true) :
    a.conflicts P L = true := by
  have hw : (a.write || L.kind == .mut) = true := by simpa using hw
  simp only [Access.conflicts, hv, beq_self_eq_true, hw, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
    List.isSuffixOf_iff_suffix, hT, Option.getD_some]
  rcases List.suffix_or_suffix_of_suffix hp (List.suffix_append κ _) with h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    obtain ⟨κ', h'⟩ := h
    rw [← h'] at hp ⊢
    have : κ' <:+ κ := by
      obtain ⟨ν, h⟩ := hp
      rw [← List.append_assoc] at h
      exact ⟨ν, List.append_cancel_right h⟩
    simpa using hd κ' this

/-- An instruction that writes to a part of `x`, or to what is behind it, uses this place. -/
theorem Instr.access_used {i : Instr} {a : Access} (h : a ∈ i.accesses) (hw : a.write = true) :
    a.place.path = [] ∨ a.place ∈ i.places := by
  have op : ∀ {o : Operand}, a ∈ o.accesses → a.place ∈ o.places := by
    intro o h; cases o <;> simp_all [Operand.accesses, Operand.places]
  have ex : ∀ {e : Expr}, a ∈ e.accesses → a.place ∈ e.places := by
    intro e
    induction e with
    | op o => exact op
    | pair a b iha ihb =>
      simp only [Expr.accesses, Expr.places, List.mem_append]; exact Or.imp iha ihb
    | left a t ih | right t a ih => exact ih
  cases i <;> simp only [Instr.accesses, List.mem_append, List.mem_singleton, List.not_mem_nil] at h
  · next p e n =>
    rcases h with h | rfl
    · refine .inr (List.mem_append_left _ ?_)
      cases e <;> simp only [Rvalue.accesses, List.mem_singleton, List.not_mem_nil] at h
      · exact ex h
      · subst h; simp [Rvalue.places]
      · exact op h
      · exact ex h
      · subst h; simp [Rvalue.places]
    · by_cases hp : p.path = [] <;> simp [Instr.places, hp]
  · subst h
    next p n => by_cases hp : p.path = [] <;> simp [Instr.places, hp]
  · subst h; exact .inl rfl
  · exact .inr (op h)
  · subst h; cases hw
  · rcases h with h | rfl
    · obtain ⟨o, ho, h⟩ := List.mem_flatMap.1 h
      exact .inr (List.mem_flatMap.2 ⟨o, ho, op h⟩)
    · exact .inl rfl

section flow
variable {n : Node} (H : Laws P n)
include H

theorem lv_at {x : Var} {ρ : List Proj} {p : Nat} {r : Region} {w : Mut} {t : Ty} (hx : Live P x p)
    (ht : (P.ty x).at ρ = some (.ref r w t)) : Lv P r p :=
  lv_of_live H hx (Ty.regions_at ht (.head _))

theorem Known.lv {p : Nat} {x : Var} {π : List Proj} {t : Ty} {r : Region} (h : Known P p x π)
    (ht : (P.ty x).at π = some t) (hr : r ∈ t.regions) : Lv P r p := by
  rcases h with h | ⟨κ, ρ, rfl, h⟩
  · exact lv_of_live H h (Ty.regions_at ht hr)
  · obtain ⟨u, hu⟩ := Ty.at_prefix ht
    rw [Ty.at_append _ hu] at ht
    exact (h.2 u hu r (Ty.regions_at ht hr)).lv

/-- If a place counts, the lifetimes of the references on the way are live. -/
theorem Rel.lv {m : Node} {x : Var} {μ ρ : List Proj} {σ : Proj} {r : Region} {w : Mut} {t : Ty}
    (h : Rel P m x (μ ++ σ :: ρ)) (ht : (P.ty x).at ρ = some (.ref r w t)) : Lv P r (start m) :=
  (h.known ht).lv H ht (.head _)

theorem both_at {x : Var} {π ρ : List Proj} {t : Ty} {r : Region} (ht : (P.ty x).at π = some t)
    (hr : t.reg ρ = some r) (hv : (P.ty x).viaMut π = true ∨ t.viaMut ρ = true) : Both P r :=
  both_of_mut H (Ty.reg_viaMut (π := ρ ++ π) (by rwa [Ty.reg_append _ ht])
    (by rwa [Ty.viaMut_append _ ht, Bool.or_eq_true]))

variable {m : Node} {i : Instr} (hi : P.code n = some i)
include hi

theorem Known.mid (hm : m ∈ i.succs) {x : Var} {π : List Proj} (h : Known P (Safety.start m) x π) (hd : x ∉ i.defs) :
    Known P (Safety.mid n) x π :=
  h.imp (live_succ H hi hm · hd) fun ⟨κ, ρ, e, h⟩ =>
    ⟨κ, ρ, e, h.1, fun t ht r hr => always_mid H hi hm (h.2 t ht r hr)⟩

theorem Known.start {x : Var} {π : List Proj} (h : Known P (Safety.mid n) x π) : Known P (Safety.start n) x π :=
  h.imp (live_start H hi) fun ⟨κ, ρ, e, h⟩ => ⟨κ, ρ, e, h.1, fun t ht r hr => always_start H hi (h.2 t ht r hr)⟩

/-- What counts after an instruction counted before it, unless its variable got a new value. -/
theorem Rel.back (hm : m ∈ i.succs) {x : Var} {π : List Proj} (h : Rel P m x π) (hd : x ∉ i.defs) : Rel P n x π :=
  h.imp_left fun h => (h.mid H hi hm hd).start H hi

theorem Rel.lv_mid (hm : m ∈ i.succs) {x : Var} {μ ρ : List Proj} {σ : Proj} {r : Region} {w : Mut} {t : Ty}
    (h : Rel P m x (μ ++ σ :: ρ)) (hd : x ∉ i.defs) (ht : (P.ty x).at ρ = some (.ref r w t)) :
    Lv P r (Safety.mid n) :=
  ((h.known ht).mid H hi hm hd).lv H ht (.head _)

omit m in
/-- A place that an instruction uses is known. -/
theorem known_used {p : Place} (hp : p ∈ i.places) : Known P (Safety.mid n) p.var p.path :=
  (used H hi hp).imp_right fun h => ⟨[], p.path, rfl, h⟩

omit m in
/-- All that is reached from a place that an instruction uses counts, and so does the way to it. -/
theorem rel_used {p : Place} (hp : p ∈ i.places) {π : List Proj} (h : (∃ κ, π = κ ++ p.path) ∨ π <:+ p.path) :
    Rel P n p.var π := by
  have h' := (known_used H hi hp).start H hi
  rcases h with ⟨κ, rfl⟩ | ⟨ν, h⟩
  · exact (h'.append κ).rel
  · exact Rel.prefix (μ := ν) (by rw [h]; exact h'.rel)

theorem tyLe_mid {x y : Var} {π μ : List Proj} {t u : Ty} {full : Bool} (h : TyLe (Le P (start n)) full t u)
    (hf : full = true → (P.ty x).viaMut π = true) (hx : Known P (mid n) x π) (hy : Known P (mid n) y μ)
    (ht : (P.ty x).at π = some t) (hu : (P.ty y).at μ = some u) : TyLe (Le P (mid n)) full t u := by
  refine h.mono fun i a b ha hb => ?_
  have la := hx.lv H ht (Ty.reg_mem ha)
  have lb := hy.lv H hu (Ty.reg_mem hb)
  exact ⟨fun hv h => le_mid H hi h la lb (both_at H ht ha (hv.imp_left hf)),
    fun hv h' => le_mid H hi h' lb la (both_at H hu hb (.inr (by rwa [← Ty.erase_viaMut h.1])))⟩

theorem tyLe_succ (hm : m ∈ i.succs) {x y : Var} {π μ : List Proj} {t u : Ty} {full : Bool}
    (h : TyLe (Le P (mid n)) full t u) (hf : full = true → (P.ty x).viaMut π = true)
    (hx : Known P (start m) x π) (hy : Known P (start m) y μ) (ht : (P.ty x).at π = some t)
    (hu : (P.ty y).at μ = some u) : TyLe (Le P (start m)) full t u := by
  refine h.mono fun i a b ha hb => ?_
  have la := hx.lv H ht (Ty.reg_mem ha)
  have lb := hy.lv H hu (Ty.reg_mem hb)
  exact ⟨fun hv h => le_succ H hi hm h la lb (both_at H ht ha (hv.imp_left hf)),
    fun hv h' => le_succ H hi hm h' lb la (both_at H hu hb (.inr (by rwa [← Ty.erase_viaMut h.1])))⟩

theorem In.step (hm : m ∈ i.succs) {r r' : Region} {l : Node} {L : Loan} (h : In P (start n) r l)
    (hr : Lv P r (mid n)) (hle : Le P (mid n) r r') (hr' : Lv P r' (start m)) (hl : P.loan l = some L)
    (hk : i.kills.any (·.overlaps L.place) = false) : In P (start m) r' l :=
  in_succ H hi hm ((in_mid H hi h hr).le hle) hr' hl hk

omit m in
/-- No access of an instruction conflicts with a loan in a live lifetime. -/
theorem no_conflict {r : Region} {l : Node} {L : Loan}
    (h : In P (start n) r l) (hr : Lv P r (start n)) (hl : P.loan l = some L) {a : Access}
    (ha : a ∈ i.accesses) : a.conflicts P L = false := by
  have := not_invalidated H hi h hr hl
  simp only [Instr.invalidates, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at this
  exact this.1 a ha

/-- What is known where the program really goes on follows from what was known before. -/
theorem leads (hm : m ∈ i.succs) {s : State} (h : (P.sure (Safety.start n)).Right P n s)
    (switch : ∀ {o cs other t}, i = .switch o cs other → o.places = [⟨t, []⟩] →
      ∃ (b : Block) (z : Int), s.env t = some b ∧ s.val ⟨b, []⟩ = some (.int z) ∧ target cs other z = m := by simp) :
    (P.sure (Safety.start n)).Leads P i m (P.sure (Safety.start m)) := by
  refine (H.sure hi hm h.never).resolve_left ?_
  rintro ⟨o, cs, other, t, p, vs, h₁, h₂, h₃, h₄⟩
  obtain ⟨b, z, hb, hz, e⟩ := switch h₁ h₂
  obtain ⟨b', j, z', hb', hz', hj, _⟩ := h.tagged h₃
  cases hb.symm.trans hb'; cases hz.symm.trans hz'
  exact h₄ z (List.mem_of_getElem? hj) e

/-- If a place was borrowed with a `&mut` that can still be used, then an instruction cannot find out anything about it. -/
theorem not_fixed (H' : (P.sure (Safety.start n)).Leads P i m (P.sure (Safety.start m))) {r : Region} {l : Node} {L : Loan}
    (h : In P (Safety.start n) r l) (hr : Lv P r (Safety.start n)) (hl : P.loan l = some L) (kind : L.kind = .mut) {x : Var}
    (var : L.place.var = x) {π : List Proj} (path : L.place.path <:+ π) (hf : ¬ (P.sure (Safety.start n)).fixed x π) :
    ¬ (P.sure (Safety.start m)).fixed x π := fun h' =>
  (H'.fixed h').elim hf fun h' => by
    have := not_invalidated H hi h hr hl
    rw [h' hl kind var path] at this; cases this

omit m in
/-- An instruction writes, moves or drops the place `p` at the address `c`. Consider what is destroyed by this: the
end of a path `κ` from `c` that the access reaches. If another place that counts is there, too, it goes through `c`.
And if a variable owns `p`, then there is no other. -/
theorem through {s : State} {S : Block → Ty} (inv : Inv P n s S) {p : Place} {depth : Depth}
    (ha : (⟨p, depth, true⟩ : Access) ∈ i.accesses) {T : Ty} (hT : (P.ty p.var).at p.path = some T)
    (hm : (P.ty p.var).mutable p.path = true) {c a : Addr} (hp : At s p.var p.path c) {κ : List Proj}
    (hw : Walk s c κ a) (ho : T.owned κ = true) (hd : ∀ κ', κ' <:+ κ → depth.reaches T κ' = true)
    {y : Var} {π : List Proj} (hr : Rel P n y π) (hy : At s y π a) :
    (y = p.var ∧ π = κ ++ p.path) ∨ (p.owned P = false ∧ ∃ π₀, π = κ ++ π₀ ∧ At s y π₀ c) := by
  have rel : Rel P n p.var (κ ++ p.path) := by
    rcases Instr.access_used ha rfl with h | h
    · have h : p.path = [] := h
      rw [h] at hT ⊢
      simp only [Ty.at, Option.some.injEq] at hT
      exact .inr (by rwa [List.append_nil, hT])
    · exact rel_used H hi h (.inl ⟨κ, rfl⟩)
  rcases inv.order hr rel hy (At.append.2 ⟨c, hp, hw⟩)
      (by rw [Ty.mutable_append _ hT, hm, Ty.owned_mutable ho]; rfl) with
    h | ⟨ρ, σ, μ, b, r, w, t, l, L, rfl, right, _, _, type, _, mem, loan, var, path, _⟩ |
      ⟨_, ρ, σ, μ, b, r, w, t, l, L, left, rfl, at₁, at₂, type, _⟩
  · exact .inl h
  · have := no_conflict H hi mem (hr.lv H type) loan ha
    rw [Access.conflicts_of (a := ⟨p, depth, true⟩) hT var.symm (.inl rfl)
      (right ▸ path.trans (List.suffix_append μ σ)) hd] at this
    cases this
  · -- the reference that shows the derivation is on the way to `p`, as `κ` goes through none
    have : ∃ ν, p.path = ν ++ .deref :: ρ ∧ μ = κ ++ ν := by
      rcases List.append_eq_append_iff.1 left with ⟨ν, h₁, h₂⟩ | ⟨ν, h₁, h₂⟩
      · exact ⟨ν, h₂, h₁⟩
      · cases ν with
        | nil => exact ⟨[], by simpa using h₂.symm, by simpa using h₁.symm⟩
        | cons τ ν =>
          simp only [List.cons_append, List.cons.injEq] at h₂
          obtain ⟨rfl, rfl⟩ := h₂
          rw [Ty.at_append _ hT] at type
          rw [h₁, Ty.not_owned type] at ho; cases ho
    obtain ⟨ν, hν, rfl⟩ := this
    refine .inr ⟨?_, ν ++ σ, List.append_assoc .., at₁.shift at₂ (hν ▸ hp)⟩
    rw [Place.owned, hν, Ty.not_owned type]

omit H hi in
/-- What is sure is right after an instruction that only takes values away. A test and a `switch` may have found out more. -/
theorem sure_kept {s s' : State} (h : (P.sure (Safety.start n)).Right P n s)
    (L : (P.sure (Safety.start n)).Leads P i m (P.sure (Safety.start m)))
    (same : ∀ {x π a}, Rel P m x π → At s' x π a →
      s'.val a = some .uninit ∨ Rel P n x π ∧ At s x π a ∧ Alike (s'.val a) (s.val a))
    (env : ∀ {x}, (∀ m', i ≠ .storageLive x m') → s.env x = none → s'.env x = none)
    (assign : ∀ d e m', i ≠ .assign d e m' := by simp)
    (gone : ∀ {x m'}, i = .storageDead x m' → (P.sure (Safety.start m)).free x → s'.env x = none := by simp)
    (goto : ∀ {m'}, i = .goto m' → s' = s := by simp)
    (test : ∀ {p no}, i = .test p m no → m ≠ no → ∀ {σ π a v}, σ ≠ .deref → σ :: π <:+ p.path → At s p.var π a →
      s.val a = some v → v.part σ ≠ none := by simp)
    (switch : ∀ {o cs other t}, i = .switch o cs other → o.places = [⟨t, []⟩] →
      ∃ (b : Block) (z : Int), s.env t = some b ∧ s.val ⟨b, []⟩ = some (.int z) ∧ target cs other z = m := by simp) :
    (P.sure (Safety.start m)).Right P m s' := by
  -- what a `switch` on the number for a variant has found out
  have found : ∀ {o cs other t p vs}, i = .switch o cs other → o.places = [⟨t, []⟩] →
      (P.sure (Safety.start n)).tagged t p vs → ∃ j z, vs[j]? = some z ∧ target cs other z = m ∧ Variant s p vs.length j := by
    intro o cs other t p vs h₁ h₂ h₃
    obtain ⟨b, z, hb, hz, e⟩ := switch h₁ h₂
    obtain ⟨b', j, z', hb', hz', hj, hv⟩ := h.tagged h₃
    cases hb.symm.trans hb'; cases hz.symm.trans hz'
    exact ⟨j, z, hj, e, hv⟩
  refine ⟨fun {x σ π a v} hk hr ha hv => ?_, fun ht => ?_, fun hx => ?_, L.never⟩
  · rcases same hr ha with hu | ⟨hr', ha', hl⟩
    · exact .inl (Option.some.inj (hv.symm.trans hu))
    cases hw : s.val a with
    | none => rw [hv, hw] at hl; simp [Alike] at hl
    | some w =>
      rw [hv, hw] at hl
      have : w = .uninit ∨ w.part σ ≠ none := by
        rcases L.known hk with hk | ⟨p, no, he, hne, rfl, hp, hσ⟩ | ⟨o, cs, other, t, p, vs, h₁, h₂, h₃, h₄⟩
        · exact h.known hk hr' ha' hw
        · exact .inr (test he hne (by simpa using hσ) hp ha' hw)
        · obtain ⟨j, z, hj, e, hv⟩ := found h₁ h₂ h₃
          exact .inr (hv.known (h₄ j z hj e) ha' hw)
      refine this.imp (fun hu => ?_) fun hp hq => hp ?_
      · simpa using hl.uninit_iff.2 (congrArg some hu)
      · simpa using (hl.part σ).1 (by simpa using hq)
  · rcases L.tagged ht with ⟨he, ht⟩ | ⟨he, _⟩
    · cases goto he; exact h.tagged ht
    · exact absurd he (assign _ _ _)
  · rcases L.free hx with ⟨hx, hl⟩ | ⟨_, he⟩
    · exact env hl (h.free hx)
    · exact gone he hx

/-- The invariant is kept if every place that still counts was at the same address before. The only exception
is a variable that gets a new block, or a new value. -/
theorem Inv.shrink {s s' : State} {S S' : Block → Ty} (h : Inv P n s S) (hm : m ∈ i.succs)
    (lead : (P.sure (Safety.start n)).Leads P i m (P.sure (Safety.start m)))
    (typed' : Typed P S' s') (acyclic' : Acyclic s') (new : Block) (y : Var)
    (paths : ∀ {x π a}, Rel P m x π → At s' x π a →
      (At s x π a ∧ x ∉ i.defs ∧ ∀ q, i.kills = some q → q.var ≠ x) ∨
        (a = ⟨new, []⟩ ∧ x = y ∧ π = [] ∧ (s.env x = none ∨ ∃ q, i.kills = some q ∧ q.var = x)))
    (hnew : ∀ {x π a}, Rel P m x π → x ∉ i.defs → At s x π a → a.block ≠ new)
    (there' : ∀ {x π a}, Rel P m x π → At s' x π a → s'.val a ≠ none)
    (init' : ∀ {x π a}, Rel P m x π → At s' x π a → (P.ty x).owned π = false → s'.val a = some .uninit →
      Hole P m s' a) (sure' : (P.sure (Safety.start m)).Right P m s') : Inv P m s' S' := by
  have rel : ∀ {x π}, Rel P m x π → x ∉ i.defs → Rel P n x π := fun h hd => h.back H hi hm hd
  -- a derivation stays one
  have der : ∀ {x₁ π₁ x₂ π₂ a}, Rel P m x₁ π₁ → Rel P m x₂ π₂ → At s' x₁ π₁ a → At s' x₂ π₂ a →
      x₁ ∉ i.defs → (∀ q, i.kills = some q → q.var ≠ x₂) → Der P (start n) s x₁ π₁ x₂ π₂ →
      Der P (start m) s' x₁ π₁ x₂ π₂ := by
    intro x₁ π₁ x₂ π₂ a h₁ h₂ a₁ a₂ hd hk
    rintro ⟨ρ, σ, μ, b, r, w, t, l, L, rfl, rfl, at₁, at₂, type, mutable, mem, loan, var, path, kind⟩
    have ⟨b₁, hb₁⟩ := a₁.prefix
    have ⟨b₂, hb₂⟩ := a₂.prefix
    have e₁ : b₁ = b := (paths h₁.prefix hb₁).elim (fun h => h.1.det at₁) fun h => by simp at h
    have e₂ : b₂ = b := (paths h₂.prefix hb₂).elim (fun h => h.1.det at₂) fun h => by
      obtain ⟨_, _, rfl, h⟩ := h
      obtain ⟨_, h', _⟩ := at₂
      rcases h with h | ⟨q, hq, h⟩
      · rw [h] at h'; cases h'
      · exact (hk q hq h).elim
    subst e₁; subst e₂
    refine ⟨ρ, σ, μ, _, r, w, t, l, L, rfl, rfl, hb₁, hb₂, type, mutable,
      In.step H hi hm mem (h₁.lv_mid H hi hm hd type) (.refl _) (h₁.lv H type) loan ?_,
      loan, var, path, fun hm' => ⟨(kind hm').1, not_fixed H hi lead mem ((rel h₁ hd).lv H type) loan (kind hm').1 var
        (path.trans (List.suffix_append ..)) (kind hm').2⟩⟩
    cases hq : i.kills with
    | none => rfl
    | some q => simp [Place.overlaps, var, hk q hq]
  refine ⟨typed', there', init', ?_, acyclic', ?_, sure'⟩
  · intro x₁ π₁ x₂ π₂ a h₁ h₂ a₁ a₂ hmut
    rcases paths h₁ a₁ with ⟨b₁, d₁, c₁⟩ | ⟨rfl, rfl, rfl, _⟩
    · rcases paths h₂ a₂ with ⟨b₂, d₂, c₂⟩ | ⟨rfl, rfl, rfl, _⟩
      · rcases h.order (rel h₁ d₁) (rel h₂ d₂) b₁ b₂ hmut with h | h | ⟨h', h⟩
        · exact .inl h
        · exact .inr (.inl (der h₁ h₂ a₁ a₂ d₁ c₂ h))
        · exact .inr (.inr ⟨h', der h₂ h₁ a₂ a₁ d₂ c₁ h⟩)
      · exact absurd rfl (hnew h₁ d₁ b₁)
    · rcases paths h₂ a₂ with ⟨b₂, d₂, _⟩ | ⟨_, rfl, rfl, _⟩
      · exact absurd rfl (hnew h₂ d₂ b₂)
      · exact .inl ⟨rfl, rfl⟩
  · intro x₁ π₁ x₂ π₂ a t₁ t₂ κ l₁ l₂ a₁ a₂ hmut e₁ e₂
    rcases paths l₁.rel.prefix a₁ with ⟨b₁, d₁, c₁⟩ | ⟨rfl, rfl, rfl, _⟩
    · rcases paths l₂.rel.prefix a₂ with ⟨b₂, d₂, c₂⟩ | ⟨rfl, rfl, rfl, _⟩
      · have m₁ := l₁.mid H hi hm d₁
        have m₂ := l₂.mid H hi hm d₂
        have := h.types κ (m₁.start H hi) (m₂.start H hi) b₁ b₂ hmut e₁ e₂
        exact tyLe_succ H hi hm (tyLe_mid H hi this id m₂ m₁ e₂ e₁) id l₂ l₁ e₂ e₁
      · exact absurd rfl (hnew l₁.rel.prefix d₁ b₁)
    · rcases paths l₂.rel.prefix a₂ with ⟨b₂, d₂, _⟩ | ⟨_, rfl, rfl, _⟩
      · exact absurd rfl (hnew l₂.rel.prefix d₂ b₂)
      · cases e₁.symm.trans e₂; exact .refl .refl _

end flow
end Safety
