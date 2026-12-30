/-
# An instruction never looks into the wrong variant

If what is sure about the enums is enough for an instruction (`Sure.Enough`), then it does not end with the errors `variant` and
`invalid` (`step_sure`): each enum on the way to a place is in the right variant, a variable that gets storage has none, and the
rest follows from the types.
-/
import Safety.Eval
import Safety.Found

namespace Safety

/-- The program looked into a variant in which an enum is not, or it is ill formed. -/
def Odd (e : Err) : Prop := e = .variant ∨ e = .invalid

namespace Sure

/-- Each enum on the way to the place is surely in the variant that the way goes into. -/
def Way (k : Sure) (p : Place) : Prop :=
  ∀ σ π, σ :: π <:+ p.path → σ = .left ∨ σ = .right → k.known ⟨p.var, σ :: π⟩

/-- What is sure is enough for the instruction. -/
def Enough (k : Sure) : Instr → Prop
  | .assign d e _ => (∀ p ∈ e.places, k.Way p) ∧ k.Way d
  | .drop p _ => k.Way p
  | .storageLive x _ => k.free x
  | .switch o _ _ => ∀ p ∈ o.places, k.Way p
  | .call _ _ _ args _ _ => ∀ o ∈ args, ∀ p ∈ o.places, k.Way p
  | .unreachable => False
  | .test .. | .storageDead .. | .goto _ | .ret | .resume => True

theorem Way.nil {k : Sure} {x : Var} : k.Way ⟨x, []⟩ := fun _ _ h => by simp at h

end Sure

/-- What the check in `Safety/Variants.lean` says is enough. -/
theorem Found.enough {k : Found} {i : Instr} (h : k.allows i = true) : k.sure.Enough i := by
  have way : ∀ {p : Place}, k.way p = true → k.sure.Way p := fun hp σ π hs hσ =>
    way_known hp (q := ⟨_, σ :: π⟩) rfl hs (by rcases hσ with rfl | rfl <;> rfl)
  cases i with
  | assign d e n =>
    simp only [allows, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨fun p hp => way (h.1 p hp), way h.2⟩
  | drop p n => exact way h
  | storageLive x n => exact h
  | switch o cs b => exact fun p hp => way (List.all_eq_true.1 h p hp)
  | call d f ρ args a b => exact fun o ho p hp => way (List.all_eq_true.1 (List.all_eq_true.1 h o ho) p hp)
  | unreachable => cases h
  | _ => trivial

/-! ## Where the errors come from -/

section errors
variable {P : System} {s : State}

theorem read_odd {a : Addr} {e : Err} (h : s.read a = .error e) : ¬ Odd e := by
  unfold State.read at h
  split at h
  · cases h; simp [Odd]
  · split at h <;> cases h; simp [Odd]

theorem write_odd {a : Addr} {w : Val} {e : Err} (h : s.write a w = .error e) : ¬ Odd e := by
  unfold State.write at h
  split at h
  · cases h; simp [Odd]
  · split at h <;> cases h; simp [Odd]

theorem free_odd {b : Block} {e : Err} (h : s.free b = .error e) : ¬ Odd e := by
  unfold State.free at h
  split at h <;> cases h; simp [Odd]

theorem missing_odd {p : Place} : ¬ Odd (p.missing P) := by unfold Place.missing; split <;> simp [Odd]

theorem check_odd {e₀ : Err} (h₀ : ¬ Odd e₀) {n : Nat} {v : Val} {e : Err} (h : s.check e₀ n v = .error e) : ¬ Odd e := by
  induction n, v using Val.boundRec with
  | uninit n => simp only [State.check, Except.error.injEq] at h; exact h ▸ h₀
  | int | ref => simp [State.check] at h
  | zero b => simp only [State.check, Except.error.injEq] at h; subst h; simp [Odd]
  | box n b ih =>
    simp only [State.check, bind_err] at h
    rcases h with h | ⟨w, _, h⟩
    · exact read_odd h
    · exact ih w h
  | pair n v w ih₁ ih₂ =>
    simp only [State.check, bind_err] at h
    rcases h with h | ⟨_, _, h⟩
    · exact ih₁ h
    · exact ih₂ h
  | left n v ih | right n v ih => simp only [State.check] at h; exact ih h

theorem dropVal_odd {n : Nat} {v : Val} {e : Err} (h : s.dropVal n v = .error e) : ¬ Odd e := by
  induction n, v using Val.boundRec generalizing s with
  | uninit | int | ref => simp [State.dropVal] at h
  | zero b => simp only [State.dropVal, Except.error.injEq] at h; subst h; simp [Odd]
  | box n b ih =>
    simp only [State.dropVal, bind_err] at h
    rcases h with h | ⟨w, _, h | ⟨_, _, h⟩⟩
    · exact read_odd h
    · exact ih w h
    · exact free_odd h
  | pair n v w ih₁ ih₂ =>
    simp only [State.dropVal, bind_err] at h
    rcases h with h | ⟨_, _, h⟩
    · exact ih₁ h
    · exact ih₂ h
  | left n v ih | right n v ih => simp only [State.dropVal] at h; exact ih h

/-- The enums in the places that count are in the variants that are known. -/
def Open (P : System) (n : Node) (s : State) : Prop := ∀ {x σ π a v}, (P.sure (start n)).known ⟨x, σ :: π⟩ → Rel P n x π →
  At s x π a → s.val a = some v → v = .uninit ∨ v.part σ ≠ none

/-- Moving values away does not change this. -/
theorem Open.keep {n : Node} {s s' : State} (h : Open P n s) (old : ∀ {x π a}, At s' x π a → At s x π a)
    (val : ∀ {x π a}, At s' x π a → Alike (s'.val a) (s.val a) ∨ ∃ ρ b, a = b.sub ρ ∧ s'.val b = some .uninit) :
    Open P n s' := fun {x σ π a v} hk hr ha hv => by
  rcases val ha with al | ⟨ρ, b, rfl, hu⟩
  · cases hv₀ : s.val a with
    | none => rw [hv, hv₀] at al; cases (Alike.none_iff al).2 rfl
    | some w =>
      rw [hv, hv₀] at al
      rcases h hk hr (old ha) hv₀ with rfl | hp
      · exact .inl (Option.some.inj ((Alike.uninit_iff al).2 rfl))
      · exact .inr fun h' => hp ((Alike.part al σ).1 h')
  · rcases State.empty_sub (.inr hu) ρ with h | h <;> rw [hv] at h <;> cases h
    exact .inl rfl

/-- A value has the parts that its type has, except for the other variants of an enum. -/
theorem Fits.steps {S : Block → Ty} {m : Block} {v : Val} {t u : Ty} {σ : Proj} (h : Fits S m v t) (hu : t.proj σ = some u) :
    v = .uninit ∨ σ = .deref ∧ ((∃ b, v = .box b) ∨ ∃ a, v = .ref a) ∨ (σ = .fst ∨ σ = .snd) ∧ (∃ w w', v = .pair w w') ∨
      (σ = .left ∨ σ = .right) ∧ ((∃ w, v = .left w) ∨ ∃ w, v = .right w) := by
  cases v with
  | uninit => exact .inl rfl
  | int n => cases show t = .int from h; cases σ <;> cases hu
  | box b => obtain ⟨_, rfl⟩ := h; cases σ <;> cases hu; exact .inr (.inl ⟨rfl, .inl ⟨b, rfl⟩⟩)
  | ref a => obtain ⟨_, _, _, _, rfl⟩ := h; cases σ <;> cases hu; exact .inr (.inl ⟨rfl, .inr ⟨a, rfl⟩⟩)
  | pair v w =>
    obtain ⟨_, _, e, _⟩ := h
    cases σ with
    | deref => cases t <;> simp [Ty.proj, Ty.unfold] at hu e
    | fst => exact .inr (.inr (.inl ⟨.inl rfl, v, w, rfl⟩))
    | snd => exact .inr (.inr (.inl ⟨.inr rfl, v, w, rfl⟩))
    | left | right => simp [Ty.proj, e] at hu
  | left v =>
    obtain ⟨_, _, e, _⟩ := h
    cases σ with
    | deref => cases t <;> simp [Ty.proj, Ty.unfold] at hu e
    | fst | snd => simp [Ty.proj, e] at hu
    | left => exact .inr (.inr (.inr ⟨.inl rfl, .inl ⟨v, rfl⟩⟩))
    | right => exact .inr (.inr (.inr ⟨.inr rfl, .inl ⟨v, rfl⟩⟩))
  | right v =>
    obtain ⟨_, _, e, _⟩ := h
    cases σ with
    | deref => cases t <;> simp [Ty.proj, Ty.unfold] at hu e
    | fst | snd => simp [Ty.proj, e] at hu
    | left => exact .inr (.inr (.inr ⟨.inl rfl, .inr ⟨v, rfl⟩⟩))
    | right => exact .inr (.inr (.inr ⟨.inr rfl, .inr ⟨v, rfl⟩⟩))

variable {n : Node} {S : Block → Ty}

/-- The address of a place that has a type. -/
theorem addr_odd (typed : Typed P S s) {x : Var} {π : List Proj} {T : Ty} (hT : (P.ty x).at π = some T) {e : Err}
    (h : s.addr P x π = .error e) : e ≠ .invalid ∧ (Open P n s → (P.sure (start n)).Way ⟨x, π⟩ → Rel P n x π → e ≠ .variant) := by
  induction π generalizing T with
  | nil =>
    simp only [State.addr] at h
    split at h <;> cases h
    simp
  | cons σ π ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at hT
    obtain ⟨t, ht, hT⟩ := hT
    simp only [State.addr, bind_err] at h
    rcases h with h | ⟨a, ha, h | ⟨v, hv, h⟩⟩
    · have ⟨h₁, h₂⟩ := ih ht h
      exact ⟨h₁, fun o w r => h₂ o (fun _ _ hs => w _ _ (hs.trans (List.suffix_cons σ π))) (Rel.prefix (μ := [σ]) r)⟩
    · have := read_odd h
      exact ⟨fun h => this (.inr h), fun _ _ _ h => this (.inl h)⟩
    · have ha := addr_ok ha
      have hv := read_ok.1 hv
      obtain ⟨u, hu, fits⟩ := (typed.val hv).2
      cases (ha.shape typed ht).symm.trans hu
      have := fits.steps (σ := σ) (u := T.erase) (by rw [Ty.proj_erase, hT]; rfl)
      have miss : ¬ Odd (Place.missing P ⟨x, π⟩) := missing_odd
      rcases this with rfl | ⟨rfl, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩ | ⟨rfl | rfl, w, w', rfl⟩ | ⟨rfl | rfl, ⟨w, rfl⟩ | ⟨w, rfl⟩⟩ <;>
        simp only [reduceCtorEq, Except.error.injEq] at h
      · subst h; exact ⟨fun h => miss (.inr h), fun _ _ _ h => miss (.inl h)⟩
      · subst h
        refine ⟨by simp, fun o w r => ?_⟩
        have := o (w _ _ (List.suffix_refl _) (.inl rfl)) (Rel.prefix (μ := [.left]) r) ha hv
        simp [Val.part] at this
      · subst h
        refine ⟨by simp, fun o w r => ?_⟩
        have := o (w _ _ (List.suffix_refl _) (.inr rfl)) (Rel.prefix (μ := [.right]) r) ha hv
        simp [Val.part] at this

variable (op : Open P n s)
include op

theorem addr_sure (typed : Typed P S s) {p : Place} {T : Ty} (hT : p.ty P = some T) (way : (P.sure (start n)).Way p)
    (rel : Rel P n p.var p.path) {e : Err} (h : s.addr P p.var p.path = .error e) : ¬ Odd e := by
  have ⟨h₁, h₂⟩ := addr_odd (n := n) typed hT h
  rintro (h | h)
  · exact h₂ op way rel h
  · exact h₁ h

theorem load_sure (typed : Typed P S s) {p : Place} {T : Ty} (hT : p.ty P = some T) (way : (P.sure (start n)).Way p)
    (rel : Rel P n p.var p.path) {e : Err} (h : s.load P p = .error e) : ¬ Odd e := by
  simp only [State.load, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
  rcases h with h | ⟨a, _, h | ⟨v, _, h⟩⟩
  · exact addr_sure op typed hT way rel h
  · exact read_odd h
  · exact check_odd missing_odd h

theorem operand_sure (typed : Typed P S s) {o : Operand} {T : Ty} (hT : o.ty P = some T)
    (way : ∀ p ∈ o.places, (P.sure (start n)).Way p) (rel : ∀ p ∈ o.places, Rel P n p.var p.path) {e : Err}
    (h : s.operand P o = .error e) : ¬ Odd e := by
  cases o with
  | const => cases h
  | copy p =>
    simp only [State.operand, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
    exact load_sure op typed (Operand.ty_place hT rfl).1 (way p (.head _)) (rel p (.head _)) h
  | move p =>
    simp only [State.operand, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
    rcases h with h | ⟨_, _, h⟩
    · exact load_sure op typed (Operand.ty_place hT rfl).1 (way p (.head _)) (rel p (.head _)) h
    · exact write_odd h

theorem expr_sure (typed : Typed P S s) {a : Expr} {T : Ty} (hT : a.ty P = some T)
    (way : ∀ p ∈ a.places, (P.sure (start n)).Way p) (rel : ∀ p ∈ a.places, Rel P n p.var p.path) {e : Err}
    (h : s.expr P a = .error e) : ¬ Odd e := by
  induction a generalizing T s with
  | op o => exact operand_sure op typed hT way rel h
  | pair a b iha ihb =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, U, hU, rfl⟩ := hT
    simp only [State.expr, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
    rcases h with h | ⟨⟨v, s₁⟩, hv, h⟩
    · exact iha op typed hT (fun p hp => way p (List.mem_append_left _ hp)) (fun p hp => rel p (List.mem_append_left _ hp)) h
    · have M := (expr_ok hT typed hv).moved
      exact ihb (op.keep M.at fun {x π a} _ => (M.val a).imp_right fun ⟨_, ρ, b, _, _, e, hu⟩ => ⟨ρ, b, e, hu⟩) (M.typed typed) hU
        (fun p hp => way p (List.mem_append_right _ hp)) (fun p hp => rel p (List.mem_append_right _ hp)) h
  | left a t ih | right t a ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.expr, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
    exact ih op typed hT way rel h

omit op in
theorem Ty.unfold_hasVariants {t : Ty} {n : Int} {ns : List Int} (h : t.hasVariants (n :: ns) = true) :
    t.unfold.hasVariants (n :: ns) = true := by
  cases ns with
  | nil => cases t.unfold <;> rfl
  | cons m ns => cases t <;> first | exact h | simp [Ty.hasVariants] at h

omit op in
theorem tag_sure (typed : Typed P S s) {values : List Int} : ∀ {p : Place} {T : Ty}, p.ty P = some T →
    T.unfold.hasVariants values = true → (∀ {e}, s.addr P p.var p.path = .error e → ¬ Odd e) → ∀ {e},
    s.tag P p values = .error e → ¬ Odd e := by
  induction values with
  | nil => intro p T _ hv; cases h : T.unfold <;> rw [h] at hv <;> cases hv
  | cons z zs ih =>
    intro p T hT hv ha e h
    cases zs with
    | nil => cases h
    | cons z' zs =>
      obtain ⟨t, u, hu, hv⟩ : ∃ t u, T.unfold = .sum t u ∧ u.hasVariants (z' :: zs) = true := by
        cases h : T.unfold <;> rw [h] at hv <;> first | exact ⟨_, _, rfl, hv⟩ | cases hv
      have hu : (P.ty p.var).at (.right :: p.path) = some u := by
        have hT : (P.ty p.var).at p.path = some T := hT
        simp [Ty.at, hT, Ty.proj, hu]
      simp only [State.tag, bind_err] at h
      rcases h with h | ⟨a, hok, h | ⟨v, hr, h⟩⟩
      · exact ha h
      · exact read_odd h
      · have fits := (typed.val (read_ok.1 hr)).2
        obtain ⟨w, hw, fits⟩ := fits
        cases ((addr_ok hok).shape typed hT).symm.trans hw
        have := fits.steps (σ := .right) (u := u.erase) (by
          have hT : (P.ty p.var).at p.path = some T := hT
          rw [Ty.proj_erase]; simp only [Ty.at, hT, Option.bind_some] at hu; rw [hu]; rfl)
        rcases this with rfl | ⟨h', _⟩ | ⟨h' | h', _⟩ | ⟨_, ⟨w, rfl⟩ | ⟨w, rfl⟩⟩ <;> first | cases h' | skip
        · simp only [Except.error.injEq] at h; exact h ▸ missing_odd
        · cases h
        · refine ih (p := ⟨p.var, .right :: p.path⟩) hu (Ty.unfold_hasVariants hv) (fun h => ?_) h
          simp only [State.addr, bind_err, hok, hr, reduceCtorEq, Except.ok.injEq, false_or, exists_eq_left'] at h

theorem rvalue_sure (typed : Typed P S s) {r : Rvalue} {T : Ty} (hT : r.ty P = some T)
    (way : ∀ p ∈ r.places, (P.sure (start n)).Way p) (rel : ∀ p ∈ r.places, Rel P n p.var p.path) {e : Err}
    (h : s.rvalue P r = .error e) : ¬ Odd e := by
  cases r with
  | make a =>
    rcases Rvalue.make_ty hT with hT | ⟨p, rfl, _, _, ht⟩
    · exact expr_sure op typed hT way rel h
    · simp only [State.rvalue, State.expr, State.operand, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
      rcases h with h | ⟨_, _, h⟩
      · exact load_sure op typed ht (way p (.head _)) (rel p (.head _)) h
      · exact write_odd h
  | input => cases h
  | ref r w p =>
    obtain ⟨u, hu, _⟩ := Rvalue.ref_type hT
    simp only [State.rvalue, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
    exact load_sure op typed hu (way p (.head _)) (rel p (.head _)) h
  | tag p values =>
    simp only [Rvalue.ty] at hT
    split at hT
    · next hv =>
      obtain ⟨u, hu, hv⟩ := (Option.any_eq_true ..).1 hv
      simp only [State.rvalue, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
      exact tag_sure typed hu hv (addr_sure op typed hu (way p (.head _)) (rel p (.head _))) h
    · cases hT
  | box o =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.rvalue, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
    exact operand_sure op typed hT way rel h
  | compute a two =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T', hT, _⟩ := hT
    simp only [State.rvalue, bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
    exact expr_sure op typed hT way rel h

end errors

/-- **A step for which enough is sure** does not look into the wrong variant, and it is not ill formed. -/
theorem step_sure {P : System} {n : Node} {s : State} {S : Block → Ty} (H : Laws P n) (h : Inv P n s S) {c : Instr}
    (hi : P.code n = some c) (enough : (P.sure (start n)).Enough c) {e : Err} (he : step P ⟨n, s⟩ = .error e) : ¬ Odd e := by
  have wt := H.typed hi
  have typed := h.typed
  have op : Open P n s := h.sure.known
  have rel : ∀ {p}, p ∈ c.places → Rel P n p.var p.path := fun hp => rel_used H hi hp (.inl ⟨[], rfl⟩)
  -- a whole variable counts anyway
  have dest : ∀ {p : Place}, (p.path ≠ [] → p ∈ c.places) → Rel P n p.var p.path := fun {p} hp => by
    by_cases h' : p.path = []
    · rw [h']; exact .inr rfl
    · exact rel (hp h')
  simp only [step, hi] at he
  cases c with
  | assign d r m =>
    simp only [Instr.wellTyped, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at wt
    obtain ⟨⟨⟨⟨_, _, tyD⟩, _⟩, wt⟩, _⟩ := wt
    rw [tyD, Option.map_some, Option.map_eq_some_iff] at wt
    obtain ⟨T, hT, _⟩ := wt
    simp only [bind_err, reduceCtorEq, and_false, exists_false, or_false] at he
    have relD := dest (p := d) fun hp => by simp [Instr.places, hp]
    rcases he with he | ⟨⟨v, s₁⟩, hr, he | ⟨a, _, he⟩⟩
    · exact rvalue_sure op typed hT enough.1 (fun p hp => rel (List.mem_append_left _ hp)) he
    · obtain ⟨S', E⟩ := rvalue_eval typed hT hr
      exact addr_sure (op.keep (E.old typed) fun ha => (E.val _ ((E.old typed ha).typed typed).1).imp_right
        fun ⟨_, ρ, b, _, _, e, hu⟩ => ⟨ρ, b, e, hu⟩) E.typed tyD enough.2 relD he
    · exact write_odd he
  | drop p m =>
    simp only [Instr.wellTyped, Bool.and_eq_true, Option.isSome_iff_exists] at wt
    obtain ⟨⟨_, _, tyP⟩, _⟩ := wt
    have relP := dest (p := p) fun hp => by simp [Instr.places, hp]
    have drops : ∀ {a} v, (do
        let s ← s.dropVal s.next v
        let s ← s.write a .uninit
        .ok (some ⟨m, s⟩) : Except Err (Option Config)) = .error e → ¬ Odd e := fun v h => by
      simp only [bind_err, reduceCtorEq, and_false, exists_false, or_false] at h
      rcases h with h | ⟨_, _, h⟩
      · exact dropVal_odd h
      · exact write_odd h
    simp only [bind_err] at he
    rcases he with he | ⟨a, _, he | ⟨v, _, he⟩⟩
    · exact addr_sure op typed tyP enough relP he
    · exact read_odd he
    · split at he
      · exact drops v he
      · rcases bind_err.1 he with he | ⟨_, _, he⟩
        · exact check_odd (by simp [Odd]) he
        · exact drops v he
  | storageLive x m =>
    have free : s.env x = none := h.sure.free enough
    simp only [free, reduceCtorEq] at he
  | storageDead x m =>
    simp only at he
    split at he
    · cases he
    · simp only [bind_err, reduceCtorEq, and_false, exists_false, or_false] at he; exact free_odd he
  | switch o cs b =>
    have hT : o.ty P = some .int := by simpa [Instr.wellTyped] using wt
    simp only [bind_err] at he
    rcases he with he | ⟨⟨v, s₁⟩, hr, he⟩
    · exact operand_sure op typed hT enough (fun p hp => rel hp) he
    · -- the value is a number
      obtain ⟨S', E⟩ := rvalue_eval (e := .make (.op o)) typed (Rvalue.ty_make hT) hr
      have fits := E.fits
      cases v with
      | int z => cases he
      | uninit => exact (E.complete (κ := []) rfl).elim
      | box b => cases fits.2
      | ref a => obtain ⟨_, _, _, _, h⟩ := fits; cases h
      | pair v w => obtain ⟨_, _, h, _⟩ := fits; cases h
      | left v | right v => obtain ⟨_, _, h, _⟩ := fits; cases h
  | test p a b =>
    simp only [Instr.wellTyped, Bool.and_eq_true, Option.isSome_iff_exists] at wt
    obtain ⟨_, _, tyP⟩ := wt
    simp only [bind_err, reduceCtorEq, and_false, exists_false, or_false] at he
    unfold State.holds at he
    split at he
    · simp only [bind_err, reduceCtorEq, and_false, exists_false, or_false] at he; exact read_odd he
    · cases he
    · cases he
    · next h₁ h₂ h' =>
      cases he
      rintro (rfl | rfl)
      · exact h₂ rfl
      · exact (addr_odd (n := n) typed tyP h').1 rfl
  | unreachable => exact enough.elim
  | goto | call | ret | resume => cases he

end Safety
