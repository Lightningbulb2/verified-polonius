/-
# What the parts of an instruction do to memory
-/
import Safety.Source

namespace Safety

variable {P : System}

theorem bind_ok {α β : Type} {x : Except Err α} {f : α → Except Err β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem bind_err {α β : Type} {x : Except Err α} {f : α → Except Err β} {e : Err} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [bind, Except.bind]

theorem read_ok {s : State} {a : Addr} {v : Val} : s.read a = .ok v ↔ s.val a = some v := by
  unfold State.read State.val
  cases s.mem a.block with
  | none => simp
  | some w => simp only [Option.bind_some]; cases w.at a.path <;> simp

theorem read_err {s : State} {a : Addr} {e : Err} (h : s.read a = .error e) : s.val a = none := by
  cases hv : s.val a with
  | none => rfl
  | some v => rw [read_ok.2 hv] at h; cases h

theorem write_there {s : State} {a : Addr} (h : s.val a ≠ none) (w : Val) : s.write a w = .ok (s.put a w) := by
  unfold State.val at h
  unfold State.write State.put
  cases hv : s.mem a.block with
  | none => simp [hv] at h
  | some v =>
    simp only [hv, Option.bind_some] at h
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h
    simp only [hu, Except.ok.injEq, State.mk.injEq, true_and, and_true]
    funext b
    split
    · next hb => rw [hb, hv]; rfl
    · rfl

theorem write_ok {s s' : State} {a : Addr} {w : Val} (h : s.write a w = .ok s') : s.val a ≠ none ∧ s' = s.put a w := by
  have hv : s.val a ≠ none := fun hv => by
    unfold State.val at hv
    unfold State.write at h
    cases hm : s.mem a.block with
    | none => simp [hm] at h
    | some v => simp only [hm, Option.bind_some] at h hv; simp [hv] at h
  rw [write_there hv, Except.ok.injEq] at h
  exact ⟨hv, h.symm⟩

theorem free_there {s : State} {b : Block} (h : s.mem b ≠ none) :
    s.free b = .ok { s with mem := fun b' => if b' = b then none else s.mem b' } := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  simp [State.free, hw]

/-! ## Places -/

theorem addr_ok {s : State} {x : Var} {π : List Proj} {a : Addr} (h : s.addr P x π = .ok a) : At s x π a := by
  induction π generalizing a with
  | nil =>
    simp only [State.addr] at h
    split at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    next b hb => exact ⟨b, hb, h⟩
  | cons σ π ih =>
    simp only [State.addr, bind_ok, read_ok] at h
    obtain ⟨b, hb, v, hv, h⟩ := h
    refine At.cons.2 ⟨b, ih hb, ?_⟩
    have part : v.part σ ≠ none → Step s σ b ⟨b.block, σ :: b.path⟩ := fun h => .part (by
      rw [State.val_sub, hv]; simpa [Val.at] using h)
    split at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h <;> subst h
    · exact .ptr hv rfl
    · exact .ptr hv rfl
    · exact part (by simp [Val.part])
    · exact part (by simp [Val.part])
    · exact part (by simp [Val.part])
    · exact part (by simp [Val.part])

/-- The errors that the theorem excludes. -/
def Bad (e : Err) : Prop := e = .freed ∨ e = .gone ∨ e = .loop

theorem missing_bad {p : Place} (h : Bad (p.missing P)) : p.owned P = false := by
  unfold Place.missing at h; split at h <;> simp_all [Bad]

/-- Every address on the way to the place can be used. -/
def Good (P : System) (s : State) (p : Place) : Prop :=
  ∀ π a, π <:+ p.path → π.length < p.path.length → At s p.var π a → Fine P s p.var π a

theorem Good.addr {s : State} {p : Place} (h : Good P s p) {e : Err} (he : Bad e) :
    s.addr P p.var p.path ≠ .error e := by
  obtain ⟨x, π⟩ := p
  induction π with
  | nil =>
    simp only [State.addr]
    split <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true, Except.error.injEq]
    rintro rfl; simp [Bad] at he
  | cons σ π ih =>
    simp only [State.addr, ne_eq, bind_err, not_or, not_exists, not_and]
    have h' : Good P s ⟨x, π⟩ := fun ρ a hρ hl ha =>
      h ρ a (hρ.trans (List.suffix_cons σ π)) (by simp only [List.length_cons] at hl ⊢; omega) ha
    refine ⟨ih h', fun a ha => ?_⟩
    have f := h π a (List.suffix_cons σ π) (by simp) (addr_ok ha)
    refine ⟨fun h' => f.1 (read_err h'), fun v hv h' => ?_⟩
    split at h' <;> simp only [reduceCtorEq, Except.error.injEq] at h'
    · next hu => exact f.2 (missing_bad (p := ⟨x, π⟩) (h' ▸ he)) (read_ok.1 hv)
    · subst h'; simp [Bad] at he
    · subst h'; simp [Bad] at he
    · subst h'; simp [Bad] at he

/-! ## What belongs to a value -/

/-- For proofs about functions that go through a value, and through at most `n` boxes one after the other. -/
theorem Val.boundRec {motive : Nat → Val → Prop} (uninit : ∀ n, motive n .uninit) (int : ∀ n i, motive n (.int i))
    (ref : ∀ n a, motive n (.ref a)) (zero : ∀ b, motive 0 (.box b))
    (box : ∀ n b, (∀ w, motive n w) → motive (n + 1) (.box b))
    (pair : ∀ n v w, motive n v → motive n w → motive n (.pair v w)) (left : ∀ n v, motive n v → motive n (.left v))
    (right : ∀ n v, motive n v → motive n (.right v)) (n : Nat) (v : Val) : motive n v := by
  induction n generalizing v with
  | zero =>
    induction v with
    | uninit => exact uninit _
    | int => exact int _ _
    | box => exact zero _
    | ref => exact ref _ _
    | pair _ _ h₁ h₂ => exact pair _ _ _ h₁ h₂
    | left _ h => exact left _ _ h
    | right _ h => exact right _ _ h
  | succ n ih =>
    induction v with
    | uninit => exact uninit _
    | int => exact int _ _
    | box => exact box _ _ ih
    | ref => exact ref _ _
    | pair _ _ h₁ h₂ => exact pair _ _ _ h₁ h₂
    | left _ h => exact left _ _ h
    | right _ h => exact right _ _ h

/-- The path from `a` to an address goes through boxes, but through no reference. So what is there belongs to the value
at `a`. -/
def Own (s : State) (a : Addr) : List Proj → Addr → Prop
  | [], b => a = b
  | σ :: π, c => ∃ b, Own s a π b ∧ Step s σ b c ∧ ∀ a', s.val b ≠ some (.ref a')

theorem Own.walk {s : State} {a b : Addr} {κ : List Proj} (h : Own s a κ b) : Walk s a κ b := by
  induction κ generalizing b with
  | nil => exact h
  | cons σ κ ih => obtain ⟨c, h, hs, _⟩ := h; exact ⟨c, ih h, hs⟩

/-- This is what `Ty.owned` says about the type. -/
theorem own_iff {S : Block → Ty} {s : State} (ht : Typed P S s) {a b : Addr} {t : Ty}
    (hS : (S a.block).at a.path = some t.erase) {κ : List Proj} (hw : Walk s a κ b) :
    t.owned κ = true ↔ Own s a κ b := by
  induction κ generalizing b with
  | nil => simpa [Ty.owned, Own] using hw
  | cons σ κ ih =>
    obtain ⟨c, hc, hs⟩ := hw
    have ih := ih hc
    obtain ⟨u, hu, hSc⟩ := hc.typed ht hS
    rw [Ty.at_erase, Option.map_eq_some_iff] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    simp only [Ty.owned, hu, Bool.and_eq_true]
    constructor
    · rintro ⟨h, hr⟩
      refine ⟨c, ih.1 h, hs, fun a' hv => ?_⟩
      obtain ⟨_, hf, _, m, w, _, he⟩ := (ht.val hv).2
      cases hSc.symm.trans hf
      cases u <;> simp_all [Ty.erase]
    · rintro ⟨c', ho, _, hr⟩
      cases ho.walk.det hc
      refine ⟨ih.2 ho, ?_⟩
      split
      · next r m w he =>
        cases he
        cases hs with
        | part hv =>
          obtain ⟨_, h, _⟩ := (Step.part hv).typed ht hSc
          have := State.no_deref hv
          cases σ <;> simp_all [Ty.proj, Ty.erase, Ty.unfold]
        | @ptr _ _ v hv hb =>
          obtain ⟨_, hf, h⟩ := (ht.val hv).2
          cases hSc.symm.trans hf
          cases v <;> simp only [Val.target, reduceCtorEq] at hb
          · cases h.2
          · exact (hr _ hv).elim
      · rfl

/-! ## The bound for the number of boxes -/

/-- What `check` and `dropVal` need of memory. -/
structure Tame (s : State) : Prop where
  below : ∀ {a b}, s.val a = some (.box b) → b < s.next
  acyclic : Acyclic s

theorem Typed.tame {S : Block → Ty} {s : State} (ht : Typed P S s) (hs : Acyclic s) : Tame s where
  below h := by obtain ⟨_, _, h, _⟩ := (ht.val h).2; exact h
  acyclic := hs

/-- At most `n` boxes can follow one after the other from `a`: `l` has the blocks on the way there. They are all different,
as memory does not lead back to itself. -/
def Enough (s : State) (n : Nat) (a : Addr) : Prop :=
  ∃ l : List Block, l.Nodup ∧ s.next ≤ n + l.length ∧ ∀ b ∈ l, b < s.next ∧ ∃ κ, Walk s ⟨b, []⟩ κ a

theorem Enough.all (s : State) (a : Addr) : Enough s s.next a := ⟨[], .nil, Nat.le_refl _, by simp⟩

theorem Enough.step {s : State} {n : Nat} {a b : Addr} {σ : Proj} (h : Enough s n a) (hs : Step s σ a b) : Enough s n b := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  exact ⟨l, h₁, h₂, fun b hb => ⟨(h₃ b hb).1, have ⟨κ, h⟩ := (h₃ b hb).2; ⟨σ :: κ, a, h, hs⟩⟩⟩

/-- Different numbers below `n`: there are at most `n`. -/
theorem nodup_below {n : Nat} {l : List Nat} (h : l.Nodup) (hl : ∀ b ∈ l, b < n) : l.length ≤ n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons b l => exact absurd (hl b (.head _)) (Nat.not_lt_zero _)
  | succ n ih =>
    have := ih (l := l.erase n) (h.erase n) fun b hb => by
      have := (h.mem_erase_iff.1 hb)
      have := hl b this.2
      omega
    rw [List.length_erase] at this
    split at this <;> omega

/-- So the bound is not reached. -/
theorem Enough.box {s : State} (hs : Tame s) {n : Nat} {a : Addr} {b : Block} (h : Enough s n a)
    (hv : s.val a = some (.box b)) : ∃ n', n = n' + 1 ∧ Enough s n' ⟨b, []⟩ := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  have hb : b ∉ l := fun hb => by
    obtain ⟨κ, hw⟩ := (h₃ b hb).2
    have := hs.acyclic (ρ := .deref :: κ) ⟨a, hw, .ptr hv rfl⟩
    cases this
  have h₄ : ∀ c ∈ b :: l, c < s.next := fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hs.below hv
    · exact (h₃ c hc).1
  have h₅ : (b :: l).Nodup := List.nodup_cons.2 ⟨hb, h₁⟩
  have h₆ := nodup_below h₅ h₄
  rw [List.length_cons] at h₆
  refine ⟨n - 1, by omega, b :: l, h₅, by rw [List.length_cons]; omega, fun c hc => ⟨h₄ c hc, ?_⟩⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨[], rfl⟩
  · obtain ⟨κ, hw⟩ := (h₃ c hc).2
    exact ⟨.deref :: κ, a, hw, .ptr hv rfl⟩

/-! ## Checking a value -/

/-- One step within a checked value. -/
theorem check_part {s : State} {e : Err} {n : Nat} {v w : Val} {σ : Proj} (h : s.check e n v = .ok ())
    (hw : v.part σ = some w) : s.check e n w = .ok () := by
  cases v <;> cases σ <;> simp only [Val.part, reduceCtorEq, Option.some.injEq] at hw <;> subst hw <;>
    simp only [State.check, bind_ok] at h
  · obtain ⟨_, h, _⟩ := h; exact h
  · obtain ⟨_, _, h⟩ := h; exact h
  · exact h
  · exact h

theorem check_value {s : State} {e : Err} {n : Nat} {v : Val} (h : s.check e n v = .ok ()) : v ≠ .uninit := by
  rintro rfl; simp [State.check] at h

theorem check_at {s : State} {e : Err} {n : Nat} {v w : Val} {κ : List Proj} (h : s.check e n v = .ok ())
    (hw : v.at κ = some w) : s.check e n w = .ok () := by
  induction κ generalizing w with
  | nil => simp only [Val.at, Option.some.injEq] at hw; exact hw ▸ h
  | cons σ κ ih =>
    simp only [Val.at, Option.bind_eq_some_iff] at hw
    obtain ⟨v', hv, hw⟩ := hw
    exact check_part (ih hv) hw

/-- If the check succeeds, there are values in all that belongs to the value at `a`. -/
theorem check_ok {s : State} {a : Addr} {n : Nat} {v : Val} {e : Err} (hv : s.val a = some v)
    (h : s.check e n v = .ok ()) {κ : List Proj} {b : Addr} (hb : Own s a κ b) :
    ∃ m w, s.val b = some w ∧ s.check e m w = .ok () := by
  induction κ generalizing b with
  | nil => cases hb; exact ⟨n, v, hv, h⟩
  | cons σ κ ih =>
    obtain ⟨c, hc, hs, hr⟩ := hb
    obtain ⟨m, w, hw, h'⟩ := ih hc
    cases hs with
    | part hs =>
      obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.1 hs
      have h₁ : w.part σ = some w' := by simpa [State.val_sub, hw, Val.at] using hw'
      exact ⟨m, w', hw', check_part h' h₁⟩
    | ptr h₁ h₂ =>
      cases hw.symm.trans h₁
      cases w <;> simp only [Val.target, reduceCtorEq, Option.some.injEq] at h₂ <;> subst h₂
      · cases m <;> simp only [State.check, reduceCtorEq, bind_ok, read_ok] at h'
        next m => obtain ⟨w', hw', h'⟩ := h'; exact ⟨m, w', hw', h'⟩
      · exact (hr _ hw).elim

/-- Everything that belongs to the value at `a` is there. If `e` is one of the errors that the theorem excludes, it
also has values. -/
def Whole (s : State) (e : Err) (a : Addr) : Prop :=
  ∀ κ b, Own s a κ b → s.val b ≠ none ∧ (¬ Bad e ∨ s.val b ≠ some .uninit)

theorem Own.first {s : State} {σ : Proj} {a b c : Addr} {κ : List Proj} (hs : Step s σ a b)
    (ha : ∀ a', s.val a ≠ some (.ref a')) (h : Own s b κ c) : Own s a (κ ++ [σ]) c := by
  induction κ generalizing c with
  | nil => cases h; exact ⟨a, rfl, hs, ha⟩
  | cons τ κ ih => obtain ⟨d, h, h'⟩ := h; exact ⟨d, ih h, h'⟩

theorem Whole.step {s : State} {e : Err} {a b : Addr} (h : Whole s e a) {σ : Proj} (hs : Step s σ a b)
    (ha : ∀ a', s.val a ≠ some (.ref a')) : Whole s e b := fun κ b' hw => h (κ ++ [σ]) b' (hw.first hs ha)

theorem part_val {s : State} {a : Addr} {v w : Val} {σ : Proj} (hv : s.val a = some v) (h : v.part σ = some w) :
    s.val (a.sub [σ]) = some w := by
  rw [State.val_sub, hv]; simpa [Val.at] using h

theorem check_bad {s : State} (hs : Tame s) {a : Addr} {n : Nat} {v : Val} {e₀ e : Err} (hv : s.val a = some v)
    (h : Whole s e₀ a) (hn : Enough s n a) (he : Bad e) : s.check e₀ n v ≠ .error e := by
  induction n, v using Val.boundRec generalizing a with
  | uninit n =>
    simp only [State.check, ne_eq, Except.error.injEq]
    rintro rfl
    exact (h [] a rfl).2.elim (· he) (· hv)
  | int | ref => simp [State.check]
  | zero b => obtain ⟨_, h, _⟩ := hn.box hs hv; cases h
  | box n b ih =>
    obtain ⟨_, ⟨rfl⟩, hn⟩ := hn.box hs hv
    have h' := h.step (.ptr hv rfl) (by simp [hv])
    simp only [State.check, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨fun h₀ => (h' [] _ rfl).1 (read_err h₀), fun w hw => ih w (read_ok.1 hw) h' hn⟩
  | pair n v w ih₁ ih₂ =>
    have h₁ := part_val (σ := .fst) hv rfl
    have h₂ := part_val (σ := .snd) hv rfl
    have s₁ : Step s .fst a _ := .part (by simp [h₁])
    have s₂ : Step s .snd a _ := .part (by simp [h₂])
    simp only [State.check, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨ih₁ h₁ (h.step s₁ (by simp [hv])) (hn.step s₁), fun _ _ => ih₂ h₂ (h.step s₂ (by simp [hv])) (hn.step s₂)⟩
  | left n v ih =>
    have h₁ := part_val (σ := .left) hv rfl
    have s₁ : Step s .left a _ := .part (by simp [h₁])
    simp only [State.check]; exact ih h₁ (h.step s₁ (by simp [hv])) (hn.step s₁)
  | right n v ih =>
    have h₁ := part_val (σ := .right) hv rfl
    have s₁ : Step s .right a _ := .part (by simp [h₁])
    simp only [State.check]; exact ih h₁ (h.step s₁ (by simp [hv])) (hn.step s₁)

/-! ## Moves -/

/-- `s'` is `s` after the values of some places, those in `M`, were moved away. -/
structure Moved (P : System) (M : Place → Prop) (s s' : State) : Prop where
  env : s'.env = s.env
  next : s'.next = s.next
  typed : ∀ {S}, Typed P S s → Typed P S s'
  val : ∀ a, Alike (s'.val a) (s.val a) ∨
    ∃ p ρ b, M p ∧ At s p.var p.path b ∧ a = b.sub ρ ∧ s'.val b = some .uninit

namespace Moved
variable {M : Place → Prop} {s s' : State}

theorem refl (M : Place → Prop) (s : State) : Moved P M s s := ⟨rfl, rfl, id, fun _ => .inl (.refl _)⟩

theorem alike (h : Moved P M s s') {a : Addr} (ha : ¬ s'.empty a) : Alike (s'.val a) (s.val a) :=
  (h.val a).resolve_right fun ⟨_, ρ, _, _, _, e, hu⟩ => ha (e ▸ State.empty_sub (.inr hu) ρ)

theorem empty (h : Moved P M s s') {a : Addr} (ha : s.empty a) : s'.empty a :=
  Classical.byContradiction fun h' => h' ((h.alike h').empty.2 ha)

theorem step (h : Moved P M s s') {σ : Proj} {a b : Addr} (hs : Step s' σ a b) : Step s σ a b :=
  hs.alike (h.alike hs.not_empty).symm

theorem «at» (h : Moved P M s s') {x : Var} {π : List Proj} {a : Addr} (ha : At s' x π a) : At s x π a :=
  ha.mono (fun h' => by rwa [h.env] at h') h.step

theorem trans {M₁ M₂ : Place → Prop} {s₁ s₂ : State} (h₁ : Moved P M₁ s s₁) (h₂ : Moved P M₂ s₁ s₂)
    (m₁ : ∀ p, M₁ p → M p) (m₂ : ∀ p, M₂ p → M p) : Moved P M s s₂ where
  env := h₂.env.trans h₁.env
  next := h₂.next.trans h₁.next
  typed h := h₂.typed (h₁.typed h)
  val a := by
    rcases h₂.val a with h | ⟨p, ρ, b, hp, hb, rfl, hu⟩
    · rcases h₁.val a with h' | ⟨p, ρ, b, hp, hb, rfl, hu⟩
      · exact .inl (h.trans h')
      · rcases h₂.val b with h' | ⟨p', ρ', b', hp', hb', rfl, hu'⟩
        · exact .inr ⟨p, ρ, b, m₁ p hp, hb, rfl, h'.uninit_iff.2 hu⟩
        · exact .inr ⟨p', ρ ++ ρ', b', m₂ p' hp', h₁.at hb', Addr.sub_sub .., hu'⟩
    · exact .inr ⟨p, ρ, b, m₂ p hp, h₁.at hb, rfl, hu⟩

theorem mono {M' : Place → Prop} (h : Moved P M s s') (hm : ∀ p, M p → M' p) : Moved P M' s s' :=
  ⟨h.env, h.next, h.typed, fun a => (h.val a).imp_right fun ⟨p, ρ, b, hp, h⟩ => ⟨p, ρ, b, hm p hp, h⟩⟩

/-- Moving one value away. -/
theorem put {p : Place} {a : Addr} (ha : At s p.var p.path a) (hv : s.val a ≠ none) :
    Moved P (· = p) s (s.put a .uninit) where
  env := rfl
  next := rfl
  typed ht := by
    obtain ⟨_, t, _, hS⟩ := ha.typed ht
    exact ht.put hS trivial
  val b := by
    by_cases h : ∃ ρ, b = a.sub ρ
    · obtain ⟨ρ, rfl⟩ := h
      exact .inr ⟨p, ρ, a, rfl, ha, rfl, State.put_val hv _⟩
    · exact .inl (s.put_alike (fun ρ hρ => h ⟨ρ, hρ⟩) _)

/-- If all that belongs to a value is there after some moves, then it was before, and in the same place. -/
theorem full (h : Moved P M s s') {a : Addr} {t : Ty}
    (f : ∀ {κ b}, Walk s' a κ b → t.owned κ = true → ¬ s'.empty b) {κ : List Proj} {b : Addr} (hw : Walk s a κ b)
    (ho : t.owned κ = true) : Walk s' a κ b ∧ ¬ s.empty b := by
  have hw' : Walk s' a κ b := by
    induction κ generalizing b with
    | nil => exact hw
    | cons σ κ ih =>
      obtain ⟨c, hc, hs⟩ := hw
      have ho := Ty.owned_prefix (ρ := [σ]) ho
      have hc' := ih hc ho
      exact ⟨c, hc', hs.alike (h.alike (f hc' ho))⟩
  exact ⟨hw', fun h' => f hw' ho (h.empty h')⟩

end Moved

/-! ## Expressions -/

/-- What the place `p` gives: its address and a complete value. -/
theorem load_ok {s : State} {p : Place} {a : Addr} {v : Val} (h : s.load P p = .ok (a, v)) :
    At s p.var p.path a ∧ s.val a = some v ∧ s.check (p.missing P) s.next v = .ok () := by
  simp only [State.load, bind_ok, read_ok, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨a, ha, v, hv, _, hc, rfl, rfl⟩ := h
  exact ⟨addr_ok ha, hv, hc⟩

/-- Evaluating the expression `e` of type `T` in state `s` gave the value `v` and state `s'`. -/
structure Made (P : System) (e : Expr) (T : Ty) (s s' : State) (v : Val) : Prop where
  moved : Moved P (fun p => ∃ π, e.Op π (.move p)) s s'
  emptied : ∀ {π p}, e.Op π (.move p) → ∃ a, At s p.var p.path a ∧ s'.empty a
  complete : ∀ {κ}, v.at κ ≠ some .uninit
  /-- Pointers in the value come from operands. -/
  pointer : ∀ {κ w b}, v.at κ = some w → w.target = some b → ∃ π κ' o p, e.Op π o ∧ o.place = some p ∧
    κ = κ' ++ π ∧ At s p.var (.deref :: κ' ++ p.path) b
  /-- All that belongs to an operand was there. -/
  full : ∀ {π o p t}, e.Op π o → o.place = some p → o.ty P = some t → ∃ a, At s p.var p.path a ∧
    ∀ {κ b}, Walk s a κ b → t.owned κ = true → ¬ s.empty b
  /-- Nothing is moved twice. -/
  alone : ∀ {π₁ π₂ p q}, e.Op π₁ (.move p) → e.Op π₂ (.move q) → π₁ ≠ π₂ → p.overlaps q = false
  fits : ∀ {S}, Typed P S s → Fits S s.next v T.erase

theorem Made.operand {o : Operand} {T : Ty} (hT : ∀ {p : Place}, o.place = some p → (P.ty p.var).at p.path = some T)
    (hn : ∀ {n}, o = .const n → T = .int) {S : Block → Ty} {s s' : State} (typed : Typed P S s) {v : Val}
    (h : s.operand P o = .ok (v, s')) : Made P (.op o) T s s' v := by
  -- the case of a place `p` at address `a`
  have place : ∀ {p : Place} {a : Addr}, o.place = some p → s.load P p = .ok (a, v) →
      Moved P (fun p => ∃ π, (Expr.op o).Op π (.move p)) s s' → (o = .move p → s'.empty a) →
      Made P (.op o) T s s' v := by
    intro p a hp hl moved hm
    obtain ⟨ha, hv, hc⟩ := load_ok hl
    have ht := hT hp
    refine ⟨moved, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro π q hq
      cases hq
      cases hp
      exact ⟨a, ha, hm rfl⟩
    · intro κ hκ
      exact check_value (check_at hc hκ) rfl
    · intro κ w b hw hb
      have hw' : s.val (a.sub κ) = some w := by rw [State.val_sub, hv]; exact hw
      exact ⟨[], κ, o, p, .op, hp, by simp, At.cons.2 ⟨_, ha.sub (by simp [hw']), .ptr hw' hb⟩⟩
    · intro π o' q t hq hq' ht'
      cases hq
      cases hp.symm.trans hq'
      cases ht.symm.trans (Operand.ty_place ht' hp).1
      refine ⟨a, ha, fun hw ho => ?_⟩
      obtain ⟨_, w, hw, h⟩ := check_ok hv hc ((own_iff typed (ha.shape typed ht) hw).1 ho)
      rintro (h' | h') <;> rw [hw] at h'
      · cases h'
      · cases h'; exact check_value h rfl
    · intro π₁ π₂ p q h₁ h₂ hne
      cases h₁; cases h₂; exact absurd rfl hne
    · intro S hS
      obtain ⟨_, u, hu, hf⟩ := hS.val hv
      cases (ha.shape hS ht).symm.trans hu; exact hf
  cases o with
  | const n =>
    simp only [State.operand, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hn rfl
    have only : ∀ {κ w}, (Val.int n).at κ = some w → w = .int n := by
      intro κ
      induction κ with
      | nil => intro w h; simpa [Val.at] using h.symm
      | cons σ κ ih =>
        intro w h
        simp only [Val.at, Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, h⟩ := h
        cases ih hu; simp [Val.part] at h
    refine ⟨.refl _ _, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
    · intro π p h; cases h
    · intro κ h; cases only h
    · intro κ w b h h'; cases only h; cases h'
    · intro π o p t h h'; cases h; cases h'
    · intro π₁ π₂ p q h; cases h
  | copy p =>
    simp only [State.operand, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨a, w⟩, hl, rfl, rfl⟩ := h
    exact place rfl hl (.refl _ _) (by simp)
  | move p =>
    simp only [State.operand, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨a, w⟩, hl, s₁, hw, rfl, rfl⟩ := h
    obtain ⟨hv, rfl⟩ := write_ok hw
    refine place rfl hl ((Moved.refl (· = p) s).trans (.put (load_ok hl).1 hv) ?_ ?_) fun _ => .inr (State.put_val hv _)
    · rintro _ rfl; exact ⟨[], .op⟩
    · rintro _ rfl; exact ⟨[], .op⟩

theorem Made.op {o : Operand} {T : Ty} (hT : o.ty P = some T) {S : Block → Ty} {s s' : State} (typed : Typed P S s) {v : Val}
    (h : s.operand P o = .ok (v, s')) : Made P (.op o) T s s' v :=
  .operand (fun hp => (Operand.ty_place hT hp).1) (by rintro n rfl; simpa [Operand.ty] using hT.symm) typed h

/-- The first step into a value. -/
theorem Val.at_first (v : Val) (κ : List Proj) (σ : Proj) : v.at (κ ++ [σ]) = (v.part σ).bind (·.at κ) := by
  have h₀ : v.at [σ] = v.part σ := by simp [Val.at]
  cases h : v.part σ with
  | some u => rw [Val.at_append κ (h₀.trans h)]; rfl
  | none =>
    cases h' : v.at (κ ++ [σ]) with
    | none => rfl
    | some w =>
      obtain ⟨u, hu⟩ := Val.at_prefix h'
      rw [h₀, h] at hu; cases hu

/-- An enum around a value. -/
theorem Made.wrap {a e : Expr} {T T' : Ty} {s s' : State} {v v' : Val} {σ : Proj} (h : Made P a T s s' v)
    (op : ∀ {π o}, e.Op π o → ∃ π', a.Op π' o ∧ π = π' ++ [σ]) (op' : ∀ {π o}, a.Op π o → e.Op (π ++ [σ]) o)
    (part : ∀ τ, v'.part τ = if τ = σ then some v else none) (hu : v' ≠ .uninit) (ht : v'.target = none)
    (fits : ∀ {S n}, Fits S n v T.erase → Fits S n v' T'.erase) : Made P e T' s s' v' where
  moved := h.moved.mono fun p ⟨π, hp⟩ => ⟨_, op' hp⟩
  emptied hp := by obtain ⟨π, hp, _⟩ := op hp; exact h.emptied hp
  complete {κ} hκ := by
    rcases List.eq_nil_or_concat κ with rfl | ⟨κ, τ, rfl⟩
    · exact hu (by simpa [Val.at] using hκ)
    · rw [List.concat_eq_append, Val.at_first, part] at hκ
      split at hκ
      · exact h.complete hκ
      · cases hκ
  pointer {κ w b} hw hb := by
    rcases List.eq_nil_or_concat κ with rfl | ⟨κ, τ, rfl⟩
    · simp only [Val.at, Option.some.injEq] at hw
      rw [← hw, ht] at hb; cases hb
    · rw [List.concat_eq_append, Val.at_first, part] at hw
      split at hw
      · next hτ =>
        obtain ⟨π, κ', o, p, h₁, h₂, rfl, h₃⟩ := h.pointer hw hb
        exact ⟨_, κ', o, p, op' h₁, h₂, by simp [hτ], h₃⟩
      · cases hw
  full ho hp hT := by obtain ⟨π, ho, _⟩ := op ho; exact h.full ho hp hT
  alone h₁ h₂ hne := by
    obtain ⟨π₁, h₁', rfl⟩ := op h₁
    obtain ⟨π₂, h₂', rfl⟩ := op h₂
    exact h.alone h₁' h₂' fun h => hne (by rw [h])
  fits hS := fits (h.fits hS)

/-- Two parts, evaluated one after the other. What the first one moved away is not there for the second one. -/
theorem Made.pair {a b : Expr} {T U : Ty} (hT : a.ty P = some T) (hU : b.ty P = some U) {s s₁ s₂ : State} {v w : Val}
    (A : Made P a T s s₁ v) (B : Made P b U s₁ s₂ w) : Made P (.pair a b) (.pair T U) s s₂ (.pair v w) := by
  -- places moved in different parts
  have cross : ∀ {π₁ π₂ p q}, a.Op π₁ (.move p) → b.Op π₂ (.move q) → p.overlaps q = false := by
    intro π₁ π₂ p q hp hq
    refine Bool.eq_false_iff.2 fun h => ?_
    obtain ⟨hv, h⟩ := Place.overlaps_iff.1 h
    obtain ⟨a₀, h₀, e₀⟩ := A.emptied hp
    have ⟨t, ht, _⟩ := hq.type hU
    obtain ⟨a₁, h₁, f⟩ := B.full hq rfl ht
    rcases h with ⟨ν, h⟩ | ⟨ν, h⟩
    · rw [← h, ← hv] at h₁
      obtain ⟨a', h', w⟩ := At.append.1 h₁
      cases h₀.det (A.moved.at h')
      rw [(w.stop e₀).2] at f
      exact f (κ := []) rfl rfl e₀
    · have ⟨t', ht', _⟩ := hp.type hT
      have own := (Operand.ty_place ht' (p := p) rfl).2.resolve_right (by simp)
      rw [← h, hv, Ty.owned_append _ (Operand.ty_place ht (p := q) rfl).1, Bool.and_eq_true] at own
      rw [← h, hv] at h₀
      obtain ⟨a', h', w⟩ := At.append.1 h₀
      cases (A.moved.at h₁).det h'
      exact f (A.moved.full f w own.2.2).1 own.2.2 e₀
  refine ⟨A.moved.trans B.moved ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨π, h⟩; exact ⟨_, .fst h⟩
  · rintro p ⟨π, h⟩; exact ⟨_, .snd h⟩
  · intro π p h
    cases h with
    | fst h => obtain ⟨c, hc, h⟩ := A.emptied h; exact ⟨c, hc, B.moved.empty h⟩
    | snd h => obtain ⟨c, hc, h⟩ := B.emptied h; exact ⟨c, A.moved.at hc, h⟩
  · intro κ hκ
    rcases List.eq_nil_or_concat κ with rfl | ⟨κ, τ, rfl⟩
    · simp [Val.at] at hκ
    · rw [List.concat_eq_append, Val.at_first] at hκ
      cases τ <;> simp only [Val.part, Option.bind_some, Option.bind_none, reduceCtorEq] at hκ
      · exact A.complete hκ
      · exact B.complete hκ
  · intro κ u c hu hc
    rcases List.eq_nil_or_concat κ with rfl | ⟨κ, τ, rfl⟩
    · simp only [Val.at, Option.some.injEq] at hu; subst hu; cases hc
    · rw [List.concat_eq_append, Val.at_first] at hu
      cases τ <;> simp only [Val.part, Option.bind_some, Option.bind_none, reduceCtorEq] at hu
      · obtain ⟨π, κ', o, p, h₁, h₂, rfl, h₃⟩ := A.pointer hu hc
        exact ⟨_, κ', o, p, .fst h₁, h₂, by simp, h₃⟩
      · obtain ⟨π, κ', o, p, h₁, h₂, rfl, h₃⟩ := B.pointer hu hc
        exact ⟨_, κ', o, p, .snd h₁, h₂, by simp, A.moved.at h₃⟩
  · intro π o p t h hp ht
    cases h with
    | fst h => exact A.full h hp ht
    | snd h =>
      obtain ⟨c, hc, f⟩ := B.full h hp ht
      exact ⟨c, A.moved.at hc, fun hw ho => (A.moved.full f hw ho).2⟩
  · intro π₁ π₂ p q h₁ h₂ hne
    cases h₁ with
    | fst h₁ => cases h₂ with
      | fst h₂ => exact A.alone h₁ h₂ fun h => hne (by rw [h])
      | snd h₂ => exact cross h₁ h₂
    | snd h₁ => cases h₂ with
      | fst h₂ =>
        refine Bool.eq_false_iff.2 fun h => ?_
        have h' := Place.overlaps_iff.1 h
        have := cross h₂ h₁
        rw [Place.overlaps_iff.2 ⟨h'.1.symm, h'.2.symm⟩] at this; cases this
      | snd h₂ => exact B.alone h₁ h₂ fun h => hne (by rw [h])
  · intro S hS
    exact ⟨_, _, rfl, A.fits hS, by rw [← A.moved.next]; exact B.fits (A.moved.typed hS)⟩

theorem expr_ok {e : Expr} {T : Ty} (hT : e.ty P = some T) {S : Block → Ty} {s s' : State} (typed : Typed P S s) {v : Val}
    (h : s.expr P e = .ok (v, s')) : Made P e T s s' v := by
  induction e generalizing T s s' v with
  | op o => exact .op hT typed h
  | pair a b iha ihb =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, U, hU, rfl⟩ := hT
    simp only [State.expr, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨v, s₁⟩, h₁, ⟨w, s₂⟩, h₂, rfl, rfl⟩ := h
    have A := iha hT typed h₁
    exact .pair hT hU A (ihb hU (A.moved.typed typed) h₂)
  | left a u ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.expr, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨v, s₁⟩, h₁, rfl, rfl⟩ := h
    refine (ih hT typed h₁).wrap (σ := .left) (fun h => ?_) .left (fun τ => ?_) (by simp) rfl fun h => ⟨_, _, rfl, h⟩
    · cases h with | left h => exact ⟨_, h, rfl⟩
    · cases τ <;> rfl
  | right u a ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.expr, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨v, s₁⟩, h₁, rfl, rfl⟩ := h
    refine (ih hT typed h₁).wrap (σ := .right) (fun h => ?_) .right (fun τ => ?_) (by simp) rfl fun h => ⟨_, _, rfl, h⟩
    · cases h with | right h => exact ⟨_, h, rfl⟩
    · cases τ <;> rfl

/-- The same for the right-hand side of an assignment, which may take the value from behind a reference. -/
theorem make_ok {e : Expr} {T : Ty} (hT : (Rvalue.make e).ty P = some T) {S : Block → Ty} {s s' : State}
    (typed : Typed P S s) {v : Val} (h : s.expr P e = .ok (v, s')) : Made P e T s s' v := by
  rcases Rvalue.make_ty hT with hT | ⟨p, rfl, _, _, ht⟩
  · exact expr_ok hT typed h
  · exact .operand (by rintro q ⟨⟩; exact ht) (by simp) typed h

/-- An expression can be evaluated if its operands can, also after some of them were moved away. -/
theorem expr_bad {e : Expr} {T : Ty} (hT : e.ty P = some T) {S : Block → Ty} {M : Place → Prop} {s s₁ : State}
    (typed : Typed P S s) (h : Moved P M s s₁)
    (hM : ∀ {π p}, e.Op π (.move p) → M p) {err : Err}
    (safe : ∀ {π o s₂}, e.Op π o → Moved P M s s₂ → s₂.operand P o ≠ .error err) : s₁.expr P e ≠ .error err := by
  induction e generalizing T s₁ with
  | op o => exact safe .op h
  | pair a b iha ihb =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, U, hU, rfl⟩ := hT
    simp only [State.expr, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨iha hT h (fun h => hM (.fst h)) fun h => safe (.fst h), fun ⟨v, s₂⟩ h₁ => ⟨?_, fun _ _ => by simp⟩⟩
    refine ihb hU (h.trans (expr_ok hT (h.typed typed) h₁).moved (fun _ h => h) ?_) (fun h => hM (.snd h)) fun h => safe (.snd h)
    rintro p ⟨π, h⟩; exact hM (.fst h)
  | left a u ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.expr, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨ih hT h (fun h => hM (.left h)) fun h => safe (.left h), fun _ _ => by simp⟩
  | right u a ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.expr, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨ih hT h (fun h => hM (.right h)) fun h => safe (.right h), fun _ _ => by simp⟩

/-! ## Drops -/

/-- The block `b` belongs to the value `v`. For `n` see `State.check`. -/
def Owns (s : State) : Nat → Val → Block → Prop
  | n + 1, .box b₀, b => b = b₀ ∨ ∃ w, s.mem b₀ = some w ∧ Owns s n w b
  | n, .pair v w, b => Owns s n v b ∨ Owns s n w b
  | n, .left v, b | n, .right v, b => Owns s n v b
  | _, _, _ => False
termination_by n v => (n, v)

/-- What belongs to the value is there, no block belongs to it twice, and the bound `n` is enough. -/
def Tree (s : State) : Nat → Val → Prop
  | 0, .box _ => False
  | n + 1, .box b => ∃ w, s.mem b = some w ∧ Tree s n w ∧ ¬ Owns s n w b
  | n, .pair v w => Tree s n v ∧ Tree s n w ∧ ∀ b, Owns s n v b → ¬ Owns s n w b
  | n, .left v | n, .right v => Tree s n v
  | _, _ => True
termination_by n v => (n, v)

theorem Owns.congr {s s' : State} {n : Nat} {v : Val} (h : ∀ b, Owns s n v b → s'.mem b = s.mem b) (b : Block) :
    Owns s' n v b ↔ Owns s n v b := by
  induction n, v using Val.boundRec with
  | uninit | int | ref | zero => simp only [Owns]
  | box n b₀ ih =>
    simp only [Owns] at h ⊢
    rw [h b₀ (.inl rfl)]
    exact or_congr .rfl (exists_congr fun w => and_congr_right fun hw => ih w fun b hb => h b (.inr ⟨w, hw, hb⟩))
  | pair n v w ih₁ ih₂ =>
    simp only [Owns] at h ⊢
    exact or_congr (ih₁ fun b hb => h b (.inl hb)) (ih₂ fun b hb => h b (.inr hb))
  | left n v ih | right n v ih => simp only [Owns] at h ⊢; exact ih h

theorem Tree.congr {s s' : State} {n : Nat} {v : Val} (h : ∀ b, Owns s n v b → s'.mem b = s.mem b)
    (ht : Tree s n v) : Tree s' n v := by
  induction n, v using Val.boundRec with
  | uninit | int | ref => simp only [Tree]
  | zero b => simp only [Tree] at ht
  | box n b ih =>
    simp only [Tree, Owns] at h ht ⊢
    obtain ⟨w, hw, ht, hb⟩ := ht
    have h' : ∀ b', Owns s n w b' → s'.mem b' = s.mem b' := fun b' hb' => h b' (.inr ⟨w, hw, hb'⟩)
    exact ⟨w, by rw [h b (.inl rfl), hw], ih w h' ht, by rwa [Owns.congr h']⟩
  | pair n v w ih₁ ih₂ =>
    simp only [Tree, Owns] at h ht ⊢
    obtain ⟨h₁, h₂, h₃⟩ := ht
    have hl := fun b hb => h b (.inl hb)
    have hr := fun b hb => h b (.inr hb)
    exact ⟨ih₁ hl h₁, ih₂ hr h₂, fun b => by rw [Owns.congr hl, Owns.congr hr]; exact h₃ b⟩
  | left n v ih | right n v ih => simp only [Tree, Owns] at h ht ⊢; exact ih h ht

/-- A drop frees the blocks that belong to the value, and changes nothing else. -/
theorem dropVal_spec {s : State} {n : Nat} {v : Val} (ht : Tree s n v) :
    ∃ s', s.dropVal n v = .ok s' ∧ s'.env = s.env ∧ s'.next = s.next ∧
      ∀ b, (Owns s n v b ∧ s'.mem b = none) ∨ (¬ Owns s n v b ∧ s'.mem b = s.mem b) := by
  induction n, v using Val.boundRec generalizing s with
  | uninit | int | ref =>
    exact ⟨s, by simp only [State.dropVal], rfl, rfl, fun b => .inr ⟨by simp only [Owns, not_false_eq_true], rfl⟩⟩
  | zero b => simp only [Tree] at ht
  | box n b ih =>
    simp only [Tree] at ht
    obtain ⟨w, hw, ht, hb⟩ := ht
    obtain ⟨s₁, h₁, he, hn, hm⟩ := ih w ht
    have hb₁ : s₁.mem b ≠ none := by
      rcases hm b with h | h
      · exact absurd h.1 hb
      · simp [h.2, hw]
    refine ⟨{ s₁ with mem := fun b' => if b' = b then none else s₁.mem b' }, ?_, he, hn, fun b' => ?_⟩
    · simp only [State.dropVal, bind_ok, read_ok]
      exact ⟨w, by simp [State.val, hw, Val.at], s₁, h₁, free_there hb₁⟩
    · simp only [Owns]
      by_cases hb' : b' = b
      · exact .inl ⟨.inl hb', by simp [hb']⟩
      · rcases hm b' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact .inl ⟨.inr ⟨w, hw, h₁⟩, by simp [hb', h₂]⟩
        · refine .inr ⟨?_, by simp [hb', h₂]⟩
          rintro (h | ⟨w', hw', h⟩)
          · exact hb' h
          · cases hw.symm.trans hw'; exact h₁ h
  | pair n v w ih₁ ih₂ =>
    simp only [Tree] at ht
    obtain ⟨h₁, h₂, h₃⟩ := ht
    obtain ⟨s₁, d₁, he₁, hn₁, hm₁⟩ := ih₁ h₁
    have hc : ∀ b, Owns s n w b → s₁.mem b = s.mem b := fun b hb =>
      ((hm₁ b).resolve_left fun h => h₃ b h.1 hb).2
    obtain ⟨s₂, d₂, he₂, hn₂, hm₂⟩ := ih₂ (h₂.congr hc)
    refine ⟨s₂, by simp only [State.dropVal, bind_ok]; exact ⟨s₁, d₁, d₂⟩, he₂.trans he₁, hn₂.trans hn₁, fun b => ?_⟩
    have hm₂ := hm₂ b
    rw [Owns.congr hc] at hm₂
    simp only [Owns]
    rcases hm₂ with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl ⟨.inr h, h'⟩
    · rw [h']
      exact (hm₁ b).imp (fun h => ⟨.inl h.1, h.2⟩) fun h₁ => ⟨fun h₂ => h₂.elim h₁.1 h, h₁.2⟩
  | left n v ih | right n v ih => simp only [Tree, State.dropVal, Owns] at ht ⊢; exact ih ht

/-- All that belongs to the value at `a` is there, and no two paths lead to the same address. -/
structure Sole (s : State) (a : Addr) : Prop where
  there : ∀ {κ b}, Own s a κ b → s.val b ≠ none
  once : ∀ {κ₁ κ₂ b}, Own s a κ₁ b → Own s a κ₂ b → κ₁ = κ₂

theorem Sole.step {s : State} {a c : Addr} (h : Sole s a) {σ : Proj} (hs : Step s σ a c)
    (ha : ∀ a', s.val a ≠ some (.ref a')) : Sole s c where
  there hw := h.there (hw.first hs ha)
  once h₁ h₂ := List.append_cancel_right (h.once (h₁.first hs ha) (h₂.first hs ha))

/-- The block `b` belongs to the value at `a`, in terms of paths. -/
def Reach (s : State) (a : Addr) (b : Block) : Prop := ∃ κ, Own s a (.deref :: κ) ⟨b, []⟩

theorem Reach.step {s : State} {a c : Addr} {b : Block} {σ : Proj} (hs : Step s σ a c)
    (ha : ∀ a', s.val a ≠ some (.ref a')) : Reach s c b → Reach s a b :=
  fun ⟨κ, hw⟩ => ⟨κ ++ [σ], hw.first hs ha⟩

theorem tree_of {s : State} (hs : Tame s) {a : Addr} {n : Nat} {v : Val} (hv : s.val a = some v) (h : Sole s a)
    (hn : Enough s n a) : Tree s n v ∧ ∀ b, Owns s n v b → Reach s a b := by
  induction n, v using Val.boundRec generalizing a with
  | uninit | int | ref => exact ⟨by simp only [Tree], fun _ h => by simp only [Owns] at h⟩
  | zero b => obtain ⟨_, h, _⟩ := hn.box hs hv; cases h
  | box n b ih =>
    obtain ⟨_, ⟨rfl⟩, hn⟩ := hn.box hs hv
    have st : Step s .deref a ⟨b, []⟩ := .ptr hv rfl
    have ha : ∀ a', s.val a ≠ some (.ref a') := by simp [hv]
    have h' := h.step st ha
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (h'.there (κ := []) rfl)
    have hm : s.mem b = some w := by
      cases hm : s.mem b with
      | none => simp [State.val, hm] at hw
      | some u => simpa [State.val, hm, Val.at] using hw
    obtain ⟨ht, hO⟩ := ih w hw h' hn
    simp only [Tree, Owns]
    refine ⟨⟨w, hm, ht, fun h => ?_⟩, ?_⟩
    · obtain ⟨κ, hκ⟩ := hO b h
      cases h'.once hκ (κ₂ := []) rfl
    · rintro b' (rfl | ⟨w', hw', h⟩)
      · exact ⟨[], a, rfl, st, ha⟩
      · cases hm.symm.trans hw'
        exact (hO b' h).step st ha
  | pair n v w ih₁ ih₂ =>
    have ha : ∀ a', s.val a ≠ some (.ref a') := by simp [hv]
    have h₁ := part_val (σ := .fst) hv rfl
    have h₂ := part_val (σ := .snd) hv rfl
    have s₁ : Step s .fst a _ := .part (by simp [h₁])
    have s₂ : Step s .snd a _ := .part (by simp [h₂])
    obtain ⟨t₁, o₁⟩ := ih₁ h₁ (h.step s₁ ha) (hn.step s₁)
    obtain ⟨t₂, o₂⟩ := ih₂ h₂ (h.step s₂ ha) (hn.step s₂)
    simp only [Tree, Owns]
    refine ⟨⟨t₁, t₂, fun b h' h'' => ?_⟩, fun b h => h.elim (fun h => (o₁ b h).step s₁ ha) fun h => (o₂ b h).step s₂ ha⟩
    obtain ⟨κ₁, w₁⟩ := o₁ b h'
    obtain ⟨κ₂, w₂⟩ := o₂ b h''
    have := h.once (w₁.first s₁ ha) (w₂.first s₂ ha)
    have := (List.append_inj' this rfl).2
    simp at this
  | left n v ih =>
    have ha : ∀ a', s.val a ≠ some (.ref a') := by simp [hv]
    have h₁ := part_val (σ := .left) hv rfl
    have s₁ : Step s .left a _ := .part (by simp [h₁])
    obtain ⟨t₁, o₁⟩ := ih h₁ (h.step s₁ ha) (hn.step s₁)
    simp only [Tree, Owns]; exact ⟨t₁, fun b h => (o₁ b h).step s₁ ha⟩
  | right n v ih =>
    have ha : ∀ a', s.val a ≠ some (.ref a') := by simp [hv]
    have h₁ := part_val (σ := .right) hv rfl
    have s₁ : Step s .right a _ := .part (by simp [h₁])
    obtain ⟨t₁, o₁⟩ := ih h₁ (h.step s₁ ha) (hn.step s₁)
    simp only [Tree, Owns]; exact ⟨t₁, fun b h => (o₁ b h).step s₁ ha⟩

end Safety
