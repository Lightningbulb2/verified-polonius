/-
# Places and addresses

An address leads to at most one other in each step, so a place (a variable and a path) is at most at one address.
-/
import Safety.Types

namespace Safety

variable {P : Program}

/-! ## Values -/

theorem Val.at_append {v w : Val} {π : List Proj} (ρ : List Proj) (h : v.at π = some w) :
    v.at (ρ ++ π) = w.at ρ := by
  induction ρ with
  | nil => exact h
  | cons σ ρ ih => simp only [List.cons_append, Val.at, ih]

theorem Val.at_prefix {v w : Val} {ρ π : List Proj} (h : v.at (ρ ++ π) = some w) : ∃ u, v.at π = some u := by
  induction ρ generalizing w with
  | nil => exact ⟨w, h⟩
  | cons σ ρ ih =>
    simp only [List.cons_append, Val.at, Option.bind_eq_some_iff] at h
    obtain ⟨w, h, _⟩ := h
    exact ih h

theorem Val.no_deref {v w : Val} {π : List Proj} (h : v.at π = some w) : .deref ∉ π := by
  induction π generalizing w with
  | nil => simp
  | cons σ π ih =>
    simp only [Val.at, Option.bind_eq_some_iff] at h
    obtain ⟨u, h, h'⟩ := h
    simp only [List.mem_cons, not_or]
    exact ⟨by rintro rfl; cases u <;> simp [Val.part] at h', ih h⟩

/-- The outermost part of a value. -/
def Val.head : Val → Val
  | .pair _ _ => .pair .uninit .uninit
  | .left _ => .left .uninit
  | .right _ => .right .uninit
  | v => v

/-- Where a pointer leads. -/
def Val.target : Val → Option Addr
  | .box b => some ⟨b, []⟩
  | .ref a => some a
  | _ => none

/-- The two are the same up to what is in the fields of a struct or in an enum. -/
def Alike (x y : Option Val) : Prop := x.map Val.head = y.map Val.head

theorem Alike.refl (x : Option Val) : Alike x x := rfl
theorem Alike.symm {x y : Option Val} (h : Alike x y) : Alike y x := Eq.symm h
theorem Alike.trans {x y z : Option Val} (h₁ : Alike x y) (h₂ : Alike y z) : Alike x z := Eq.trans h₁ h₂

theorem Alike.none_iff {x y : Option Val} (h : Alike x y) : x = none ↔ y = none := by
  cases x <;> cases y <;> simp_all [Alike]

theorem Alike.uninit_iff {x y : Option Val} (h : Alike x y) : x = some .uninit ↔ y = some .uninit := by
  cases x with
  | none => cases y <;> simp_all [Alike]
  | some v => cases y with
    | none => simp [Alike] at h
    | some w => cases v <;> cases w <;> simp_all [Alike, Val.head]

theorem Alike.target {x y : Option Val} (h : Alike x y) {v : Val} {b : Addr} (hx : x = some v) (hv : v.target = some b) :
    y = some v := by
  subst hx
  cases y with
  | none => simp [Alike] at h
  | some w => cases v <;> cases w <;> simp_all [Alike, Val.head, Val.target]

theorem Alike.left {x : Option Val} {v : Val} (h : Alike x (some (.left v))) : ∃ w, x = some (.left w) := by
  cases x with
  | none => simp [Alike] at h
  | some u => cases u <;> simp_all [Alike, Val.head]

theorem Alike.right {x : Option Val} {v : Val} (h : Alike x (some (.right v))) : ∃ w, x = some (.right w) := by
  cases x with
  | none => simp [Alike] at h
  | some u => cases u <;> simp_all [Alike, Val.head]

theorem Alike.part {x y : Option Val} (h : Alike x y) (σ : Proj) :
    x.bind (·.part σ) = none ↔ y.bind (·.part σ) = none := by
  cases x with
  | none => cases y <;> simp_all [Alike]
  | some v => cases y with
    | none => simp [Alike] at h
    | some w => cases v <;> cases w <;> cases σ <;> simp_all [Alike, Val.head, Val.part]

theorem Val.uninit_at {v : Val} {ρ : List Proj} (h : Val.uninit.at ρ = some v) : v = .uninit := by
  induction ρ generalizing v with
  | nil => simpa [Val.at] using h.symm
  | cons σ ρ ih =>
    simp only [Val.at, Option.bind_eq_some_iff] at h
    obtain ⟨u, h, h'⟩ := h
    cases ih h; simp [Val.part] at h'

theorem Val.setPart_same {u : Val} {σ : Proj} (h : u.part σ ≠ none) (w : Val) : (u.setPart σ w).part σ = some w := by
  cases u <;> cases σ <;> simp_all [Val.part, Val.setPart]

theorem Val.setPart_other {u w : Val} {σ τ : Proj} (h : τ ≠ σ) : (u.setPart σ w).part τ = u.part τ := by
  cases u <;> cases σ <;> cases τ <;> simp_all [Val.part, Val.setPart]

theorem Val.setPart_alike (u w : Val) (σ : Proj) : Alike (some (u.setPart σ w)) (some u) := by
  cases u <;> cases σ <;> rfl

theorem Val.at_set {v : Val} {q : List Proj} (h : v.at q ≠ none) (w : Val) (ρ : List Proj) :
    (v.set q w).at (ρ ++ q) = w.at ρ := by
  induction q generalizing w ρ with
  | nil => simp [Val.set]
  | cons σ q ih =>
    cases hu : v.at q with
    | none => simp [Val.at, hu] at h
    | some u =>
      have hp : u.part σ ≠ none := by simpa [Val.at, hu] using h
      have := ih (by simp [hu]) (u.setPart σ w) (ρ ++ [σ])
      simp only [Val.set, hu]
      rw [List.append_assoc, List.singleton_append] at this
      rw [this]
      exact Val.at_append (π := [σ]) ρ (by simp [Val.at, Val.setPart_same hp])

theorem Val.set_alike {v : Val} {q π : List Proj} (h : ¬ q <:+ π) (w : Val) :
    Alike ((v.set q w).at π) (v.at π) := by
  induction q generalizing w with
  | nil => exact absurd List.nil_suffix h
  | cons σ q ih =>
    cases hu : v.at q with
    | none => simp only [Val.set, hu]; exact .refl _
    | some u =>
      simp only [Val.set, hu]
      by_cases hq : q <:+ π
      · obtain ⟨ρ, rfl⟩ := hq
        rw [Val.at_set (by simp [hu]), Val.at_append ρ hu]
        rcases List.eq_nil_or_concat ρ with rfl | ⟨ρ, τ, rfl⟩
        · exact Val.setPart_alike u w σ
        · have hτ : τ ≠ σ := by
            rintro rfl
            exact h ⟨ρ, by simp⟩
          have : ((u.setPart σ w).at (ρ ++ [τ])) = u.at (ρ ++ [τ]) := by
            have h₁ : (u.setPart σ w).at [τ] = u.at [τ] := by simp [Val.at, Val.setPart_other hτ]
            cases h₂ : u.at [τ] with
            | none =>
              have none : ∀ {x : Val}, x.at [τ] = none → x.at (ρ ++ [τ]) = none := fun {x} hx => by
                cases hy : x.at (ρ ++ [τ]) with
                | none => rfl
                | some y => obtain ⟨z, hz⟩ := Val.at_prefix hy; rw [hx] at hz; cases hz
              rw [none (h₁.trans h₂), none h₂]
            | some z => rw [Val.at_append ρ (h₁.trans h₂), Val.at_append ρ h₂]
          simp only [List.concat_eq_append, this]; exact .refl _
      · exact ih hq _

/-! ## What is at an address -/

/-- What is at the address `a`, if it exists. -/
def State.val (s : State) (a : Addr) : Option Val := (s.mem a.block).bind (·.at a.path)

/-- The part at the end of the path `ρ` from `a`. -/
def Addr.sub (a : Addr) (ρ : List Proj) : Addr := ⟨a.block, ρ ++ a.path⟩

@[simp] theorem Addr.sub_nil (a : Addr) : a.sub [] = a := rfl
theorem Addr.sub_sub (a : Addr) (ρ μ : List Proj) : (a.sub ρ).sub μ = a.sub (μ ++ ρ) := by
  simp [Addr.sub]
theorem Addr.sub_inj {a : Addr} {ρ μ : List Proj} (h : a.sub ρ = a.sub μ) : ρ = μ := by
  simpa [Addr.sub] using h

theorem State.val_sub (s : State) (a : Addr) (ρ : List Proj) : s.val (a.sub ρ) = (s.val a).bind (·.at ρ) := by
  simp only [State.val, Addr.sub]
  cases s.mem a.block with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases h : v.at a.path with
    | some w => simp [Val.at_append ρ h]
    | none =>
      cases h' : v.at (ρ ++ a.path) with
      | none => rfl
      | some w => obtain ⟨u, hu⟩ := Val.at_prefix h'; rw [h] at hu; cases hu

theorem State.val_prefix {s : State} {a : Addr} {ρ : List Proj} (h : s.val (a.sub ρ) ≠ none) :
    s.val a ≠ none ∧ .deref ∉ ρ := by
  rw [State.val_sub] at h
  cases ha : s.val a with
  | none => simp [ha] at h
  | some v =>
    refine ⟨by simp, ?_⟩
    rw [ha, Option.bind_some] at h
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
    exact Val.no_deref hw

/-- The state after `w` was written to `a`. -/
def State.put (s : State) (a : Addr) (w : Val) : State :=
  { s with mem := fun b => if b = a.block then (s.mem b).map (·.set a.path w) else s.mem b }

theorem State.put_sub {s : State} {a : Addr} (h : s.val a ≠ none) (w : Val) (ρ : List Proj) :
    (s.put a w).val (a.sub ρ) = w.at ρ := by
  simp only [State.val, State.put, Addr.sub, if_true] at h ⊢
  cases hv : s.mem a.block with
  | none => simp [hv] at h
  | some v => simp only [hv, Option.bind_some, Option.map_some] at h ⊢; exact Val.at_set h w ρ

theorem State.put_val {s : State} {a : Addr} (h : s.val a ≠ none) (w : Val) : (s.put a w).val a = some w := by
  have := State.put_sub h w []
  simpa [Val.at] using this

theorem State.put_alike (s : State) {a b : Addr} (h : ∀ ρ, b ≠ a.sub ρ) (w : Val) :
    Alike ((s.put a w).val b) (s.val b) := by
  simp only [State.val, State.put]
  by_cases hb : b.block = a.block
  · simp only [hb, if_true]
    cases s.mem a.block with
    | none => exact .refl _
    | some v =>
      simp only [Option.map_some, Option.bind_some]
      refine Val.set_alike (fun ⟨ρ, hρ⟩ => h ρ ?_) w
      cases b; simp only at hb hρ; simp [Addr.sub, hb, hρ]
  · simp only [hb, if_false]; exact .refl _

/-- There is no value at `a`. -/
def State.empty (s : State) (a : Addr) : Prop := s.val a = none ∨ s.val a = some .uninit

theorem State.empty_sub {s : State} {a : Addr} (h : s.empty a) (ρ : List Proj) : s.empty (a.sub ρ) := by
  unfold State.empty
  rw [State.val_sub]
  rcases h with h | h
  · simp [h]
  · rw [h, Option.bind_some]
    cases hv : Val.uninit.at ρ with
    | none => exact .inl rfl
    | some v => rw [Val.uninit_at hv]; exact .inr rfl

theorem Alike.empty {s s' : State} {a : Addr} (h : Alike (s'.val a) (s.val a)) : s'.empty a ↔ s.empty a :=
  or_congr h.none_iff h.uninit_iff

/-! ## Steps and paths -/

/-- One step of a path leads from one address to another. -/
inductive Step (s : State) : Proj → Addr → Addr → Prop
  | part {σ a} : s.val (a.sub [σ]) ≠ none → Step s σ a (a.sub [σ])
  | ptr {a b v} : s.val a = some v → v.target = some b → Step s .deref a b

theorem State.no_deref {s : State} {a : Addr} {σ : Proj} (h : s.val (a.sub [σ]) ≠ none) : σ ≠ .deref := by
  rintro rfl; exact (State.val_prefix h).2 (by simp)

theorem Step.det {s : State} {σ : Proj} {a b c : Addr} (h₁ : Step s σ a b) (h₂ : Step s σ a c) : b = c := by
  cases h₁ with
  | part h₁ => cases h₂ with
    | part => rfl
    | ptr => exact absurd rfl (State.no_deref h₁)
  | ptr h₁ h₁' => cases h₂ with
    | part h => exact absurd rfl (State.no_deref h)
    | ptr h₂ h₂' => cases h₁.symm.trans h₂; exact Option.some.inj (h₁'.symm.trans h₂')

/-- A step from `a` needs a value there. -/
theorem Step.not_empty {s : State} {σ : Proj} {a b : Addr} (h : Step s σ a b) : ¬ s.empty a := by
  cases h with
  | part h =>
    rintro (hu | hu)
    · exact (State.val_prefix h).1 hu
    · rw [State.val_sub, hu] at h
      cases σ <;> simp [Val.at, Val.part] at h
  | ptr h h' => rintro (hu | hu) <;> rw [h] at hu <;> cases hu; cases h'

/-- Whether there is a step from `a` depends only on what is there. -/
theorem Step.alike {s s' : State} {σ : Proj} {a b : Addr} (h : Step s σ a b) (ha : Alike (s'.val a) (s.val a)) :
    Step s' σ a b := by
  cases h with
  | part h =>
    refine .part ?_
    have := ha.part σ
    rw [State.val_sub] at h ⊢
    simp only [Val.at, Option.bind_some] at h ⊢
    exact fun h' => h (this.1 h')
  | ptr h h' => exact .ptr (ha.symm.target h h') h'

/-- Writing to `c` changes no steps from elsewhere. -/
theorem Step.put_iff {s : State} {c : Addr} {w : Val} {σ : Proj} {a b : Addr}
    (ha : ∀ ρ, a ≠ c.sub ρ) : Step (s.put c w) σ a b ↔ Step s σ a b :=
  have hs := s.put_alike ha w
  ⟨fun h => h.alike hs.symm, fun h => h.alike hs⟩

/-- The path `π` leads from `a` to `b`. -/
def Walk (s : State) (a : Addr) : List Proj → Addr → Prop
  | [], b => a = b
  | σ :: π, c => ∃ b, Walk s a π b ∧ Step s σ b c

/-- The place `(x, π)` is at the address `a`. -/
def At (s : State) (x : Var) (π : List Proj) (a : Addr) : Prop := ∃ b, s.env x = some b ∧ Walk s ⟨b, []⟩ π a

theorem Walk.append {s : State} {a c : Addr} {ρ π : List Proj} :
    Walk s a (ρ ++ π) c ↔ ∃ b, Walk s a π b ∧ Walk s b ρ c := by
  induction ρ generalizing c with
  | nil => simp [Walk]
  | cons σ ρ ih =>
    simp only [List.cons_append, Walk, ih]
    exact ⟨fun ⟨d, ⟨b, h₁, h₂⟩, h₃⟩ => ⟨b, h₁, d, h₂, h₃⟩, fun ⟨b, h₁, d, h₂, h₃⟩ => ⟨d, ⟨b, h₁, h₂⟩, h₃⟩⟩

theorem Walk.det {s : State} {a b c : Addr} {π : List Proj} (h₁ : Walk s a π b) (h₂ : Walk s a π c) : b = c := by
  induction π generalizing b c with
  | nil => exact h₁.symm.trans h₂
  | cons σ π ih =>
    obtain ⟨b', h₁, s₁⟩ := h₁
    obtain ⟨c', h₂, s₂⟩ := h₂
    cases ih h₁ h₂
    exact s₁.det s₂

theorem Walk.mono {s s' : State} (h : ∀ {σ a b}, Step s' σ a b → Step s σ a b) {a b : Addr} {π : List Proj}
    (hw : Walk s' a π b) : Walk s a π b := by
  induction π generalizing b with
  | nil => exact hw
  | cons σ π ih => obtain ⟨c, hw, hs⟩ := hw; exact ⟨c, ih hw, h hs⟩

/-- The way from `a` to one of its parts. -/
theorem Walk.sub {s : State} {a : Addr} {ρ : List Proj} (h : s.val (a.sub ρ) ≠ none) : Walk s a ρ (a.sub ρ) := by
  induction ρ with
  | nil => exact (Addr.sub_nil a).symm
  | cons σ ρ ih =>
    have h' : s.val ((a.sub ρ).sub [σ]) ≠ none := by rwa [Addr.sub_sub]
    exact ⟨a.sub ρ, ih (State.val_prefix h').1, by have := Step.part h'; rwa [Addr.sub_sub] at this⟩

/-- Without `deref` a path stays in the value. -/
theorem Walk.fields {s : State} {a b : Addr} {ρ : List Proj} (h : Walk s a ρ b) (hd : .deref ∉ ρ) : b = a.sub ρ := by
  induction ρ generalizing b with
  | nil => exact h.symm
  | cons σ ρ ih =>
    simp only [List.mem_cons, not_or] at hd
    obtain ⟨c, h, hs⟩ := h
    cases ih h hd.2
    cases hs with
    | part => rw [Addr.sub_sub]; rfl
    | ptr => exact absurd rfl hd.1

/-- From an address without a value no path goes on. -/
theorem Walk.stop {s : State} {a b : Addr} {ρ : List Proj} (h : Walk s a ρ b) (ha : s.empty a) : ρ = [] ∧ b = a := by
  rcases List.eq_nil_or_concat ρ with rfl | ⟨ρ, σ, rfl⟩
  · exact ⟨rfl, h.symm⟩
  · rw [List.concat_eq_append, Walk.append] at h
    obtain ⟨c, ⟨d, rfl, hs⟩, _⟩ := h
    exact absurd ha hs.not_empty

/-- No address leads to itself. So all that is reached from somewhere is a tree, also in lists and other types that contain
themselves. -/
def Acyclic (s : State) : Prop := ∀ {a ρ}, Walk s a ρ a → ρ = []

theorem Acyclic.mono {s s' : State} (h : Acyclic s) (hm : ∀ {σ a b}, Step s' σ a b → Step s σ a b) : Acyclic s' :=
  fun hw => h (hw.mono hm)

theorem At.append {s : State} {x : Var} {c : Addr} {ρ π : List Proj} :
    At s x (ρ ++ π) c ↔ ∃ b, At s x π b ∧ Walk s b ρ c := by
  simp only [At, Walk.append]
  exact ⟨fun ⟨b, h₁, d, h₂, h₃⟩ => ⟨d, ⟨b, h₁, h₂⟩, h₃⟩, fun ⟨d, ⟨b, h₁, h₂⟩, h₃⟩ => ⟨b, h₁, d, h₂, h₃⟩⟩

theorem At.cons {s : State} {x : Var} {c : Addr} {σ : Proj} {π : List Proj} :
    At s x (σ :: π) c ↔ ∃ b, At s x π b ∧ Step s σ b c := by
  have := At.append (s := s) (x := x) (c := c) (ρ := [σ]) (π := π)
  simpa [Walk] using this

theorem At.det {s : State} {x : Var} {π : List Proj} {a b : Addr} (h₁ : At s x π a) (h₂ : At s x π b) : a = b := by
  obtain ⟨c, h₁, w₁⟩ := h₁
  obtain ⟨d, h₂, w₂⟩ := h₂
  cases h₁.symm.trans h₂
  exact w₁.det w₂

theorem At.prefix {s : State} {x : Var} {ρ π : List Proj} {a : Addr} (h : At s x (ρ ++ π) a) : ∃ b, At s x π b :=
  have ⟨b, h, _⟩ := At.append.1 h; ⟨b, h⟩

/-- Two places at the same address stay together on the same way. -/
theorem At.shift {s : State} {x y : Var} {π μ ρ : List Proj} {a b : Addr} (hx : At s x π b) (hy : At s y μ b)
    (h : At s x (ρ ++ π) a) : At s y (ρ ++ μ) a := by
  obtain ⟨c, h, w⟩ := At.append.1 h
  cases hx.det h
  exact At.append.2 ⟨_, hy, w⟩

theorem At.mono {s s' : State} (he : ∀ {x b}, s'.env x = some b → s.env x = some b)
    (hm : ∀ {σ a b}, Step s' σ a b → Step s σ a b) {x : Var} {π : List Proj} {a : Addr} (h : At s' x π a) :
    At s x π a := by
  obtain ⟨b, h, w⟩ := h
  exact ⟨b, he h, w.mono hm⟩

theorem At.sub {s : State} {x : Var} {π ρ : List Proj} {a : Addr} (h : At s x π a) (hv : s.val (a.sub ρ) ≠ none) :
    At s x (ρ ++ π) (a.sub ρ) :=
  At.append.2 ⟨a, h, .sub hv⟩

/-- A path does not come back to an address where it has been. -/
theorem At.once {s : State} (hs : Acyclic s) {x : Var} {ρ π : List Proj} {a : Addr} (h : At s x π a)
    (h' : At s x (ρ ++ π) a) : ρ = [] := by
  obtain ⟨b, hb, w⟩ := At.append.1 h'
  cases h.det hb
  exact hs w

/-- Two places on the same path that are at the same address are the same. -/
theorem At.once_on {s : State} (hs : Acyclic s) {x : Var} {ρ ρ' π : List Proj} {a : Addr} (h₁ : At s x ρ a)
    (h₂ : At s x ρ' a) (h₃ : ρ <:+ π) (h₄ : ρ' <:+ π) : ρ = ρ' := by
  rcases List.suffix_or_suffix_of_suffix h₃ h₄ with ⟨ν, rfl⟩ | ⟨ν, rfl⟩
  · rw [h₁.once hs h₂]; rfl
  · rw [h₂.once hs h₁]; rfl

/-! ## Types of what is in memory -/

/-- The value has the shape of the type. `S` has the types of all blocks, without lifetimes, and `n` is the number of
blocks. -/
def Fits (S : Block → Ty) (n : Block) : Val → Ty → Prop
  | .uninit, _ => True
  | .int _, t => t = .int
  | .box b, t => b < n ∧ t = .box (S b)
  | .ref a, t => a.block < n ∧ ∃ m u, (S a.block).at a.path = some u ∧ t = .ref 0 m u
  | .pair v w, t => ∃ u u', t.unfold = .pair u u' ∧ Fits S n v u ∧ Fits S n w u'
  | .left v, t => ∃ u u', t.unfold = .sum u u' ∧ Fits S n v u
  | .right w, t => ∃ u u', t.unfold = .sum u u' ∧ Fits S n w u'

theorem Fits.part {S : Block → Ty} {n : Block} {v w : Val} {t : Ty} {σ : Proj} (h : Fits S n v t)
    (hw : v.part σ = some w) : ∃ u, t.proj σ = some u ∧ Fits S n w u := by
  cases v <;> cases σ <;> simp only [Val.part, reduceCtorEq, Option.some.injEq] at hw <;> subst hw
  · obtain ⟨u, u', e, h₁, _⟩ := h; exact ⟨u, by simp [Ty.proj, e], h₁⟩
  · obtain ⟨u, u', e, _, h₂⟩ := h; exact ⟨u', by simp [Ty.proj, e], h₂⟩
  · obtain ⟨u, u', e, h⟩ := h; exact ⟨u, by simp [Ty.proj, e], h⟩
  · obtain ⟨u, u', e, h⟩ := h; exact ⟨u', by simp [Ty.proj, e], h⟩

theorem Fits.at {S : Block → Ty} {n : Block} {v w : Val} {t : Ty} {π : List Proj} (h : Fits S n v t)
    (hw : v.at π = some w) : ∃ u, t.at π = some u ∧ Fits S n w u := by
  induction π generalizing w with
  | nil => simp only [Val.at, Option.some.injEq] at hw; exact ⟨t, rfl, hw ▸ h⟩
  | cons σ π ih =>
    simp only [Val.at, Option.bind_eq_some_iff] at hw
    obtain ⟨v', hv, hw⟩ := hw
    obtain ⟨u, hu, h'⟩ := ih hv
    obtain ⟨u', hu', h'⟩ := h'.part hw
    exact ⟨u', by simp [Ty.at, hu, hu'], h'⟩

theorem Fits.set {S : Block → Ty} {n : Block} {v w : Val} {t u : Ty} {π : List Proj} (h : Fits S n v t)
    (hu : t.at π = some u) (hw : Fits S n w u) : Fits S n (v.set π w) t := by
  induction π generalizing w u with
  | nil => simp only [Ty.at, Option.some.injEq] at hu; subst hu; exact hw
  | cons σ π ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at hu
    obtain ⟨t', ht, hu⟩ := hu
    simp only [Val.set]
    split
    · next v' hv =>
      refine ih ht ?_
      obtain ⟨t'', ht', hf⟩ := h.at hv
      cases ht.symm.trans ht'
      cases v' <;> cases σ <;> simp only [Val.setPart] <;> try exact hf
      · obtain ⟨u₁, u₂, e, h₁, h₂⟩ := hf
        simp only [Ty.proj, e, Option.some.injEq] at hu; subst hu; exact ⟨_, _, e, hw, h₂⟩
      · obtain ⟨u₁, u₂, e, h₁, h₂⟩ := hf
        simp only [Ty.proj, e, Option.some.injEq] at hu; subst hu; exact ⟨_, _, e, h₁, hw⟩
      · obtain ⟨u₁, u₂, e, h₁⟩ := hf
        simp only [Ty.proj, e, Option.some.injEq] at hu; subst hu; exact ⟨_, _, e, hw⟩
      · obtain ⟨u₁, u₂, e, h₁⟩ := hf
        simp only [Ty.proj, e, Option.some.injEq] at hu; subst hu; exact ⟨_, _, e, hw⟩
    · exact h

/-- A value of a struct or an enum fits its definition as well as its name. -/
theorem Fits.like {S : Block → Ty} {n : Block} {v : Val} {t u : Ty} (h : Fits S n v t.erase) (hl : t.Like u) :
    Fits S n v u.erase := by
  have hl : t.erase.unfold = u.erase.unfold := by rw [← Ty.erase_unfold, ← Ty.erase_unfold]; exact hl
  cases v with
  | uninit => trivial
  | int =>
    have h : t.erase = .int := h
    rw [h] at hl
    exact Ty.unfold_eq (u := .int) hl.symm (by simp) (by simp)
  | box b =>
    obtain ⟨hb, h⟩ := h
    rw [h] at hl
    exact ⟨hb, Ty.unfold_eq (u := .box _) hl.symm (by simp) (by simp)⟩
  | ref a =>
    obtain ⟨hb, m, w, hw, h⟩ := h
    rw [h] at hl
    exact ⟨hb, m, w, hw, Ty.unfold_eq (u := .ref ..) hl.symm (by simp) (by simp)⟩
  | pair v w => obtain ⟨a, b, e, h⟩ := h; exact ⟨a, b, hl.symm.trans e, h⟩
  | left v => obtain ⟨a, b, e, h⟩ := h; exact ⟨a, b, hl.symm.trans e, h⟩
  | right v => obtain ⟨a, b, e, h⟩ := h; exact ⟨a, b, hl.symm.trans e, h⟩

theorem Fits.mono {S S' : Block → Ty} {n n' : Block} (hn : n ≤ n') (hS : ∀ b < n, S' b = S b) {v : Val} {t : Ty}
    (h : Fits S n v t) : Fits S' n' v t := by
  induction v generalizing t with
  | uninit => trivial
  | int => exact h
  | box b => exact ⟨Nat.lt_of_lt_of_le h.1 hn, by rw [hS _ h.1]; exact h.2⟩
  | ref a => exact ⟨Nat.lt_of_lt_of_le h.1 hn, by rw [hS _ h.1]; exact h.2⟩
  | pair v w ihv ihw => obtain ⟨u, u', e, h₁, h₂⟩ := h; exact ⟨u, u', e, ihv h₁, ihw h₂⟩
  | left v ih => obtain ⟨u, u', e, h⟩ := h; exact ⟨u, u', e, ih h⟩
  | right v ih => obtain ⟨u, u', e, h⟩ := h; exact ⟨u, u', e, ih h⟩

/-- `S` gives every block the shape of its content. -/
structure Typed (P : Program) (S : Block → Ty) (s : State) : Prop where
  env : ∀ {x b}, s.env x = some b → b < s.next ∧ S b = (P.ty x).erase
  fresh : ∀ {b}, s.next ≤ b → s.mem b = none
  fits : ∀ {b v}, s.mem b = some v → Fits S s.next v (S b)

variable {S : Block → Ty} {s : State}

theorem Typed.val (ht : Typed P S s) {a : Addr} {v : Val} (h : s.val a = some v) :
    a.block < s.next ∧ ∃ t, (S a.block).at a.path = some t ∧ Fits S s.next v t := by
  simp only [State.val, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  refine ⟨Nat.lt_of_not_le fun hn => ?_, (ht.fits hw).at h⟩
  rw [ht.fresh hn] at hw; cases hw

/-- A step from an address of type `t` leads to one of the type that the step has in `t`. -/
theorem Step.typed (ht : Typed P S s) {σ : Proj} {a b : Addr} (h : Step s σ a b) {t : Ty}
    (hS : (S a.block).at a.path = some t) : ∃ u, t.proj σ = some u ∧ (S b.block).at b.path = some u := by
  cases h with
  | part hv =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hv
    obtain ⟨u, hu, _⟩ := (ht.val hv).2
    have hu' : (S a.block).at (σ :: a.path) = some u := hu
    rw [Ty.at, hS, Option.bind_some] at hu'
    exact ⟨u, hu', hu⟩
  | @ptr _ _ v hv hb =>
    cases v <;> simp only [Val.target, reduceCtorEq, Option.some.injEq] at hb <;> subst hb
    · obtain ⟨u, hu, _, rfl⟩ := (ht.val hv).2
      cases hS.symm.trans hu
      exact ⟨_, rfl, rfl⟩
    · obtain ⟨u, hu, _, m, u', hu', rfl⟩ := (ht.val hv).2
      cases hS.symm.trans hu
      exact ⟨_, rfl, hu'⟩

theorem Walk.typed (ht : Typed P S s) {ρ : List Proj} {a b : Addr} (h : Walk s a ρ b) {t : Ty}
    (hS : (S a.block).at a.path = some t) : ∃ u, t.at ρ = some u ∧ (S b.block).at b.path = some u := by
  induction ρ generalizing b with
  | nil => cases h; exact ⟨t, rfl, hS⟩
  | cons σ ρ ih =>
    obtain ⟨c, h, hs⟩ := h
    obtain ⟨u, hu, hc⟩ := ih h
    obtain ⟨w, hw, hb⟩ := hs.typed ht hc
    exact ⟨w, by simp [Ty.at, hu, hw], hb⟩

theorem At.typed (ht : Typed P S s) {x : Var} {π : List Proj} {a : Addr} (h : At s x π a) :
    a.block < s.next ∧ ∃ t, (P.ty x).at π = some t ∧ (S a.block).at a.path = some t.erase := by
  induction π generalizing a with
  | nil =>
    obtain ⟨b, h, rfl⟩ := h
    exact ⟨(ht.env h).1, _, rfl, by simp [Ty.at, (ht.env h).2]⟩
  | cons σ π ih =>
    obtain ⟨b, h, hs⟩ := At.cons.1 h
    obtain ⟨hb, t, hπ, hS⟩ := ih h
    simp only [Ty.at, hπ, Option.bind_some]
    cases hs with
    | part hv =>
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hv
      obtain ⟨u, hu, _⟩ := (ht.val hv).2
      have hu' : (S b.block).at (σ :: b.path) = some u := hu
      simp only [Ty.at, hS, Option.bind_some, Ty.proj_erase, Option.map_eq_some_iff] at hu'
      obtain ⟨t', ht', rfl⟩ := hu'
      exact ⟨hb, t', ht', hu⟩
    | @ptr _ _ v hv hb =>
      cases v <;> simp only [Val.target, reduceCtorEq, Option.some.injEq] at hb <;> subst hb
      · obtain ⟨u, hu, hc, he⟩ := (ht.val hv).2
        cases hS.symm.trans hu
        cases t <;> simp only [Ty.erase, reduceCtorEq, Ty.box.injEq] at he
        exact ⟨hc, _, rfl, by simp [Ty.at, he]⟩
      · obtain ⟨u, hu, hc, m, u', hu', he⟩ := (ht.val hv).2
        cases hS.symm.trans hu
        cases t <;> simp only [Ty.erase, reduceCtorEq, Ty.ref.injEq] at he
        obtain ⟨_, _, rfl⟩ := he
        exact ⟨hc, _, rfl, hu'⟩

theorem At.shape (ht : Typed P S s) {x : Var} {π : List Proj} {a : Addr} (h : At s x π a) {t : Ty}
    (hπ : (P.ty x).at π = some t) : (S a.block).at a.path = some t.erase := by
  obtain ⟨_, u, hu, h⟩ := h.typed ht
  cases hπ.symm.trans hu; exact h

/-- Two places at the same address have types of the same shape. -/
theorem At.same_shape (ht : Typed P S s) {x y : Var} {π μ : List Proj} {a : Addr} (hx : At s x π a) (hy : At s y μ a)
    {t u : Ty} (h₁ : (P.ty x).at π = some t) (h₂ : (P.ty y).at μ = some u) : t.erase = u.erase :=
  Option.some.inj ((hx.shape ht h₁).symm.trans (hy.shape ht h₂))

/-- The type at the end of a path that goes on from `(x, π)`. -/
theorem At.walk_typed (ht : Typed P S s) {x : Var} {κ π : List Proj} {a b : Addr} (h : At s x π a) {t : Ty}
    (hπ : (P.ty x).at π = some t) (hw : Walk s a κ b) : ∃ u, t.at κ = some u := by
  obtain ⟨_, u, hu, _⟩ := (At.append.2 ⟨a, h, hw⟩).typed ht
  exact ⟨u, by rwa [Ty.at_append κ hπ] at hu⟩

theorem State.val_mem {s : State} {a : Addr} (h : s.val a ≠ none) : s.mem a.block ≠ none := fun h' =>
  h (by simp [State.val, h'])

/-- Writing a value of the right shape. -/
theorem Typed.put (ht : Typed P S s) {a : Addr} {w : Val} {u : Ty} (hu : (S a.block).at a.path = some u)
    (hw : Fits S s.next w u) : Typed P S (s.put a w) where
  env := ht.env
  fresh {b} h := by
    have := ht.fresh h
    simp only [State.put]; split <;> simp [this]
  fits {b v} h := by
    simp only [State.put] at h ⊢
    split at h
    · next hb =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨v', hv, rfl⟩ := h
      subst hb; exact (ht.fits hv).set hu hw
    · exact ht.fits h

/-- The place `(x, π)` at the address `a` can be used: something is there, and if the place lies behind a reference,
there is a value. -/
def Fine (P : Program) (s : State) (x : Var) (π : List Proj) (a : Addr) : Prop :=
  s.val a ≠ none ∧ ((P.ty x).owned π = false → s.val a ≠ some .uninit)

end Safety
