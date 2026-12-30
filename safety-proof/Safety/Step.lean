/-
# Every step keeps the invariant and accesses no freed block
-/
import Safety.Filled

namespace Safety

variable {P : System}

theorem Ty.reg_first (t : Ty) (κ : List Proj) (σ : Proj) : t.reg (κ ++ [σ]) = (t.proj σ).bind (·.reg κ) := by
  cases h : t.proj σ with
  | some u => rw [Ty.reg_append κ (show t.at [σ] = some u by simpa [Ty.at] using h)]; rfl
  | none =>
    cases h' : t.reg (κ ++ [σ]) with
    | none => rfl
    | some a =>
      obtain ⟨m, u, h''⟩ := Ty.reg_at h'
      obtain ⟨u', hu'⟩ := Ty.at_prefix h''
      simp [Ty.at, h] at hu'

/-- The rows for `s <: t`. Behind `&mut` (`inv`) they hold in both directions. -/
def Rows (R : Region → Region → Prop) (inv : Bool) (s t : Ty) : Prop := ∀ a b, (a, b) ∈ s.sub inv t → R a b

section rows
variable {R : Region → Region → Prop}

theorem relate_mono {i j : Bool} (hij : i = true → j = true) {as bs : List Region} {p : Region × Region}
    (h : p ∈ relate i as bs) : p ∈ relate j as bs := by
  simp only [relate, List.mem_flatMap, List.mem_cons] at h ⊢
  obtain ⟨x, hx, h⟩ := h
  refine ⟨x, hx, h.imp id fun h => ?_⟩
  cases i with
  | true => rw [hij rfl]; exact h
  | false => simp at h

theorem Rows.mono {i j : Bool} (hij : i = true → j = true) {s t : Ty} (h : Rows R j s t) : Rows R i s t := by
  have key : ∀ {s t : Ty} {i j : Bool}, (i = true → j = true) → ∀ p ∈ s.sub i t, p ∈ s.sub j t := by
    intro s
    induction s with
    | box s ih => intro t i j hij p h; cases t <;> first | exact ih hij p h | cases h
    | ref a m s ih =>
      intro t i j hij p h
      cases t <;> try cases h; done
      simp only [Ty.sub, List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        cases i with
        | true => rw [hij rfl]; exact h
        | false => simp at h
      · refine .inr (.inr (ih (fun h => ?_) p h))
        simp only [Bool.or_eq_true] at h ⊢; exact h.imp hij id
    | pair s s' ih ih' | sum s s' ih ih' =>
      intro t i j hij p h
      cases t <;> try cases h; done
      exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ih hij p h))
        fun h => List.mem_append_right _ (ih' hij p h)
    | named =>
      intro t i j hij p h
      cases t <;> try cases h; done
      exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (relate_mono hij h))
        (List.mem_append_right _)
    | recur d _ ih =>
      intro t i j hij p h
      cases t <;> try cases h; done
      exact ih (fun h => by simp only [Bool.or_eq_true] at h ⊢; exact h.imp hij id) p h
    | _ => intro t i j _ p h; cases t <;> cases h
  exact fun a b hab => h a b (key hij _ hab)

theorem Rows.nth {inv : Bool} {d d' : Ty} (he : d.erase = d'.erase) (h : Rows R inv d d') (i : Nat) :
    Rows R inv (d.nth i) (d'.nth i) := by
  induction d generalizing d' i with
  | pair t u _ ih =>
    cases d' <;> simp only [Ty.erase, reduceCtorEq, Ty.pair.injEq] at he
    cases i with
    | zero => exact fun a b hab => h a b (List.mem_append_left _ hab)
    | succ i => exact ih he.2 (fun a b hab => h a b (List.mem_append_right _ hab)) i
  | _ => intro a b hab; simp [Ty.nth, Ty.sub] at hab

/-- The rows for the definitions say what is needed wherever one of them is mentioned. -/
theorem Rows.close {j : Bool} {d d' : Ty} (hd : Rows R j d d') (hj : d.varViaMut false = true → j = true) {t t' : Ty}
    {inv : Bool} (he : t.erase = t'.erase) (h : Rows R inv t t') (hv : t.varViaMut inv = true → j = true) :
    Rows R inv (t.close d) (t'.close d') := by
  induction t generalizing t' inv with
  | var i =>
    cases t' <;> simp only [Ty.erase, reduceCtorEq] at he
    refine Rows.mono (s := d) (t := d') (fun h => ?_) hd
    exact (Bool.or_eq_true _ _ ▸ h).elim hv hj
  | box t ih =>
    cases t' <;> simp only [Ty.erase, reduceCtorEq, Ty.box.injEq] at he
    exact ih he h hv
  | ref a m t ih =>
    cases t' <;> simp only [Ty.erase, reduceCtorEq, Ty.ref.injEq, true_and] at he
    have := ih he.2 (inv := inv || m == .mut) (fun a b hab => h a b (.tail _ (List.mem_append_right _ hab))) hv
    intro a' b' hab
    simp only [Ty.close, Ty.sub, List.mem_cons, List.mem_append] at hab
    rcases hab with hab | hab | hab
    · exact h _ _ (by rw [hab]; exact .head _)
    · exact h _ _ (.tail _ (List.mem_append_left _ hab))
    · exact this _ _ hab
  | pair t u iht ihu | sum t u iht ihu =>
    cases t' <;> simp only [Ty.erase, reduceCtorEq, Ty.pair.injEq, Ty.sum.injEq] at he
    simp only [Ty.varViaMut, Bool.or_eq_true] at hv
    intro a b hab
    exact (List.mem_append.1 hab).elim
      (iht he.1 (fun a b hab => h a b (List.mem_append_left _ hab)) (fun h => hv (.inl h)) a b)
      (ihu he.2 (fun a b hab => h a b (List.mem_append_right _ hab)) (fun h => hv (.inr h)) a b)
  | _ => cases t' <;> simp only [Ty.erase, reduceCtorEq] at he <;> exact h

theorem Rows.unfold {inv : Bool} {s t : Ty} (he : s.erase = t.erase) (h : Rows R inv s t) :
    Rows R inv s.unfold t.unfold := by
  have he' : s.unfold.erase = t.unfold.erase := Ty.Like.of_eq he
  rcases Ty.unfold_cases s with hs | ⟨d, i, rfl, hs, hs'⟩
  · rcases Ty.unfold_cases t with ht | ⟨d, i, rfl, ht, ht'⟩
    · rwa [hs, ht]
    · rw [hs, he] at he'
      rcases ht' with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] at he' <;> simp [Ty.erase] at he'
  · cases t <;> simp only [Ty.erase, reduceCtorEq, Ty.recur.injEq] at he
    next d' _ =>
      obtain ⟨he, rfl⟩ := he
      rcases Ty.unfold_cases (.recur d' i) with ht | ⟨_, _, ⟨rfl, rfl⟩, ht, _⟩
      · rw [ht] at he'
        rcases hs' with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] at he' <;> simp [Ty.erase] at he'
      · rw [hs, ht]
        have h : Rows R (inv || d.varViaMut false) d d' := h
        have hn : (d.nth i).erase = (d'.nth i).erase := by
          simp only [Ty.erase_eq, Ty.map_nth] at he ⊢; rw [he]
        refine h.close (fun hv => by simp [hv]) hn ((h.nth he i).mono fun hv => by simp [hv]) fun hv => ?_
        cases inv with
        | true => rfl
        | false => rw [Ty.varViaMut_nth hv]; rfl

theorem Rows.proj {inv : Bool} {s t u v : Ty} {σ : Proj} (he : s.erase = t.erase) (h : Rows R inv s t)
    (hu : s.proj σ = some u) (hv : t.proj σ = some v) : u.erase = v.erase ∧ Rows R (inv || s.viaMut [σ]) u v := by
  have he₁ : u.erase = v.erase := by
    obtain ⟨_, h, he⟩ := (Ty.Like.of_eq he).proj hu
    cases hv.symm.trans h; exact he
  refine ⟨he₁, ?_⟩
  have hf := h.unfold he
  rcases Ty.proj_cases hu with ⟨rfl, rfl | ⟨r, m, rfl⟩⟩ | ⟨rfl, _, hs⟩ | ⟨rfl, _, hs⟩ | ⟨rfl, _, hs⟩ | ⟨rfl, _, hs⟩
  · cases t <;> simp only [Ty.erase, reduceCtorEq] at he
    simp only [Ty.proj, Option.some.injEq] at hv; subst hv
    simpa [Ty.viaMut, Ty.at] using h
  · cases t <;> simp only [Ty.erase, reduceCtorEq, Ty.ref.injEq] at he
    simp only [Ty.proj, Option.some.injEq] at hv; subst hv
    have : (Ty.ref r m u).viaMut [.deref] = (m == .mut) := by cases m <;> rfl
    rw [this]
    exact fun a b hab => h a b (.tail _ (List.mem_append_right _ hab))
  all_goals
    have nr : ∀ r m w, s ≠ .ref r m w := (Ty.proj_fields hu (by simp)).1
    have hm : ∀ σ, s.viaMut [σ] = false := fun σ => by
      simp only [Ty.viaMut, Ty.at, Bool.false_or]
      split
      · next h => exact absurd (Option.some.inj h) (nr _ _ _)
      · rfl
    rw [hm, Bool.or_false]
    rw [hs] at hf
    simp only [Ty.proj] at hv
    split at hv <;> simp only [reduceCtorEq, Option.some.injEq] at hv
    next ht =>
      subst hv; rw [ht] at hf
      first
      | exact fun a b hab => hf a b (List.mem_append_left _ hab)
      | exact fun a b hab => hf a b (List.mem_append_right _ hab)

/-- The relations that rustc generates for an assignment say that the types agree. -/
theorem Ty.sub_le {s t : Ty} {inv : Bool} (h : s.erase = t.erase) (hR : Rows R inv s t) {π : List Proj} {a b : Region}
    (ha : s.reg π = some a) (hb : t.reg π = some b) : R a b ∧ (inv = true ∨ s.viaMut π = true → R b a) := by
  generalize hl : π.length = l
  induction l generalizing π s t inv with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    obtain ⟨m, u, hs⟩ := Ty.reg_at ha
    obtain ⟨m', u', ht⟩ := Ty.reg_at hb
    cases hs; cases ht
    refine ⟨hR _ _ (.head _), fun hi => hR _ _ ?_⟩
    have hi : inv = true := by simpa [Ty.viaMut] using hi
    simp [Ty.sub, hi]
  | succ l ih =>
    rcases List.eq_nil_or_concat π with rfl | ⟨κ, σ, rfl⟩
    · cases hl
    · rw [List.concat_eq_append, Ty.reg_first, Option.bind_eq_some_iff] at ha hb
      obtain ⟨u, hu, ha⟩ := ha
      obtain ⟨v, hv, hb⟩ := hb
      obtain ⟨he, hR'⟩ := hR.proj h hu hv
      have := ih he hR' ha hb (by simpa using hl)
      refine ⟨this.1, fun hi => this.2 ?_⟩
      rw [List.concat_eq_append, Ty.viaMut_append κ (show s.at [σ] = some u by simpa [Ty.at] using hu)] at hi
      simpa [Bool.or_eq_true, or_assoc] using hi

end rows

/-- A type and its definition have the same references. -/
theorem Ty.reg_unfold (t : Ty) (π : List Proj) : t.unfold.reg π = t.reg π := by
  rcases Ty.unfold_cases t with h | ⟨d, i, rfl, _, h⟩
  · rw [h]
  · rcases List.eq_nil_or_concat π with rfl | ⟨κ, σ, rfl⟩
    · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> rfl
    · rw [List.concat_eq_append, Ty.reg_first, Ty.reg_first]
      congr 1
      cases σ with
      | deref => rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> rfl
      | _ => simp only [Ty.proj, Ty.unfold_unfold]

theorem Typed.less {s s' : State} {S : Block → Ty} (h : Typed P S s) (hn : s'.next = s.next)
    (he : ∀ {x b}, s'.env x = some b → s.env x = some b) (hm : ∀ b, s'.mem b = none ∨ s'.mem b = s.mem b) :
    Typed P S s' where
  env h' := by rw [hn]; exact h.env (he h')
  fresh {b} hb := by
    rw [hn] at hb
    rcases hm b with h' | h'
    · exact h'
    · rw [h', h.fresh hb]
  fits {b v} hb := by
    rw [hn]
    rcases hm b with h' | h'
    · rw [h'] at hb; cases hb
    · exact h.fits (h' ▸ hb)

/-- What a value owns is never the block that the value is in. -/
theorem no_loop {s : State} (hs : Acyclic s) {κ : List Proj} {c : Addr} (hv : s.val c ≠ none)
    (hw : Walk s c (.deref :: κ) ⟨c.block, []⟩) : False := by
  have e : c = (⟨c.block, []⟩ : Addr).sub c.path := by simp [Addr.sub]
  have := hs (Walk.append.2 ⟨_, hw, by have := Walk.sub (e ▸ hv); rwa [← e] at this⟩)
  simp at this

/-- What has to hold after a step from the state `s` at node `n`: the invariant, and no more is missing than what the
instruction took. Or the program ends, but not with one of the errors that the theorem excludes. -/
def Safe (P : System) (n : Node) (s : State) : Except Err (Option Config) → Prop
  | .error e => ¬ Bad e
  | .ok none => True
  | .ok (some c) => (∃ S, Inv P c.node c.st S) ∧ ∀ {i m}, P.code n = some i → Filled P (Refill P n s) m s →
      Filled P (Refill P c.node c.st) (i.lack m) c.st

theorem no_hole {n : Node} {s : State} {i : Instr} (hi : P.code n = some i)
    (hn : ∀ d e n', i = .assign d (.make e) n' → e.moves = false) (a : Addr) : ¬ Hole P n s a := by
  rintro ⟨d, e, n', hi', hm, _⟩
  rw [hn d e n' (Option.some.inj (hi.symm.trans hi'))] at hm; cases hm

section
variable {n : Node} (H : Laws P n) {s : State}
  {S : Block → Ty} (h : Inv P n s S)
include H h

/-- After some values, those in `M`, were moved away, a place that counts and can still be reached is there. If it lies
behind a reference, it also has a value, or a value was moved away from there. -/
theorem still_there {i : Instr} (hi : P.code n = some i) {M : Place → Prop}
    (hM : ∀ {p}, M p → (⟨p, .deep, true⟩ : Access) ∈ i.accesses ∧ (P.ty p.var).mutable p.path = true ∧
      ∃ t, (P.ty p.var).at p.path = some t)
    {s₁ : State} {y : Var} (old : ∀ {π a}, At s₁ y π a → At s y π a) {π : List Proj} {a : Addr} (hr : Rel P n y π)
    (ha : At s₁ y π a) (val : Alike (s₁.val a) (s.val a) ∨
      ∃ p ρ b, M p ∧ At s p.var p.path b ∧ a = b.sub ρ ∧ s₁.val b = some .uninit) :
    s₁.val a ≠ none ∧ ((P.ty y).owned π = false → s₁.val a = some .uninit → Hole P n s a ∨
      ∃ p, M p ∧ p.owned P = false ∧ At s p.var p.path a) := by
  have ha₀ := old ha
  have hv := h.there hr ha₀
  rcases val with h' | ⟨p, ρ, b, hp, hb, rfl, hu⟩
  · exact ⟨fun h₀ => hv (h'.none_iff.1 h₀), fun ho hu => .inl (h.init hr ha₀ ho (h'.uninit_iff.1 hu))⟩
  · obtain ⟨acc, hm, t, ht⟩ := hM hp
    have hw := Walk.sub hv
    have ⟨u, hu'⟩ := hb.walk_typed h.typed ht hw
    rcases through H hi h acc ht hm hb hw (Ty.fields_owned hu' (State.val_prefix hv).2)
      (fun _ _ => rfl) hr ha₀ with ⟨rfl, rfl⟩ | ⟨own, π₀, rfl, h₀⟩
    · obtain ⟨b', hb', w⟩ := At.append.1 ha
      cases (old hb').det hb
      obtain ⟨rfl, he⟩ := w.stop (.inr hu)
      exact ⟨by rw [he, hu]; simp, fun ho _ => .inr ⟨p, hp, ho, by rw [he]; exact hb⟩⟩
    · obtain ⟨b', hb', w⟩ := At.append.1 ha
      cases (old hb').det h₀
      obtain ⟨rfl, he⟩ := w.stop (.inr hu)
      exact ⟨by rw [he, hu]; simp, fun _ _ => .inr ⟨p, hp, own, by rw [he]; exact hb⟩⟩

/-- The same if variables own all that was moved away. -/
theorem still_owned {i : Instr} (hi : P.code n = some i) {M : Place → Prop}
    (hM : ∀ {p}, M p → (⟨p, .deep, true⟩ : Access) ∈ i.accesses ∧ p.owned P = true ∧ ∃ t, (P.ty p.var).at p.path = some t)
    {s₁ : State} {y : Var} (old : ∀ {π a}, At s₁ y π a → At s y π a) {π : List Proj} {a : Addr} (hr : Rel P n y π)
    (ha : At s₁ y π a) (val : Alike (s₁.val a) (s.val a) ∨
      ∃ p ρ b, M p ∧ At s p.var p.path b ∧ a = b.sub ρ ∧ s₁.val b = some .uninit) :
    s₁.val a ≠ none ∧ ((P.ty y).owned π = false → s₁.val a = some .uninit → Hole P n s a) := by
  have f := still_there H h hi (fun hp => ⟨(hM hp).1, Ty.owned_mutable (hM hp).2.1, (hM hp).2.2⟩) old hr ha val
  refine ⟨f.1, fun ho hu => (f.2 ho hu).resolve_right fun ⟨q, hq, ho, _⟩ => ?_⟩
  rw [(hM hq).2.1] at ho; cases ho

/-- A place can be read if nothing on the way there or behind it is still to be filled. -/
theorem load_safe {i : Instr} (hi : P.code n = some i) {p : Place} (hp : p ∈ i.places)
    (hole : ∀ {π a}, π <:+ p.path ∨ p.path <:+ π → At s p.var π a → ¬ Hole P n s a) {e : Err} (he : Bad e) :
    s.load P p ≠ .error e := by
  have fine : ∀ {π a}, (∃ κ, π = κ ++ p.path) ∨ π <:+ p.path → At s p.var π a → Fine P s p.var π a := fun hπ ha =>
    h.fine (rel_used H hi hp hπ) ha (hole (hπ.symm.imp_right fun ⟨κ, h⟩ => ⟨κ, h.symm⟩) ha)
  simp only [State.load, ne_eq, bind_err, not_or, not_exists, not_and]
  refine ⟨Good.addr (fun π a hπ _ ha => fine (.inr hπ) ha) he, fun a ha => ⟨fun h' =>
    (fine (.inl ⟨[], rfl⟩) (addr_ok ha)).1 (read_err h'), fun v hv => ⟨?_, by simp⟩⟩⟩
  refine check_bad (h.typed.tame h.acyclic) (read_ok.1 hv) (fun κ b hw => ?_) (.all _ _) he
  have f := fine (.inl ⟨κ, rfl⟩) (At.append.2 ⟨a, addr_ok ha, hw.walk⟩)
  refine ⟨f.1, ?_⟩
  cases ho : p.owned P with
  | true => exact .inl (by simp [Place.missing, ho, Bad])
  | false =>
    refine .inr (f.2 (Bool.eq_false_iff.2 fun h' => ?_))
    rw [Place.owned, Ty.owned_prefix h'] at ho; cases ho

/-- An operand can be evaluated, also after some values were moved away. -/
theorem operand_safe {i : Instr} (hi : P.code n = some i) {M : Place → Prop}
    (hM : ∀ {p}, M p → (⟨p, .deep, true⟩ : Access) ∈ i.accesses ∧ p.owned P = true ∧ ∃ t, (P.ty p.var).at p.path = some t)
    {o : Operand} {T : Ty} (hT : o.ty P = some T) (hu : ∀ p ∈ o.places, p ∈ i.places)
    (hole : (∀ a, ¬ Hole P n s a) ∨ ∀ p, o ≠ .copy p) {s₁ : State} (m : Moved P M s s₁) {e : Err} (he : Bad e) :
    s₁.operand P o ≠ .error e := by
  have load : ∀ {p}, o.place = some p → s₁.load P p ≠ .error e := by
    intro p hp
    have ⟨tyP, kind⟩ := Operand.ty_place hT hp
    have fine : ∀ {π a}, (∃ κ, π = κ ++ p.path) ∨ π <:+ p.path → At s₁ p.var π a →
        s₁.val a ≠ none ∧ ((P.ty p.var).owned π = false → s₁.val a = some .uninit → Hole P n s a) := fun hπ ha =>
      still_owned H h hi hM m.at (rel_used H hi (hu _ (Operand.place_uses hp).1) hπ) ha (m.val _)
    -- if the variable does not own the place, it is copied
    have none : p.owned P = false → ∀ a, ¬ Hole P n s a := fun ho => hole.resolve_right fun hc => by
      rcases kind with ⟨_, h'⟩ | ⟨h', _⟩
      · rw [Place.owned, h'] at ho; cases ho
      · exact hc p h'
    have up : ∀ {ρ π}, ρ ++ π = p.path → (P.ty p.var).owned π = false → p.owned P = false := fun h₁ h₂ =>
      Bool.eq_false_iff.2 fun h' => by
        rw [Place.owned, ← h₁] at h'; rw [Ty.owned_prefix h'] at h₂; cases h₂
    have good : Good P s₁ p := fun π a ⟨ρ, hρ⟩ _ ha =>
      ⟨(fine (.inr ⟨ρ, hρ⟩) ha).1, fun ho hu => none (up hρ ho) a ((fine (.inr ⟨ρ, hρ⟩) ha).2 ho hu)⟩
    simp only [State.load, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨good.addr he, fun a ha => ⟨fun h' => (fine (.inl ⟨[], rfl⟩) (addr_ok ha)).1 (read_err h'),
      fun v hv => ⟨?_, by simp⟩⟩⟩
    refine check_bad ((m.typed h.typed).tame (Acyclic.mono h.acyclic m.step)) (read_ok.1 hv) (fun κ b hw => ?_) (.all _ _) he
    have f := fine (.inl ⟨κ, rfl⟩) (At.append.2 ⟨a, addr_ok ha, hw.walk⟩)
    refine ⟨f.1, ?_⟩
    cases ho : p.owned P with
    | true => exact .inl (by simp [Place.missing, ho, Bad])
    | false =>
      refine .inr fun hu => none ho b (f.2 (Bool.eq_false_iff.2 fun h' => ?_) hu)
      rw [Place.owned, Ty.owned_prefix h'] at ho; cases ho
  cases o with
  | const => simp [State.operand]
  | copy p =>
    simp only [State.operand, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨load rfl, fun _ _ => by simp⟩
  | move p =>
    simp only [State.operand, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨load rfl, fun ⟨a, v⟩ h' => ⟨?_, fun _ _ => by simp⟩⟩
    rw [write_there (by simp [(load_ok h').2.1])]; simp

theorem rvalue_safe {d : Place} {e : Rvalue} {n' : Node} (hi : P.code n = some (.assign d e n')) {T Td : Ty}
    (hT : e.ty P = some T) (tyD : (P.ty d.var).at d.path = some Td) (mutD : (P.ty d.var).mutable d.path = true)
    (hov : ∀ {p}, e.Takes P p → d.overlaps p = false) {err : Err} (he : Bad err) : s.rvalue P e ≠ .error err := by
  have uses : ∀ {p}, p ∈ e.places → p ∈ (Instr.assign d e n').places := fun h => List.mem_append_left _ h
  by_cases tk : ∃ p, e.Takes P p
  · obtain ⟨p, tk⟩ := tk
    have load := load_safe H h hi (uses tk.places) (fun hπ ha ⟨d', e', n'', hi', _, hc⟩ => by
      cases hi.symm.trans hi'
      exact take_apart H h hi tk hT tyD mutD (hov tk) hπ (List.suffix_refl _) (.inr rfl) ha hc) he
    obtain ⟨rfl, _⟩ := tk
    simp only [State.rvalue, State.expr, State.operand, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨load, fun ⟨a, v⟩ h' => ⟨?_, fun _ _ => by simp⟩⟩
    rw [write_there (by simp [(load_ok h').2.1])]; simp
  have hM : ∀ {p}, e.Moves p → (⟨p, .deep, true⟩ : Access) ∈ (Instr.assign d e n').accesses ∧ p.owned P = true ∧
      ∃ t, (P.ty p.var).at p.path = some t := fun hp => by
    have ⟨h₁, _, h₂, own⟩ := hp.spec hT
    exact ⟨List.mem_append_left _ h₁, own.resolve_right fun h => tk ⟨_, h⟩, h₂⟩
  cases e with
  | make a =>
    have hT : a.ty P = some T := (Rvalue.make_ty hT).resolve_right fun ⟨p, h, ho, _⟩ => tk ⟨p, by rw [h], ho⟩
    refine expr_bad hT h.typed (M := (Rvalue.make a).Moves) (.refl _ _) (fun h => ⟨_, h⟩) fun {π o s₂} ho m => ?_
    obtain ⟨t, ht, _⟩ := ho.type hT
    refine operand_safe H h hi hM ht (fun x hx => uses (ho.uses.1 x hx)) ?_ m he
    cases hm : a.moves with
    | true => exact .inr (Expr.moves_op hm ho)
    | false => exact .inl (no_hole hi (by rintro _ _ _ ⟨⟩; exact hm))
  | input => simp [State.rvalue]
  | ref r w p =>
    simp only [State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨load_safe H h hi (uses (by simp [Rvalue.places])) (fun _ _ => no_hole hi (by simp) _) he, fun _ _ => by simp⟩
  | tag p values =>
    have fine : ∀ {π a} (κ : List Proj), π <:+ κ ++ p.path → At s p.var π a → Fine P s p.var π a := fun κ hπ ha =>
      h.fine (rel_used H hi (uses (by simp [Rvalue.places]))
        ((List.suffix_or_suffix_of_suffix hπ (List.suffix_append ..)).symm.imp_left fun ⟨κ, h⟩ => ⟨κ, h.symm⟩)) ha
        (no_hole hi (by simp) _)
    have key : ∀ (ns : List Int) (κ : List Proj), s.tag P ⟨p.var, κ ++ p.path⟩ ns ≠ .error err := by
      intro ns
      induction ns with
      | nil => intro κ; simp only [State.tag, ne_eq, Except.error.injEq]; rintro rfl; simp [Bad] at he
      | cons n ns ih =>
        intro κ
        cases ns with
        | nil => simp [State.tag]
        | cons m ns =>
          simp only [State.tag, ne_eq, bind_err, not_or, not_exists, not_and]
          refine ⟨Good.addr (p := ⟨p.var, κ ++ p.path⟩) (fun π a hπ _ ha => fine κ hπ ha) he, fun a ha => ⟨fun h' =>
            (fine κ (List.suffix_refl _) (addr_ok ha)).1 (read_err h'), fun v hv => ?_⟩⟩
          split
          · simp
          · exact ih (_ :: κ)
          · simp only [Except.error.injEq]
            rintro rfl; exact (fine κ (List.suffix_refl _) (addr_ok ha)).2 (missing_bad he) (read_ok.1 hv)
          · simp only [Except.error.injEq]; rintro rfl; simp [Bad] at he
    simp only [State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨key values [], fun _ _ => by simp⟩
  | box o =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    simp only [State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    exact ⟨operand_safe H h hi hM hT (fun x hx => uses hx) (.inl (no_hole hi (by simp))) (.refl _ _) he,
      fun _ _ => by simp⟩
  | compute a two =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at hT
    obtain ⟨T', hT, _⟩ := hT
    simp only [State.rvalue, ne_eq, bind_err, not_or, not_exists, not_and]
    refine ⟨?_, fun _ _ => by simp⟩
    refine expr_bad hT h.typed (M := (Rvalue.compute a two).Moves) (.refl _ _) (fun h => ⟨_, h⟩) fun {π o s₂} ho m => ?_
    obtain ⟨t, ht, _⟩ := ho.type hT
    exact operand_safe H h hi hM ht (fun x hx => uses (ho.uses.1 x hx)) (.inl (no_hole hi (by simp))) m he

theorem step_assign {d : Place} {e : Rvalue} {n' : Node} (hi : P.code n = some (.assign d e n'))
    (ht : (Instr.assign d e n').wellTyped P = true) : Safe P n s (step P ⟨n, s⟩) := by
  simp only [Instr.wellTyped, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨⟨mutD, Td, tyD⟩, around⟩, he⟩, tk⟩ := ht
  have tk := fun {p} (h : e.Takes P p) => Rvalue.taken_ok tk h
  rw [tyD, Option.map_some, Option.map_eq_some_iff] at he
  obtain ⟨T, hT, hTd⟩ := he
  have hTd : T.erase = (e.goal Td).erase := hTd
  simp only [step, hi]
  cases hr : s.rvalue P e with
  | error err =>
    simp only [bind, Except.bind, Safe]
    exact fun he => rvalue_safe H h hi hT tyD mutD (fun h => (tk h).1) he hr
  | ok vs =>
    obtain ⟨v, s₁⟩ := vs
    obtain ⟨S', E⟩ := rvalue_eval h.typed hT hr
    have still := fun {y π a} (hr : Rel P n y π) (ha : At s₁ y π a) => still_there H h hi (M := e.Moves)
      (fun hp => have ⟨h₁, h₂, h₃, _⟩ := hp.spec hT; ⟨List.mem_append_left _ h₁, h₂, h₃⟩) (E.old h.typed) hr ha
      (E.val a ((E.old h.typed ha).typed h.typed).1)
    -- the way to `d`
    have used : d.path ≠ [] → ∀ {π}, π <:+ d.path → Rel P n d.var π := fun h₀ _ hπ =>
      rel_used H hi (p := d) (by simp [Instr.places, h₀]) (.inr hπ)
    have gd : Good P s₁ d := by
      intro π a ⟨ν, hν⟩ hl ha
      have := still (used (by rintro h₀; simp [h₀] at hl) ⟨ν, hν⟩) ha
      refine ⟨this.1, fun ho hu => ?_⟩
      rcases this.2 ho hu with ⟨d', e', n'', hi', _, hc⟩ | ⟨p, hp, ho', hb⟩
      · cases hi.symm.trans hi'
        have := (E.old h.typed ha).once h.acyclic (hν ▸ hc)
        subst this
        simp [← hν] at hl
      · have hp := (hp.spec hT).2.2.2.resolve_left (by simp [ho'])
        exact take_apart H h hi hp hT tyD mutD (tk hp).1 (.inl (List.suffix_refl _)) ⟨ν, hν⟩ (.inl (List.suffix_refl _)) hb
          (E.old h.typed ha)
    simp only [bind, Except.bind]
    cases ha : s₁.addr P d.var d.path with
    | error err => simp only [Safe]; exact fun he => gd.addr he ha
    | ok c =>
      have hc := addr_ok ha
      have hw : s₁.val c ≠ none := by
        refine (still ?_ hc).1
        by_cases h₀ : d.path = []
        · exact .inr (by simp [h₀, Ty.owned])
        · exact used h₀ (List.suffix_refl _)
      have goal : e.goal Td = Td ∨ e.goal Td = Td.unfold := by unfold Rvalue.goal; split <;> simp
      have like : (e.goal Td).Like Td := by
        rcases goal with h | h <;> rw [h]
        · exact .refl _
        · exact .unfold _
      have le : TyLe (Le P (mid n)) true T Td := ⟨(Ty.Like.of_eq hTd).trans like, fun π a b ha hb => by
        have hb : (e.goal Td).reg π = some b := by
          rcases goal with h | h <;> rw [h]
          · exact hb
          · rwa [Ty.reg_unfold]
        have := Ty.sub_le (inv := false) hTd (R := Le P (mid n)) (fun a b hab => le_base H hi (by
          have tyD : d.ty P = some Td := tyD
          simp only [Instr.subsets, hT, tyD, List.mem_append]; exact .inl hab)) ha hb
        exact ⟨fun _ => this.1, fun hv => this.2 (.inr hv)⟩⟩
      have A := E.assign H h hi hT tyD mutD le around tk hc hw
      simp only [write_there hw]
      exact ⟨⟨S', A.result⟩, fun hi' F => by cases hi.symm.trans hi'; exact A.filled F⟩

theorem step_drop {p : Place} {n' : Node} (hi : P.code n = some (.drop p n'))
    (ht : (Instr.drop p n').wellTyped P = true) : Safe P n s (step P ⟨n, s⟩) := by
  simp only [Instr.wellTyped, Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at ht
  obtain ⟨⟨mutP, T, tyP⟩, filled⟩ := ht
  have tyP' : (P.ty p.var).at p.path = some T := tyP
  have mutP : (P.ty p.var).mutable p.path = true := mutP
  have hole := no_hole (s := s) hi (by simp)
  have acc : (⟨p, .drop, true⟩ : Access) ∈ (Instr.drop p n').accesses := by simp [Instr.accesses]
  have used : p.path ≠ [] → ∀ {π}, (∃ κ, π = κ ++ p.path) ∨ π <:+ p.path → Rel P n p.var π := fun h₀ =>
    rel_used H hi ((Instr.access_used acc rfl).resolve_left h₀)
  -- what `p` owns counts
  have rel : ∀ {κ}, T.owned κ = true → Rel P n p.var (κ ++ p.path) := by
    intro κ ho
    by_cases h₀ : p.path = []
    · rw [h₀] at tyP' ⊢
      simp only [Ty.at, Option.some.injEq] at tyP'
      exact .inr (by rwa [List.append_nil, tyP'])
    · exact used h₀ (.inl ⟨κ, rfl⟩)
  have rel' : ∀ {y π}, Rel P n' y π → Rel P n y π := fun hr =>
    hr.back H hi (by simp [Instr.succs]) (by simp [Instr.defs])
  have good : Good P s p := fun π a hπ hl ha => h.fine (used (by rintro h₀; simp [h₀] at hl) (.inr hπ)) ha (hole a)
  simp only [step, hi]
  cases ha : s.addr P p.var p.path with
  | error err => simp only [bind, Except.bind, Safe]; exact fun he => good.addr he ha
  | ok c =>
  have hc := addr_ok ha
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h.there (rel (κ := []) rfl) hc)
  suffices fin : ∃ s₁ s₂, s.dropVal s.next v = .ok s₁ ∧ s₁.write c .uninit = .ok s₂ ∧ (∃ S, Inv P n' s₂ S) ∧
      ∀ {m}, Filled P (Refill P n s) m s → Filled P (Refill P n' s₂) ((Instr.drop p n').lack m) s₂ by
    obtain ⟨s₁, s₂, h₁, h₂, inv, fill⟩ := fin
    have inv : Safe P n s (.ok (some ⟨n', s₂⟩)) := ⟨inv, fun hi' F => by cases hi.symm.trans hi'; exact fill F⟩
    cases ho : p.owned P with
    | true => simp only [bind, Except.bind, read_ok.2 hv, if_true, h₁, h₂]; exact inv
    | false =>
      simp only [bind, Except.bind, read_ok.2 hv, Bool.false_eq_true, if_false]
      cases hchk : s.check .gone s.next v with
      | ok _ => simp only [h₁, h₂]; exact inv
      | error err =>
        simp only [Safe]
        refine fun he => check_bad (h.typed.tame h.acyclic) hv (fun κ b hw => ?_) (.all _ _) he hchk
        have ho' := (own_iff h.typed (hc.shape h.typed tyP') hw.walk).2 hw
        have f := h.fine (rel ho') (At.append.2 ⟨c, hc, hw.walk⟩) (hole b)
        refine ⟨f.1, .inr (f.2 (Bool.eq_false_iff.2 fun h' => ?_))⟩
        rw [Place.owned, Ty.owned_prefix h'] at ho; cases ho
  -- whoever is at something that `p` owns went through `p`
  have thru : ∀ {y π κ a}, T.owned κ = true → Walk s c κ a → Rel P n y π → At s y π a →
      ∃ π₀, π = κ ++ π₀ ∧ At s y π₀ c ∧ ((y = p.var ∧ π₀ = p.path) ∨ p.owned P = false) := by
    intro y π κ a ho hw hr hy
    rcases through H hi h acc tyP' mutP hc hw ho (fun κ' hκ => by
      obtain ⟨ν, rfl⟩ := hκ; exact Ty.owned_prefix ho) hr hy with ⟨rfl, rfl⟩ | ⟨h₁, π₀, h₂, h₃⟩
    · exact ⟨_, rfl, hc, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨π₀, h₂, h₃, .inr h₁⟩
  have own : ∀ {κ b}, Own s c κ b → T.owned κ = true := fun hw =>
    (own_iff h.typed (hc.shape h.typed tyP') hw.walk).2 hw
  obtain ⟨tree, owns⟩ := tree_of (h.typed.tame h.acyclic) hv
    ⟨fun hw => h.there (rel (own hw)) (At.append.2 ⟨c, hc, hw.walk⟩), fun {κ₁ κ₂ b} h₁ h₂ => by
      obtain ⟨π₀, e, h₃, _⟩ := thru (own h₂) h₂.walk (rel (own h₁)) (At.append.2 ⟨c, hc, h₁.walk⟩)
      cases hc.once_on h.acyclic h₃ (List.suffix_append κ₁ _) (e ▸ List.suffix_append ..)
      exact List.append_cancel_right e⟩ (.all _ _)
  obtain ⟨s₁, hs, he, hn, hm⟩ := dropVal_spec tree
  have hc₁ : s₁.val c = some v := by
    rcases hm c.block with ⟨h', _⟩ | ⟨_, h'⟩
    · obtain ⟨κ, hw⟩ := owns _ h'
      exact (no_loop h.acyclic (by simp [hv]) hw.walk).elim
    · simpa [State.val, h'] using hv
  have hc₂ : s₁.val c ≠ none := by simp [hc₁]
  refine ⟨s₁, _, hs, write_there hc₂ _, ?_⟩
  have hu' : (s₁.put c .uninit).val c = some .uninit := State.put_val hc₂ _
  -- what still has a value is as before
  have same : ∀ {a}, ¬ (s₁.put c .uninit).empty a → Alike ((s₁.put c .uninit).val a) (s.val a) := by
    intro a ha
    have h₁ := s₁.put_alike (a := c) (b := a) (fun ρ h => ha (h ▸ State.empty_sub (.inr hu') ρ)) .uninit
    rcases hm a.block with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact absurd (.inl (h₁.none_iff.2 (by simp [State.val, h']))) ha
    · refine h₁.trans ?_
      rw [State.val, h', ← State.val]; exact .refl _
  have back : ∀ {y π a}, At (s₁.put c .uninit) y π a → At s y π a := fun ha =>
    ha.mono (fun h => by rw [← he]; exact h) fun hs => hs.alike (same hs.not_empty).symm
  -- what has changed was owned by `p`
  have changed : ∀ {a}, s.val a ≠ none → Alike ((s₁.put c .uninit).val a) (s.val a) ∨
      ∃ κ, T.owned κ = true ∧ Walk s c κ a := by
    intro a hva
    by_cases hac : ∃ ρ, a = c.sub ρ
    · obtain ⟨ρ, rfl⟩ := hac
      have hw := Walk.sub hva
      obtain ⟨u, hu⟩ := hc.walk_typed h.typed tyP' hw
      exact .inr ⟨ρ, Ty.fields_owned hu (State.val_prefix hva).2, hw⟩
    · have h₁ := s₁.put_alike (fun ρ h => hac ⟨ρ, h⟩) .uninit
      rcases hm a.block with ⟨ho, _⟩ | ⟨_, h'⟩
      · -- a part of an owned block
        obtain ⟨κ, hw⟩ := owns _ ho
        have ho := own hw
        have hw := hw.walk
        have ea : a = (⟨a.block, []⟩ : Addr).sub a.path := by simp [Addr.sub]
        have hw' : Walk s c (a.path ++ .deref :: κ) a := Walk.append.2 ⟨_, hw, by
          have := Walk.sub (ea ▸ hva); rwa [← ea] at this⟩
        obtain ⟨u, hu⟩ := hc.walk_typed h.typed tyP' hw'
        obtain ⟨u', hu'⟩ := Ty.at_prefix hu
        rw [Ty.at_append _ hu'] at hu
        refine .inr ⟨_, ?_, hw'⟩
        rw [Ty.owned_append _ hu', ho, Ty.fields_owned hu (State.val_prefix (ea ▸ hva)).2]; rfl
      · refine .inl (h₁.trans ?_)
        rw [State.val, h', ← State.val]; exact .refl _
  -- a place that can still be reached is as before, or at `c`
  have final : ∀ {y π a}, Rel P n' y π → At (s₁.put c .uninit) y π a →
      Alike ((s₁.put c .uninit).val a) (s.val a) ∨ (a = c ∧ ((y = p.var ∧ π = p.path) ∨ p.owned P = false)) := by
    intro y π a hr ha
    rcases changed (h.there (rel' hr) (back ha)) with h' | ⟨κ, ho, hw⟩
    · exact .inl h'
    · obtain ⟨π₀, rfl, h₀, hp⟩ := thru ho hw (rel' hr) (back ha)
      obtain ⟨c', hc', w⟩ := At.append.1 ha
      cases (back hc').det h₀
      obtain ⟨rfl, rfl⟩ := w.stop (.inr hu')
      exact .inr ⟨rfl, by simpa using hp⟩
  have typed₁ : Typed P S s₁ := h.typed.less hn (fun h => by rw [← he]; exact h) fun b =>
    (hm b).imp And.right And.right
  -- a place behind a reference is filled again at once
  have refill : p.owned P = false → Refill P n' (s₁.put c .uninit) c := by
    intro hp
    have hf := filled.resolve_left (by simp [hp])
    unfold Program.filled at hf
    split at hf
    · next q e n'' hi' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨rfl, hmv⟩ := hf
      refine ⟨q, e, n'', hi', hmv, hp, ?_⟩
      -- the way to the place is as before
      have way : ∀ π, π <:+ q.path → ∀ b, At s q.var π b → At (s₁.put c .uninit) q.var π b := by
        intro π
        induction π with
        | nil => rintro _ b ⟨b', hb', h'⟩; exact ⟨b', by rw [← hb']; exact congrFun he _, h'⟩
        | cons σ π ih =>
          intro hπ b hb
          obtain ⟨b₀, hb₀, hs⟩ := At.cons.1 hb
          refine At.cons.2 ⟨b₀, ih ((List.suffix_cons σ π).trans hπ) b₀ hb₀, ?_⟩
          obtain ⟨ν, hν⟩ := hπ
          rcases changed (h.there (used (by rintro h₀; simp [h₀] at hν) (.inr ⟨ν ++ [σ], by simpa using hν⟩)) hb₀) with
            h' | ⟨κ, _, hw⟩
          · exact hs.alike h'
          · exfalso
            have h₁ := At.append.2 ⟨c, hc, hw⟩
            rw [← hν] at h₁
            have := hb₀.once h.acyclic (ρ := κ ++ (ν ++ [σ])) (by simpa using h₁)
            simp at this
      exact way _ (List.suffix_refl _) _ hc
    · cases hf
  have lead := leads H hi (m := n') (by simp [Instr.succs]) h.sure
  refine ⟨⟨S, h.shrink H hi (by simp [Instr.succs]) lead (typed₁.put (hc.shape h.typed tyP') trivial)
    (Acyclic.mono h.acyclic fun hs => hs.alike (same hs.not_empty).symm) s.next 0
    (fun _ ha => .inl ⟨back ha, by simp [Instr.defs], by simp [Instr.kills]⟩)
    (fun _ _ ha => Nat.ne_of_lt (ha.typed h.typed).1) ?_ ?_
    (sure_kept h.sure lead (fun {y π a} hr ha => (final hr ha).symm.imp
      (fun h' => by rw [h'.1]; exact hu') fun h' => ⟨rel' hr, back ha, h'⟩) fun _ h' => (congrFun he _).trans h')⟩,
    fun {m} F => ⟨fun hl => ?_, fun {y π a} ho ha hu => ?_⟩⟩
  · intro y π a hr ha h₀
    rcases final hr ha with h' | ⟨rfl, _⟩
    · exact h.there (rel' hr) (back ha) (h'.none_iff.1 h₀)
    · rw [hu'] at h₀; cases h₀
  · intro y π a hr ha ho hu
    rcases final hr ha with h' | ⟨rfl, hp⟩
    · exact absurd (h.init (rel' hr) (back ha) ho (h'.uninit_iff.1 hu)) (hole a)
    · obtain ⟨q, e, n'', h₁, h₂, _, h₃⟩ := refill (by
        rcases hp with ⟨rfl, rfl⟩ | hp
        · exact ho
        · exact hp)
      exact ⟨q, e, n'', h₁, h₂, h₃⟩
  · show s₁.env _ ≠ none
    rw [he]; exact F.live hl
  · rcases final (.inr ho) ha with h' | ⟨rfl, hp⟩
    · by_cases hw : (⟨y, π⟩ : Place).within p = true
      · -- the way there goes through `c`, where nothing is now
        obtain ⟨rfl, κ, rfl⟩ := Place.within_iff.1 hw
        obtain ⟨c', hc', w⟩ := At.append.1 ha
        cases (back hc').det hc
        obtain ⟨rfl, _⟩ := w.stop (.inr hu')
        exact .inl (.inl rfl)
      · exact .inl (.inr ⟨(F.hole ho (back ha) (h'.uninit_iff.1 hu)).resolve_right (Refill.not hi (by simp) _),
          by simpa using hw⟩)
    · rcases hp with ⟨rfl, rfl⟩ | hp
      · exact .inl (.inl rfl)
      · exact .inr (refill hp)

/-- If the storage of `x` ends here, then no other place that counts is in its block `c`. -/
theorem alone {x : Var} {n' : Node} (hi : P.code n = some (.storageDead x n')) {c : Block} (hx : s.env x = some c)
    {y : Var} {π : List Proj} {a : Addr} (hy : y ≠ x) (hr : Rel P n y π) (ha : At s y π a) : a.block ≠ c := by
  intro hac
  have hc : At s x [] ⟨c, []⟩ := ⟨c, hx, rfl⟩
  have hva := h.there hr ha
  have ea : (⟨c, []⟩ : Addr).sub a.path = a := by rw [← hac]; simp [Addr.sub]
  have hva' : s.val ((⟨c, []⟩ : Addr).sub a.path) ≠ none := by rwa [ea]
  have hd := (State.val_prefix hva').2
  obtain ⟨u, hu⟩ := hc.walk_typed h.typed rfl (Walk.sub hva')
  rcases through H hi h (p := ⟨x, []⟩) (depth := .shallow) (by simp [Instr.accesses]) rfl rfl hc
    (Walk.sub hva') (Ty.fields_owned hu hd) (fun κ' hκ => by
      simp only [Depth.reaches, decide_eq_true_eq]; exact fun h => hd (hκ.subset h)) hr
    (by rw [ea]; exact ha) with ⟨h', _⟩ | ⟨h', _⟩
  · exact hy h'
  · cases h'

/-- The variable `x` loses its value, but keeps its block. The same laws are enough for this as for the end of its
storage. This happens after a panic, with the variable for the result of the call. -/
theorem forget {x : Var} {n' : Node} (hi : P.code n = some (.storageDead x n')) {c : Block} (hx : s.env x = some c)
    (hf : ∀ {y}, (P.sure (Safety.start n')).free y → (P.sure (Safety.start n)).free y) :
    s.write ⟨c, []⟩ .uninit = .ok (s.put ⟨c, []⟩ .uninit) ∧ (∃ S', Inv P n' (s.put ⟨c, []⟩ .uninit) S') ∧
      ∀ {m E}, Filled P (Refill P n s) m s → Filled P E ((Instr.drop ⟨x, []⟩ n').lack m) (s.put ⟨c, []⟩ .uninit) := by
  have hc : At s x [] ⟨c, []⟩ := ⟨c, hx, rfl⟩
  have hw : s.val ⟨c, []⟩ ≠ none := h.there (.inr rfl) hc
  have hu : (s.put ⟨c, []⟩ .uninit).val ⟨c, []⟩ = some .uninit := State.put_val hw _
  have rel : ∀ {y π}, y ≠ x → Rel P n' y π → Rel P n y π := fun hy hr =>
    hr.back H hi (by simp [Instr.succs]) (by simp [Instr.defs, hy])
  have val : ∀ a : Addr, a.block ≠ c → (s.put ⟨c, []⟩ .uninit).val a = s.val a := fun a ha => by
    simp [State.val, State.put, ha]
  -- `x` leads nowhere any more
  have own : ∀ {π a}, At (s.put ⟨c, []⟩ .uninit) x π a → π = [] ∧ a = ⟨c, []⟩ := by
    intro π
    induction π with
    | nil =>
      rintro a ⟨b, hb, h'⟩
      cases hx.symm.trans hb
      exact ⟨rfl, h'.symm⟩
    | cons σ π ih =>
      intro a ha
      obtain ⟨b, hb, hs⟩ := At.cons.1 ha
      obtain ⟨rfl, rfl⟩ := ih hb
      exact absurd (.inr hu) hs.not_empty
  -- the other places were there before
  have step : ∀ {σ a b}, Step (s.put ⟨c, []⟩ .uninit) σ a b → Step s σ a b := fun {σ a b} hs => by
    have hne := hs.not_empty
    refine hs.alike ?_
    by_cases hac : a.block = c
    · have ea : (⟨c, []⟩ : Addr).sub a.path = a := by rw [← hac]; simp [Addr.sub]
      exact absurd (ea ▸ State.empty_sub (.inr hu) a.path) hne
    · rw [val a hac]; exact .refl _
  have back : ∀ {y π a}, At (s.put ⟨c, []⟩ .uninit) y π a → At s y π a := fun ha =>
    ha.mono (s := s) (s' := s.put ⟨c, []⟩ .uninit) (fun h => h) step
  have lead := leads H hi (m := n') (by simp [Instr.succs]) h.sure
  refine ⟨write_there hw _, ⟨S, h.shrink H hi (m := n') (by simp [Instr.succs]) lead (h.typed.put rfl trivial)
    (Acyclic.mono h.acyclic step) c x
    (fun {y π a} hr ha => ?_) (fun {y π a} hr hd ha => ?_) (fun {y π a} hr ha => ?_) (fun {y π a} hr ha ho hv => ?_)
    (sure_kept h.sure lead (fun {y π a} hr ha => ?_) (fun _ h' => h')
      (gone := fun _ hy => h.sure.free (hf hy)))⟩,
    fun F => ⟨F.live, fun {y π a} ho ha hv => ?_⟩⟩
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, rfl⟩ := own ha
      exact .inr ⟨rfl, rfl, rfl, .inr ⟨⟨y, []⟩, rfl, rfl⟩⟩
    · exact .inl ⟨back ha, by simp [Instr.defs, hy], by simp [Instr.kills, Ne.symm hy]⟩
  · have hy : y ≠ x := by simpa [Instr.defs] using hd
    exact alone H h hi hx hy (rel hy hr) ha
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, rfl⟩ := own ha
      rw [hu]; simp
    · have hr := rel hy hr
      rw [val a (alone H h hi hx hy hr (back ha))]; exact h.there hr (back ha)
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, rfl⟩ := own ha
      cases ho
    · have hr := rel hy hr
      rw [val a (alone H h hi hx hy hr (back ha))] at hv
      exact absurd (h.init hr (back ha) ho hv) (no_hole hi (by simp) _)
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, rfl⟩ := own ha
      exact .inl hu
    · have hr := rel hy hr
      rw [val a (alone H h hi hx hy hr (back ha))]
      exact .inr ⟨hr, back ha, .refl _⟩
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, rfl⟩ := own ha
      exact .inl (.inl rfl)
    · rw [val a (alone H h hi hx hy (.inr ho) (back ha))] at hv
      exact .inl (.inr ⟨(F.hole ho (back ha) hv).resolve_right (Refill.not hi (by simp) _), by
        simp [Place.within, hy]⟩)

theorem step_storageDead {x : Var} {n' : Node} (hi : P.code n = some (.storageDead x n')) :
    Safe P n s (step P ⟨n, s⟩) := by
  have rel : ∀ {y π}, y ≠ x → Rel P n' y π → Rel P n y π := fun hy hr =>
    hr.back H hi (by simp [Instr.succs]) (by simp [Instr.defs, hy])
  have lead := leads H hi (m := n') (by simp [Instr.succs]) h.sure
  have shrink := fun {s' S'} => h.shrink H hi (m := n') (s' := s') (S' := S') (by simp [Instr.succs]) lead
  simp only [step, hi]
  cases hx : s.env x with
  | none =>
    have hne : ∀ {y π a}, At s y π a → y ≠ x := by
      rintro y π a ⟨b, hb, _⟩ rfl
      rw [hx] at hb; cases hb
    refine ⟨⟨S, shrink h.typed h.acyclic s.next 0
      (fun _ ha => .inl ⟨ha, by simp [Instr.defs, hne ha], by simp [Instr.kills, (hne ha).symm]⟩)
      (fun _ _ ha => Nat.ne_of_lt (ha.typed h.typed).1) (fun hr ha => h.there (rel (hne ha) hr) ha)
      (fun hr ha ho hu => absurd (h.init (rel (hne ha) hr) ha ho hu) (no_hole hi (by simp) _))
      (sure_kept h.sure lead (fun hr ha => .inr ⟨rel (hne ha) hr, ha, .refl _⟩) (fun _ h' => h')
        (gone := fun he _ => by cases he; exact hx))⟩, fun hi' F => ?_⟩
    cases hi.symm.trans hi'
    exact ⟨fun hl => F.live hl.1, fun ho ha hu => .inl ⟨(F.hole ho ha hu).resolve_right (Refill.not hi (by simp) _), by
      simp [Place.within, hne ha]⟩⟩
  | some c =>
    have hc : At s x [] ⟨c, []⟩ := ⟨c, hx, rfl⟩
    have hw : s.val ⟨c, []⟩ ≠ none := h.there (.inr rfl) hc
    simp only [bind, Except.bind, free_there (State.val_mem hw)]
    let s' : State := { s with
      mem := fun b => if b = c then none else s.mem b, env := fun y => if y = x then none else s.env y }
    have val : ∀ a : Addr, s'.val a = if a.block = c then none else s.val a := fun a => by
      simp only [State.val, s']; split <;> rfl
    have hne : ∀ {y π a}, At s' y π a → y ≠ x := by
      rintro y π a ⟨b, hb, _⟩ rfl; simp [s'] at hb
    have env : ∀ {y b}, s'.env y = some b → s.env y = some b := fun {y b} h => by
      by_cases hy : y = x <;> simp_all [s']
    have step : ∀ {σ a b}, Step s' σ a b → Step s σ a b := fun {σ a b} hs => by
      have hne := hs.not_empty
      refine hs.alike ?_
      rw [val]
      split
      · next hac => exact absurd (.inl (by rw [val, if_pos hac])) hne
      · exact .refl _
    have back : ∀ {y π a}, At s' y π a → At s y π a := fun ha => ha.mono env step
    refine ⟨⟨S, shrink (s' := s') (h.typed.less rfl env fun b => ?_) (Acyclic.mono h.acyclic step) s.next 0
      (fun _ ha => .inl ⟨back ha, by simp [Instr.defs, hne ha], by simp [Instr.kills, (hne ha).symm]⟩)
      (fun _ _ ha => Nat.ne_of_lt (ha.typed h.typed).1) ?_ ?_
      (sure_kept h.sure lead (fun hr ha => ?_) (fun _ h' => ?_)
        (gone := fun he _ => by cases he; simp [s']))⟩, fun hi' F => ?_⟩
    · by_cases hb : b = c
      · exact .inl (by simp [s', hb])
      · exact .inr (by simp [s', hb])
    · intro y π a hr ha h₀
      have hr := rel (hne ha) hr
      have hva := h.there hr (back ha)
      rw [val] at h₀
      split at h₀
      · next hac => exact alone H h hi hx (hne ha) hr (back ha) hac
      · exact hva h₀
    · intro y π a hr ha ho hu
      rw [val] at hu
      split at hu
      · cases hu
      · exact absurd (h.init (rel (hne ha) hr) (back ha) ho hu) (no_hole hi (by simp) _)
    · have hr := rel (hne ha) hr
      rw [val, if_neg (alone H h hi hx (hne ha) hr (back ha))]
      exact .inr ⟨hr, back ha, .refl _⟩
    · simp only [s']; split
      · rfl
      · exact h'
    · cases hi.symm.trans hi'
      refine ⟨fun hl => ?_, fun ho ha hu => ?_⟩
      · show s'.env _ ≠ none
        simp only [s', if_neg hl.2]; exact F.live hl.1
      · have hu : s'.val _ = _ := hu
        rw [val] at hu
        split at hu
        · cases hu
        · exact .inl ⟨(F.hole ho (back ha) hu).resolve_right (Refill.not hi (by simp) _), by simp [Place.within, hne ha]⟩

theorem step_storageLive {x : Var} {n' : Node} (hi : P.code n = some (.storageLive x n')) :
    Safe P n s (step P ⟨n, s⟩) := by
  simp only [step, hi]
  cases hx : s.env x with
  | some c => simp [Safe, Bad]
  | none =>
    let s' : State := { s with
      env := fun y => if y = x then some s.next else s.env y
      mem := fun b => if b = s.next then some .uninit else s.mem b
      next := s.next + 1 }
    have val : ∀ a : Addr, a.block ≠ s.next → s'.val a = s.val a := fun a ha => by simp [State.val, s', ha]
    have new : s'.val ⟨s.next, []⟩ = some .uninit := by simp [State.val, s', Val.at]
    -- `x` is at the new block, all others are where they were
    have back : ∀ {y π a}, At s' y π a → (At s y π a ∧ y ≠ x) ∨ (a = ⟨s.next, []⟩ ∧ y = x ∧ π = []) := by
      intro y π a ha
      induction π generalizing a with
      | nil =>
        obtain ⟨b, hb, h'⟩ := ha
        by_cases hy : y = x
        · simp only [s', hy, if_true, Option.some.injEq] at hb
          exact .inr ⟨by rw [← h', hb], hy, rfl⟩
        · exact .inl ⟨⟨b, by simpa [s', hy] using hb, h'⟩, hy⟩
      | cons σ π ih =>
        obtain ⟨b, hb, hs⟩ := At.cons.1 ha
        rcases ih hb with ⟨h', hy⟩ | ⟨rfl, _⟩
        · refine .inl ⟨At.cons.2 ⟨b, h', hs.alike ?_⟩, hy⟩
          rw [val b (Nat.ne_of_lt (h'.typed h.typed).1)]; exact .refl _
        · exact absurd (.inr new) hs.not_empty
    have rel : ∀ {y π}, y ≠ x → Rel P n' y π → Rel P n y π := fun hy hr =>
      hr.back H hi (by simp [Instr.succs]) (by simp [Instr.defs, hy])
    let S' : Block → Ty := fun b => if b = s.next then (P.ty x).erase else S b
    have old : ∀ b, b < s.next → S' b = S b := fun b h => by simp [S', Nat.ne_of_lt h]
    have lead := leads H hi (m := n') (by simp [Instr.succs]) h.sure
    refine ⟨⟨S', h.shrink H hi (m := n') (s' := s') (S' := S') (by simp [Instr.succs]) lead
      ⟨fun {y b} hy => ?_, fun {b} hb => ?_, fun {b v} hb => ?_⟩ (Acyclic.mono h.acyclic fun {σ a b} hs => ?_) s.next x ?_
      (fun _ _ ha => Nat.ne_of_lt (ha.typed h.typed).1) ?_ ?_
      (sure_kept h.sure lead (fun {y π a} hr ha => ?_) fun {y} hy h' => ?_)⟩, fun hi' F => ?_⟩
    · show b < s.next + 1 ∧ _
      by_cases hyx : y = x
      · simp only [s', hyx, if_true, Option.some.injEq] at hy
        subst hy; exact ⟨by omega, by simp [S', hyx]⟩
      · have hy : s.env y = some b := by simpa [s', hyx] using hy
        have ⟨h₁, h₂⟩ := h.typed.env hy
        exact ⟨by omega, by rw [old b h₁, h₂]⟩
    · have hb : s.next + 1 ≤ b := hb
      simpa [s', show b ≠ s.next by omega] using h.typed.fresh (b := b) (by omega)
    · show Fits S' (s.next + 1) v (S' b)
      by_cases hbn : b = s.next
      · simp only [s', hbn, if_true, Option.some.injEq] at hb
        subst hb; trivial
      · have hb : s.mem b = some v := by simpa [s', hbn] using hb
        have hlt : b < s.next := Nat.lt_of_not_le fun h' => by simp [h.typed.fresh h'] at hb
        rw [old b hlt]; exact (h.typed.fits hb).mono (Nat.le_succ _) old
    · -- from the new block no path goes on
      have ha : a.block ≠ s.next := fun ha => hs.not_empty (by
        have ea : (⟨s.next, []⟩ : Addr).sub a.path = a := by rw [← ha]; simp [Addr.sub]
        exact ea ▸ State.empty_sub (.inr new) a.path)
      exact hs.alike (by rw [val a ha]; exact .refl _)
    · intro y π a _ ha
      rcases back ha with ⟨h', hy⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨h', by simp [Instr.defs, hy], by simp [Instr.kills]⟩
      · exact .inr ⟨rfl, rfl, rfl, .inl hx⟩
    · intro y π a hr ha
      rcases back ha with ⟨h', hy⟩ | ⟨rfl, _⟩
      · rw [val a (Nat.ne_of_lt (h'.typed h.typed).1)]; exact h.there (rel hy hr) h'
      · rw [new]; simp
    · intro y π a hr ha ho hu
      rcases back ha with ⟨h', hy⟩ | ⟨rfl, rfl, rfl⟩
      · rw [val a (Nat.ne_of_lt (h'.typed h.typed).1)] at hu
        exact absurd (h.init (rel hy hr) h' ho hu) (no_hole hi (by simp) _)
      · cases ho
    · rcases back ha with ⟨h', hy⟩ | ⟨rfl, _⟩
      · rw [val a (Nat.ne_of_lt (h'.typed h.typed).1)]; exact .inr ⟨rel hy hr, h', .refl _⟩
      · exact .inl new
    · have hy : y ≠ x := by rintro rfl; exact hy _ rfl
      simpa [s', hy] using h'
    · cases hi.symm.trans hi'
      refine ⟨fun {y} hl => ?_, fun {y π a} ho ha hu => ?_⟩
      · show s'.env y ≠ none
        by_cases hy : y = x
        · simp [s', hy]
        · simp only [s', if_neg hy]; exact F.live (hl.resolve_right hy)
      · rcases back ha with ⟨h', hy⟩ | ⟨rfl, rfl, rfl⟩
        · have hu : s'.val a = _ := hu
          rw [val a (Nat.ne_of_lt (h'.typed h.typed).1)] at hu
          exact .inl (.inr ⟨(F.hole ho h' hu).resolve_right (Refill.not hi (by simp) _), by simp [Place.within, hy]⟩)
        · exact .inl (.inl rfl)

omit H h in
theorem target_mem (cases : List (Int × Node)) (other : Node) (n : Int) :
    target cases other n ∈ cases.map (·.2) ++ [other] := by
  simp only [target]
  cases h : cases.lookup n with
  | none => simp
  | some m =>
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 h
    simp

theorem step_switch {o : Operand} {cs : List (Int × Node)} {b : Node} (hi : P.code n = some (.switch o cs b))
    (ht : (Instr.switch o cs b).wellTyped P = true) : Safe P n s (step P ⟨n, s⟩) := by
  simp only [step, hi]
  have hT : o.ty P = some .int := by simpa [Instr.wellTyped] using ht
  have hole := no_hole (s := s) hi (by simp)
  have hM : ∀ {p}, (∃ π, (Expr.op o).Op π (.move p)) → (⟨p, .deep, true⟩ : Access) ∈ (Instr.switch o cs b).accesses ∧
      p.owned P = true ∧ ∃ t, (P.ty p.var).at p.path = some t := by
    rintro p ⟨π, h'⟩
    cases h'
    have ⟨h₁, h₂⟩ := Operand.ty_place hT (p := p) rfl
    exact ⟨by simp [Instr.accesses, Operand.accesses], (h₂.resolve_right (by simp)).2, _, h₁⟩
  cases hr : s.operand P o with
  | error err =>
    simp only [bind, Except.bind, Safe]
    exact fun he => operand_safe H h hi hM hT (fun _ h => h) (.inl hole) (.refl _ _) he hr
  | ok vs =>
    obtain ⟨v, s₁⟩ := vs
    have m := (Made.op hT h.typed hr).moved
    have key : ∀ n' ∈ (Instr.switch o cs b).succs, (∃ z, v = .int z ∧ target cs b z = n') → Inv P n' s₁ S := by
      rintro n' hn ⟨z, rfl, hz⟩
      have rel : ∀ {y π}, Rel P n' y π → Rel P n y π := fun hr => hr.back H hi hn (by simp [Instr.defs])
      have still := fun {y π a} (hr : Rel P n' y π) (ha : At s₁ y π a) =>
        still_owned H h hi hM m.at (rel hr) ha (m.val a)
      have switch : ∀ {o' cs' b' t}, Instr.switch o cs b = .switch o' cs' b' → o'.places = [⟨t, []⟩] →
          ∃ (c : Block) (z : Int), s.env t = some c ∧ s.val ⟨c, []⟩ = some (.int z) ∧ target cs' b' z = n' := by
        intro o' cs' b' t he ht
        cases he
        have found : ∀ {a}, s.load P ⟨t, []⟩ = .ok (a, .int z) →
            ∃ b' z', s.env t = some b' ∧ s.val ⟨b', []⟩ = some (.int z') ∧ target cs b z' = n' := fun hl => by
          obtain ⟨⟨b', hb', h'⟩, hv, _⟩ := load_ok hl
          cases h'; exact ⟨b', z, hb', hv, hz⟩
        cases o with
        | const => cases ht
        | copy p | move p =>
          simp only [Operand.places, List.cons.injEq, and_true] at ht
          subst ht
          simp only [State.operand, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hr
          first
          | obtain ⟨⟨a, _⟩, hl, rfl, _⟩ := hr; exact found hl
          | obtain ⟨⟨a, _⟩, hl, _, _, rfl, _⟩ := hr; exact found hl
      have lead := leads H hi hn h.sure switch
      refine h.shrink H hi hn lead (m.typed h.typed) (Acyclic.mono h.acyclic m.step) s.next 0
        (fun _ ha => .inl ⟨m.at ha, by simp [Instr.defs], by simp [Instr.kills]⟩)
        (fun _ _ ha => Nat.ne_of_lt (ha.typed h.typed).1) (fun hr ha => (still hr ha).1)
        (fun hr ha ho hu => absurd ((still hr ha).2 ho hu) (hole _))
        (sure_kept h.sure lead (fun {y π a} hr ha => ?_) (fun _ h' => by rw [m.env]; exact h')
          (switch := switch))
      · rcases m.val a with h' | ⟨_, ρ, b, _, _, rfl, hu⟩
        · exact .inr ⟨rel hr, m.at ha, h'⟩
        · rcases State.empty_sub (.inr hu) ρ with h' | h'
          · exact absurd h' (still hr ha).1
          · exact .inl h'
    simp only [bind, Except.bind]
    split
    · refine ⟨⟨S, key _ (target_mem ..) ⟨_, rfl, rfl⟩⟩, fun hi' F => ?_⟩
      cases hi.symm.trans hi'
      refine (F.moved h.separate m.env m.at (fun h => (hM h).2.1) fun _ => m.val _).mono id (fun _ h => ?_)
        fun h => (Refill.not hi (by simp) _ h).elim
      exact h.imp_right fun ⟨_, h⟩ => by cases h; rfl
    · simp [Safe, Bad]

/-- What a variable owns can always be looked at. -/
theorem step_test {p : Place} {a b : Node} (hi : P.code n = some (.test p a b))
    (ht : (Instr.test p a b).wellTyped P = true) : Safe P n s (step P ⟨n, s⟩) := by
  simp only [Instr.wellTyped, Bool.and_eq_true] at ht
  have own : (P.ty p.var).owned p.path = true := ht.1
  have there : ∀ {π c}, π <:+ p.path → At s p.var π c → s.val c ≠ none := fun ⟨ν, hν⟩ hc =>
    h.there (.inr (by rw [← hν] at own; exact Ty.owned_prefix own)) hc
  have good : Good P s p := fun π c hπ _ hc => ⟨there hπ hc, fun ho => by
    obtain ⟨ν, hν⟩ := hπ
    rw [← hν] at own; rw [Ty.owned_prefix own] at ho; cases ho⟩
  have key : ∀ n' ∈ (Instr.test p a b).succs, (n' = a → a ≠ b → s.holds P p = .ok true) → Inv P n' s S := fun n' hn hh => by
    have rel : ∀ {y π}, Rel P n' y π → Rel P n y π := fun hr => hr.back H hi hn (by simp [Instr.defs])
    have lead := leads H hi hn h.sure
    refine h.shrink H hi hn lead h.typed h.acyclic s.next 0
      (fun _ ha => .inl ⟨ha, by simp [Instr.defs], by simp [Instr.kills]⟩)
      (fun _ _ ha => Nat.ne_of_lt (ha.typed h.typed).1) (fun hr ha => h.there (rel hr) ha)
      (fun hr ha ho hu => absurd (h.init (rel hr) ha ho hu) (no_hole hi (by simp) _))
      (sure_kept h.sure lead (fun hr ha => .inr ⟨rel hr, ha, .refl _⟩) (fun _ h' => h') (test := fun he hne => ?_))
    cases he
    intro σ π c v hσ ⟨ν, hν⟩ hc hv
    have hh := hh rfl hne
    simp only [State.holds] at hh
    cases ha : s.addr P p.var p.path with
    | error e => rw [ha] at hh; cases e <;> cases hh
    | ok c' =>
      obtain ⟨c₁, h₁⟩ := At.prefix (hν ▸ addr_ok ha : At s p.var (ν ++ σ :: π) c')
      obtain ⟨c₂, h₂, hs⟩ := At.cons.1 h₁
      cases hc.det h₂
      cases hs with
      | part hs => rw [State.val_sub, hv] at hs; simpa [Val.at] using hs
      | ptr => exact absurd rfl hσ
  simp only [step, hi]
  cases hh : s.holds P p with
  | ok r =>
    refine ⟨⟨S, key _ (by cases r <;> simp [Instr.succs]) fun h₁ h₂ => ?_⟩, fun hi' F => ?_⟩
    · cases r with
      | true => exact hh
      | false => exact absurd h₁.symm h₂
    cases hi.symm.trans hi'
    exact F.mono id (fun _ => id) fun h => (Refill.not hi (by simp) _ h).elim
  | error e =>
    simp only [bind, Except.bind, Safe]
    intro he
    simp only [State.holds] at hh
    cases ha : s.addr P p.var p.path with
    | ok c =>
      simp only [ha, bind_err, reduceCtorEq, and_false, exists_false, or_false] at hh
      exact there (List.suffix_refl _) (addr_ok ha) (read_err hh)
    | error e' =>
      rw [ha] at hh
      have := good.addr (e := e')
      cases e' <;> simp_all [Bad]

theorem step_safe : Safe P n s (step P ⟨n, s⟩) := by
  have wt : ∀ {i}, P.code n = some i → i.wellTyped P = true := fun hi => H.typed hi
  match hi : P.code n with
  | none => simp [step, hi, Safe]
  | some .ret | some (.call ..) | some .resume => simp [step, hi, Safe]
  | some .unreachable => simp [step, hi, Safe, Bad]
  | some (.goto n') =>
    simp only [step, hi]
    have rel : ∀ {y π}, Rel P n' y π → Rel P n y π := fun hr =>
      hr.back H hi (by simp [Instr.succs]) (by simp [Instr.defs])
    have lead := leads H hi (m := n') (by simp [Instr.succs]) h.sure
    refine ⟨⟨S, h.shrink H hi (by simp [Instr.succs]) lead h.typed h.acyclic s.next 0
      (fun _ ha => .inl ⟨ha, by simp [Instr.defs], by simp [Instr.kills]⟩)
      (fun _ _ ha => Nat.ne_of_lt (ha.typed h.typed).1) (fun hr ha => h.there (rel hr) ha)
      (fun hr ha ho hu => absurd (h.init (rel hr) ha ho hu) (no_hole hi (by simp) _))
      (sure_kept h.sure lead (fun hr ha => .inr ⟨rel hr, ha, .refl _⟩) (fun _ h' => h')
        (goto := fun _ => rfl))⟩, fun hi' F => ?_⟩
    cases hi.symm.trans hi'
    exact F.mono id (fun _ => id) fun h => (Refill.not hi (by simp) _ h).elim
  | some (.assign d e n') => exact step_assign H h hi (wt hi)
  | some (.drop p n') => exact step_drop H h hi (wt hi)
  | some (.storageLive x n') => exact step_storageLive H h hi
  | some (.storageDead x n') => exact step_storageDead H h hi
  | some (.switch o a b) => exact step_switch H h hi (wt hi)
  | some (.test p a b) => exact step_test H h hi (wt hi)

end

/-- The invariant holds as long as no variable has a block. -/
theorem start_inv {n : Node} {s : State} {S : Block → Ty} (env : ∀ x, s.env x = none) (mem : ∀ b, s.mem b = none)
    (tagged : ∀ {t p vs}, ¬ (P.sure (Safety.start n)).tagged t p vs) (never : ¬ (P.sure (Safety.start n)).never) :
    Inv P n s S := by
  have val : ∀ a, s.val a = none := fun a => by simp [State.val, mem]
  have acyclic : Acyclic s := fun {a ρ} hw => (hw.stop (.inl (val a))).1
  have no : ∀ {x π a}, ¬ At s x π a := fun ⟨b, hb, _⟩ => by rw [env] at hb; cases hb
  exact ⟨⟨fun h => (by rw [env] at h; cases h), fun _ => mem _, fun h => (by rw [mem] at h; cases h)⟩,
    fun _ h => (no h).elim, fun _ h => (no h).elim, fun _ _ h => (no h).elim, acyclic, fun _ _ _ h => (no h).elim,
    fun _ _ h => (no h).elim, fun h => (tagged h).elim, fun _ => env _, never⟩

/-- A step leads to one of the nodes that the instruction names. -/
theorem step_node {P : Program} {n : Node} {s : State} {c : Instr} (hi : P.code n = some c) {t : Config}
    (h : step P ⟨n, s⟩ = .ok (some t)) : t.node ∈ c.succs := by
  simp only [step, hi] at h
  cases c with
  | assign d e m =>
    simp only [bind_ok, Except.ok.injEq, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact .head _
  | drop p m =>
    simp only [bind_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h <;> simp only [bind_ok, Except.ok.injEq, Option.some.injEq] at h <;>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h <;> exact .head _
  | storageLive x m =>
    simp only at h
    split at h <;> cases h; exact .head _
  | storageDead x m =>
    simp only at h
    split at h
    · cases h; exact .head _
    · simp only [bind_ok, Except.ok.injEq, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact .head _
  | goto m => cases h; exact .head _
  | switch o cs b =>
    simp only [bind_ok] at h
    obtain ⟨⟨v, s₁⟩, _, h⟩ := h
    cases v <;> cases h
    exact target_mem ..
  | test p a b =>
    simp only [bind_ok, Except.ok.injEq, Option.some.injEq] at h
    obtain ⟨r, _, rfl⟩ := h
    cases r <;> simp [Instr.succs]
  | unreachable | call | ret | resume => cases h

end Safety
