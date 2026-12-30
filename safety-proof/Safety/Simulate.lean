/-
# The running program and the systems

`Safety/Calls.lean` splits a call and the end of a function into single instructions with laws. Here it is shown that
a program does the same as these instructions, one after the other, and that the invariant gets from each to the next.
For this the variables of all running functions are put together in one state, with the names of `Safety/Names.lean`
(`join`).

Some of the theorems have a part that begins with `W →`. It is about places without a value: `W` will be the condition that
all functions passed the check of `Safety/Gaps.lean`. Then no more is missing at any moment than what the check says. In the same
way, `V` is the condition that all passed the check of `Safety/Variants.lean`.
`G i` is what it says for level `i`. The levels that are not in use have `Lack.any`.
-/
import Safety.Calls
import Safety.Missing
import Safety.Progress

namespace Safety

/-! ## From one system to another -/

/-- The invariant depends only on what the borrow checker says about variables that have a block, and about the lifetimes
of their functions. Some of the variables may be forgotten on the way. -/
theorem Inv.move {K : Crate} {fn fn' : Nat → Fn} {now now' : Option Instr} {snap snap' : Nat → Snap} {n n' : Node}
    {s s' : State} {S : Block → Ty} (h : Inv (levels K fn now snap) n s S)
    (env : ∀ {v b}, s'.env v = some b → s.env v = some b ∧ ∃ i x, v = enc i x ∧ fn' i = fn i ∧
      (((snap' (start n')).view i).live x → ((snap (start n)).view i).live x) ∧
      ∀ a, ((snap' (start n')).view i).lv a → ((snap (start n)).view i).lv a)
    (mem : s'.mem = s.mem) (next : s'.next = s.next) (hole : ∀ a, ¬ Hole (levels K fn now snap) n s a)
    (le : ∀ {a b}, (snap (start n)).Le a b → (snap' (start n')).Le a b)
    (loans : ∀ {r i l x b}, s'.env (enc i x) = some b → (snap (start n)).In r (enc i l) →
      (snap' (start n')).In r (enc i l))
    (h₀ : (levels K fn now snap).loan 0 = none)
    (sure : (snap' (start n')).sure.Less (snap (start n)).sure := by exact ⟨id, id⟩)
    (tags : ∀ {t p vs}, (snap' (start n')).sure.tagged t p vs → s'.env = s.env := by exact fun _ => rfl)
    (free : ∀ {x}, (snap' (start n')).sure.free x → (snap (start n)).sure.free x ∨ s'.env x = none := by exact .inl)
    (never : (snap' (start n')).sure.never → (snap (start n)).sure.never := by exact id) :
    Inv (levels K fn' now' snap') n' s' S := by
  have val : ∀ a, s'.val a = s.val a := fun a => by simp only [State.val, mem]
  have stp : ∀ {σ a b}, Step s' σ a b ↔ Step s σ a b := fun {σ a b} =>
    ⟨fun h => h.alike (by rw [val]; exact .refl _), fun h => h.alike (by rw [val]; exact .refl _)⟩
  have walk : ∀ {a π b}, Walk s' a π b ↔ Walk s a π b := fun {a π b} => ⟨Walk.mono stp.1, Walk.mono stp.2⟩
  have old : ∀ {x π a}, At s' x π a → At s x π a := fun ⟨b, hb, hw⟩ => ⟨b, (env hb).1, walk.1 hw⟩
  have new : ∀ {x π a ρ c}, At s' x π a → At s x ρ c → At s' x ρ c := fun ⟨b, hb, _⟩ ⟨b', hb', hw⟩ => by
    cases (env hb).1.symm.trans hb'
    exact ⟨b, hb, walk.2 hw⟩
  have ty : ∀ {x b}, s'.env x = some b → (levels K fn' now' snap').ty x = (levels K fn now snap).ty x := by
    intro x b hb
    obtain ⟨_, i, x, rfl, hi, _⟩ := env hb
    simp only [levels, dec_enc, hi]
  have tyAt : ∀ {x π a}, At s' x π a → (levels K fn' now' snap').ty x = (levels K fn now snap).ty x :=
    fun ⟨_, hb, _⟩ => ty hb
  have live : ∀ {x π a}, At s' x π a → Live (levels K fn' now' snap') x (start n') →
      Live (levels K fn now snap) x (start n) := by
    rintro x π a ⟨b, hb, _⟩ hl
    obtain ⟨_, i, x, rfl, _, hi, _⟩ := env hb
    obtain ⟨j, y, hj, hl⟩ := hl
    obtain ⟨rfl, rfl⟩ := enc_inj.1 hj
    exact ⟨i, x, rfl, hi hl⟩
  have known : ∀ {x π a μ}, At s' x π a → Known (levels K fn' now' snap') (start n') x μ →
      Known (levels K fn now snap) (start n) x μ := by
    intro x π a μ ha
    refine Or.imp (live ha) ?_
    rintro ⟨κ, ρ, e, own, h⟩
    refine ⟨κ, ρ, e, by rwa [Place.owned, tyAt ha] at own, fun t ht r hr => ?_⟩
    obtain ⟨j, c, rfl, hl, hc⟩ := h t (by rw [tyAt ha]; exact ht) r hr
    obtain ⟨b, hb, _⟩ := ha
    obtain ⟨_, i, x, rfl, hi, _, hlv⟩ := env hb
    -- the lifetime is one of the function that the variable is from
    have hr := Ty.regions_at ht hr
    rw [(levels_contains i).ty, Ty.map_regions, List.mem_map] at hr
    obtain ⟨c', _, hc'⟩ := hr
    obtain ⟨rfl, rfl⟩ := enc_inj.1 hc'
    exact ⟨i, c', rfl, hlv _ hl, by simpa only [hi] using hc⟩
  have rel : ∀ {x π a}, At s' x π a → Rel (levels K fn' now' snap') n' x π → Rel (levels K fn now snap) n x π :=
    fun ha hr => hr.imp (known ha) fun h => by rwa [tyAt ha] at h
  have der : ∀ {x₁ π₁ a₁ x₂ π₂ a₂}, At s' x₁ π₁ a₁ → At s' x₂ π₂ a₂ →
      Der (levels K fn now snap) (start n) s x₁ π₁ x₂ π₂ →
      Der (levels K fn' now' snap') (start n') s' x₁ π₁ x₂ π₂ := by
    rintro x₁ π₁ a₁ x₂ π₂ a₂ h₁ h₂ ⟨ρ, σ, μ, b, r, w, t, l, L, left, right, at₁, at₂, type, mutable, mem, loan, var, path, kind⟩
    refine ⟨ρ, σ, μ, b, r, w, t, l, L, left, right, new h₁ at₁, new h₂ at₂, ?_, mutable, ?_, ?_, var, path, ?_⟩
    · rwa [tyAt h₁]
    · obtain ⟨i, m, L', rfl, _, rfl⟩ := levels_loan h₀ loan
      obtain ⟨b₂, hb₂, _⟩ := h₂
      subst var
      exact loans hb₂ mem
    · obtain ⟨i, m, L', rfl, hl, rfl⟩ := levels_loan h₀ loan
      obtain ⟨b₂, hb₂, _⟩ := h₂
      subst var
      obtain ⟨_, j, x, hj, hi, _⟩ := env hb₂
      obtain ⟨rfl, _⟩ := enc_inj.1 hj
      rw [loan_ren (levels_contains _), hi, hl]; rfl
    · rw [tyAt h₁]; exact fun hm => (kind hm).imp_right fun hf h => hf (h.less sure)
  refine ⟨⟨fun hb => ?_, fun hb => ?_, fun hb => ?_⟩, fun hr ha => ?_, fun hr ha ho hu => ?_, ?_,
    Acyclic.mono h.acyclic fun hs => hs.alike (by rw [val]; exact .refl _), ?_,
    ⟨fun hk hr ha hv => h.sure.known (sure.known hk) (rel ha hr) (old ha) (val _ ▸ hv), fun ht => ?_, fun hx => ?_,
      fun hn => h.sure.never (never hn)⟩⟩
  · rw [next, ty hb]; exact h.typed.env (env hb).1
  · rw [mem]; exact h.typed.fresh (next ▸ hb)
  · rw [next]; exact h.typed.fits (mem ▸ hb)
  · rw [val]; exact h.there (rel ha hr) (old ha)
  · rw [tyAt ha] at ho
    rw [val] at hu
    exact (hole _ (h.init (rel ha hr) (old ha) ho hu)).elim
  · intro x₁ π₁ x₂ π₂ a h₁ h₂ a₁ a₂ hm
    rw [tyAt a₂] at hm
    rw [tyAt a₁]
    exact (h.order (rel a₁ h₁) (rel a₂ h₂) (old a₁) (old a₂) hm).imp id
      (Or.imp (der a₁ a₂) fun h => ⟨h.1, der a₂ a₁ h.2⟩)
  · intro x₁ π₁ x₂ π₂ a t₁ t₂ κ l₁ l₂ a₁ a₂ hm e₁ e₂
    rw [tyAt a₂] at hm e₂ ⊢
    rw [tyAt a₁] at e₁
    exact (h.types κ (known a₁ l₁) (known a₂ l₂) (old a₁) (old a₂) hm e₁ e₂).mono fun _ _ _ _ _ =>
      ⟨fun _ h => le h, fun _ h => le h⟩
  · have e := tags ht
    have same : ∀ {x π a}, At s x π a → At s' x π a := fun ⟨b, hb, hw⟩ => ⟨b, by rw [e]; exact hb, walk.2 hw⟩
    obtain ⟨b, j, v, hb, hv, hj, h₁, h₂⟩ := h.sure.tagged (sure.tagged ht)
    refine ⟨b, j, v, by rw [e]; exact hb, by rw [val]; exact hv, hj, fun i hi => ?_, fun hj => ?_⟩
    · obtain ⟨a, w, ha, hw⟩ := h₁ i hi; exact ⟨a, w, same ha, by rw [val]; exact hw⟩
    · obtain ⟨a, w, ha, hw⟩ := h₂ hj; exact ⟨a, w, same ha, by rw [val]; exact hw⟩
  · rcases free hx with hx | hx
    · refine Option.eq_none_iff_forall_ne_some.2 fun b hb => ?_
      have := (env hb).1; rw [h.sure.free hx] at this; cases this
    · exact hx

/-- The error `e` is not one of those that the theorem excludes. `W` and `V`: all functions passed the check of
`Safety/Gaps.lean` or of `Safety/Variants.lean`. -/
def Allowed (W V : Prop) (e : Err) : Prop := ¬ Bad e ∧ (W → e ≠ .uninit) ∧ (V → ¬ Odd e)

/-- The invariant between two instructions of a call. -/
def Holds (K : Crate) (fn : Nat → Fn) (T : Snap) (W : Prop) (m : Lack) (s : State) (S : Block → Ty) : Prop :=
  Inv (levels K fn none fun _ => T) 1 s S ∧ (W → Filled (levels K fn none fun _ => T) (fun _ => False) m s)

theorem nothing_at_one {K : Crate} {fn : Nat → Fn} {now : Option Instr} {snap : Nat → Snap} :
    (levels K fn now snap).code 1 = none := by
  have := enc_big (dec 1).1 (dec 1).2
  simp only [levels]
  rw [if_neg (by omega), if_neg (by omega)]

theorem no_hole_at {P : System} {n : Node} {s : State} (h : P.code n = none) (a : Addr) : ¬ Hole P n s a := by
  rintro ⟨_, _, _, h', _⟩; rw [h] at h'; cases h'

theorem no_refill_at {P : System} {n : Node} {s : State} (h : P.code n = none) (a : Addr) : ¬ Refill P n s a := by
  rintro ⟨_, _, _, h', _⟩; rw [h] at h'; cases h'

/-- What the machine gets from one instruction of a call. -/
theorem one_step {K : Crate} {fn : Nat → Fn} {c : Instr} {A B C : Snap} (laws : Laws (one K fn c A B C) 0) {s : State}
    {S : Block → Ty} {W : Prop} {m : Lack} (h₀ : (one K fn c A B C).loan 0 = none) (named : Named s)
    (h : Holds K fn A W m s S) :
    match step (one K fn c A B C) ⟨0, s⟩ with
    | .error e => ¬ Bad e ∧ (A.sure.Enough c → ¬ Odd e)
    | .ok none => True
    | .ok (some t) => t.node = 1 → Named t.st → ∃ S', Holds K fn C W (c.lack m) t.st S' := by
  have inv : Inv (one K fn c A B C) 0 s S := by
    refine Inv.move h.1 (fun hb => ?_) rfl rfl (no_hole_at nothing_at_one) id (fun _ h => h) rfl
    obtain ⟨i, x, rfl⟩ := named hb
    exact ⟨hb, i, x, rfl, rfl, id, fun _ => id⟩
  have fill : W → Filled (one K fn c A B C) (Refill (one K fn c A B C) 0 s) m s := fun w =>
    ⟨(h.2 w).live, fun ho ha hu => ((h.2 w).hole ho ha hu).imp_right False.elim⟩
  have := step_safe laws inv
  have odd := fun {e} (enough : A.sure.Enough c) => step_sure (e := e) laws inv rfl enough
  revert this odd
  rcases step (one K fn c A B C) ⟨0, s⟩ with e | _ | ⟨n, t⟩
  · exact fun h odd => ⟨h, fun enough => odd enough rfl⟩
  · exact fun h _ => h
  · intro this _
    revert this
    rintro ⟨⟨S', h'⟩, keeps⟩ rfl named
    refine ⟨S', Inv.move h' (fun hb => ?_) rfl rfl (no_hole_at nothing_at_one) id (fun _ h => h) h₀, fun w => ?_⟩
    · obtain ⟨i, x, rfl⟩ := named hb
      exact ⟨hb, i, x, rfl, rfl, id, fun _ => id⟩
    · have F := keeps (i := c) rfl (fill w)
      exact ⟨F.live, fun ho ha hu => (F.hole ho ha hu).imp_right (no_refill_at nothing_at_one _)⟩

theorem Snap.sure_way {T : Snap} {i : Nat} {p : Place} (h : (T.view i).sure.Way p) : T.sure.Way (p.ren i) :=
  fun σ π hs hσ => ⟨i, _, rfl, h σ π hs hσ⟩

/-- What is enough for the function on level `k` is enough for all levels together. -/
theorem Snap.sure_enough {T : Snap} {k : Nat} {c : Instr} (h : (T.view k).sure.Enough c) : T.sure.Enough (c.ren k) := by
  have ways : ∀ {ps : List Place}, (∀ p ∈ ps, (T.view k).sure.Way p) → ∀ p ∈ ps.map (Place.ren k), T.sure.Way p := by
    intro ps h _ hp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    exact Snap.sure_way (h p hp')
  cases c with
  | assign d e n => exact ⟨by rw [Rvalue.places_ren]; exact ways h.1, Snap.sure_way h.2⟩
  | drop p n => exact Snap.sure_way h
  | storageLive x n => exact ⟨k, x, rfl, h⟩
  | switch o cs b => exact (by rw [Operand.places_ren]; exact ways h : ∀ p ∈ (o.ren k).places, T.sure.Way p)
  | unreachable => exact h
  | _ => trivial

/-- The variable `x` loses its value. This needs the laws of `storageDead`. -/
theorem one_forget {K : Crate} {fn : Nat → Fn} {x : Var} {A B C : Snap}
    (laws : Laws (one K fn (.storageDead x 1) A B C) 0) (free : ∀ {y}, C.sure.free y → A.sure.free y) {s : State}
    {S : Block → Ty} {W : Prop} {m : Lack} (named : Named s) (h : Holds K fn A W m s S) {b : Block} (hx : s.env x = some b) :
    s.write ⟨b, []⟩ .uninit = .ok (s.put ⟨b, []⟩ .uninit) ∧
      ∃ S', Holds K fn C W ((Instr.drop ⟨x, []⟩ 1).lack m) (s.put ⟨b, []⟩ .uninit) S' := by
  have inv : Inv (one K fn (.storageDead x 1) A B C) 0 s S := by
    refine Inv.move h.1 (fun hb => ?_) rfl rfl (no_hole_at nothing_at_one) id (fun _ h => h) rfl
    obtain ⟨i, x, rfl⟩ := named hb
    exact ⟨hb, i, x, rfl, rfl, id, fun _ => id⟩
  obtain ⟨hw, ⟨S', h'⟩, keeps⟩ := forget laws inv rfl hx free
  refine ⟨hw, S', Inv.move h' (fun hb => ?_) rfl rfl (no_hole_at nothing_at_one) id (fun _ h => h) rfl, fun w => ?_⟩
  · obtain ⟨i, x, rfl⟩ := named hb
    exact ⟨hb, i, x, rfl, rfl, id, fun _ => id⟩
  · have F := keeps (m := m) (E := fun _ => False)
      ⟨(h.2 w).live, fun ho ha hu => ((h.2 w).hole ho ha hu).imp_right False.elim⟩
    exact ⟨F.live, F.hole⟩

/-! ## The variables of the next function -/

theorem alloc_holds {K : Crate} {fn : Nat → Fn} {T : Snap} (i : Nat)
    (laws : ∀ x, Laws (one K fn (.storageLive (enc i x) 1) T T T) 0) {W : Prop} {G : Nat → Lack}
    (E : Nat → Var → Option Block) (xs : List Var) :
    ∀ {ys : List Var} {t : State} {S : Block → Ty}, xs.Nodup → (∀ x ∈ xs, t.env x = none) →
    Holds K fn T W (lacks (put G i (.fresh ys))) (join E i t) S →
    ∃ S', Holds K fn T W (lacks (put G i (.fresh (xs.reverse ++ ys)))) (join E i (xs.foldl State.alloc t)) S' := by
  induction xs with
  | nil => intro ys t S _ _ h; exact ⟨S, h⟩
  | cons x xs ih =>
    intro ys t S nd free h
    have ⟨hx, nd⟩ := List.nodup_cons.1 nd
    have run : step (one K fn (.storageLive (enc i x) 1) T T T) ⟨0, join E i t⟩ =
        .ok (some ⟨1, join E i (t.alloc x)⟩) := by
      show (match (join E i t).env (enc i x) with
        | some _ => .error .invalid
        | none => .ok (some ⟨1, (join E i t).alloc (enc i x)⟩) : Except Err (Option Config)) = _
      rw [join_env, put_same, free x (.head _), join_alloc]
    have := one_step (laws x) rfl (join_named E i t) h
    rw [run] at this
    obtain ⟨S', h⟩ := this rfl (join_named E i _)
    rw [List.reverse_cons, List.append_assoc]
    refine ih (ys := x :: ys) nd (fun y hy => ?_) ⟨h.1, fun w => ?_⟩
    · simp only [State.alloc]
      rw [if_neg (by rintro rfl; exact hx hy)]
      exact free y (.tail _ hy)
    · refine (h.2 w).change (join_named E i _) (fun {y} hy => ?_) (fun {q} h => ?_)
        (fun hj h => .inl (lacks_live.2 (by rw [put_other _ _ hj]; exact h))) fun {j q} hj h => ?_
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr rfl
        · exact .inl (lacks_live.2 (by rw [put_same]; exact hy))
      · rcases h with h | ⟨h, _⟩
        · cases (Place.ren_inj (i := i) (q := ⟨x, []⟩)).1 h; exact ⟨rfl, .head _⟩
        · have h := lacks_hole.1 h
          rw [put_same] at h; exact ⟨h.1, .tail _ h.2⟩
      · have h := lacks_hole.1 (h.resolve_left fun h => Place.ren_ne (q := ⟨x, []⟩) hj h).1
        rwa [put_other _ _ hj] at h

theorem Fn.alwaysLive_nodup (F : Fn) : F.alwaysLive.Nodup := List.nodup_range.filter _

/-- A function that has its storage and its arguments begins to run. -/
theorem begin_holds {K : Crate} {fn : Nat → Fn} {k : Nat} {T : Snap} {L : Region → Region → Prop}
    (E : Nat → Var → Option Block) {t : State} {S : Block → Ty} {W : Prop} {m : Lack}
    (h : Holds K fn (T.push k ((fn k).entering K) L) W m (join E k t) S)
    (vars : ∀ x, x ∉ (fn k).alwaysLive → t.env x = none) : Inv (running K fn k T L) (enc k 0) (join E k t) S ∧
      (W → Filled (running K fn k T L) (Refill (running K fn k T L) (enc k 0) (join E k t)) m (join E k t)) := by
  have more : ∀ {a b}, ((fn k).entering K).le a b → ((fn k).view K (start 0)).le a b := by
    intro a b h
    cases (show a = b from h)
    exact View.refl _ _
  obtain ⟨never, known, tagged, free⟩ := (fn k).sure_start
  have top : ((T.push k ((fn k).view K (start 0)) L).view k).sure = (fn k).sure 0 := by rw [Snap.push_view_same, Fn.view_sure]
  have other : ∀ {i}, i ≠ k → (T.push k ((fn k).view K (start 0)) L).view i = (T.push k ((fn k).entering K) L).view i :=
    fun hi => by rw [Snap.push_view hi, Snap.push_view hi]
  refine ⟨Inv.move h.1 (fun {v b} hb => ?_) rfl rfl (no_hole_at nothing_at_one) (fun h => ?_) (fun _ h => ?_) rfl ?_
    (fun _ => rfl) ?_ ?_, fun w => ⟨(h.2 w).live, fun ho ha hu => ((h.2 w).hole ho ha hu).imp_right False.elim⟩⟩
  · obtain ⟨i, x, rfl⟩ := join_named _ _ _ hb
    refine ⟨hb, i, x, rfl, rfl, ?_⟩
    simp only [point_start]
    by_cases hi : i = k
    · subst hi; rw [Snap.push_view_same, Snap.push_view_same]; exact ⟨id, fun _ _ => trivial⟩
    · rw [Snap.push_view hi, Snap.push_view hi]; exact ⟨id, fun _ => id⟩
  · simp only [point_start]
    exact Snap.Le.mono (T := T.push k ((fn k).entering K) L) (push_le (V := (fn k).entering K) more) id h
  · simp only [point_start]
    exact Snap.In.mono (T := T.push k ((fn k).entering K) L) (push_le (V := (fn k).entering K) more) id
      (push_src (V := (fn k).entering K) fun h => h.elim) h
  -- nothing is known about the new function, except that most of its variables have no storage
  · simp only [point_start]
    refine ⟨fun ⟨i, p, e, hp⟩ => ?_, fun ⟨i, t, p, e, e', ht⟩ => ?_⟩
    · by_cases hi : i = k
      · subst hi; rw [top] at hp; exact (known hp).elim
      · rw [other hi] at hp; exact ⟨i, p, e, hp⟩
    · by_cases hi : i = k
      · subst hi; rw [top] at ht; exact (tagged ht).elim
      · rw [other hi] at ht; exact ⟨i, t, p, e, e', ht⟩
  · simp only [point_start]
    rintro _ ⟨i, x, rfl, hx⟩
    by_cases hi : i = k
    · subst hi; rw [top] at hx; rw [join_env, put_same]; exact .inr (vars x (free hx))
    · rw [other hi] at hx; exact .inl ⟨i, x, rfl, hx⟩
  · simp only [point_start]
    rintro ⟨i, hi⟩
    by_cases h' : i = k
    · subst h'; rw [top] at hi; exact (never hi).elim
    · rw [other h'] at hi; exact ⟨i, hi⟩

/-- When a function begins, only those variables have storage that always have it. -/
theorem alloc_env {x : Var} (xs : List Var) : ∀ {t : State}, x ∉ xs → (xs.foldl State.alloc t).env x = t.env x := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons y ys ih =>
    intro t hx
    simp only [List.mem_cons, not_or] at hx
    rw [List.foldl_cons, ih hx.2]
    simp [State.alloc, hx.1]

theorem pass_env {P : Program} {env : Var → Option Block} (os : List Operand) : ∀ {s t : State} {x : Var},
    s.pass P env os x = .ok t → t.env = s.env := by
  induction os with
  | nil => intro s t x h; cases h; rfl
  | cons o os ih =>
    intro s t x h
    simp only [State.pass, bind_ok] at h
    obtain ⟨⟨v, t'⟩, _, h⟩ := h
    simp only at h
    split at h
    · cases h
    · simp only [bind_ok] at h
      obtain ⟨t'', _, h⟩ := h
      exact ih (s := { t'' with env := s.env }) h

section calls
variable {K : Crate} {fn : Nat → Fn} {k : Nat} {T : Snap} {L : Region → Region → Prop} {n : Node}
  {d : Var} {f : Nat} {ρ : List Region} {args : List Operand} {next : Node} {unwind : Option Node}
  (H : Calling K fn k T L n d f ρ args next unwind)
include H

/-- The parameters get their arguments, one after the other. `E k` has the variables of the caller. -/
theorem pass_holds (E : Nat → Var → Option Block) {W V : Prop} (hV : V → ∀ o ∈ args, ∀ p ∈ o.places, ((fn k).sure n).Way p)
    {G : Nat → Lack} (os : List Operand) :
    ∀ {j : Nat} {t : State} {S : Block → Ty} {g g' : Gaps}, args.drop j = os → (W → g.args os = some g') →
    Holds K fn (entry K fn k T L n ρ) W (lacks (put (put G k g.lack) (k + 1) ((fn (k + 1)).params j)))
      (join E (k + 1) t) S →
    match State.pass ((fn k).program K) (E k) t os (j + 1) with
    | .error e => Allowed W V e
    | .ok t' => ∃ S', Holds K fn (entry K fn k T L n ρ) W
        (lacks (put (put G k g'.lack) (k + 1) ((fn (k + 1)).params (j + os.length)))) (join E (k + 1) t') S' := by
  induction os with
  | nil => intro j t S g g' _ hg h; exact ⟨S, h.1, fun w => by cases hg w; exact h.2 w⟩
  | cons o os ih =>
    intro j t S g g' ho hg h
    obtain ⟨g₁, hg₁⟩ : ∃ g₁, W → g.operand o = some g₁ ∧ g₁.args os = some g' := by
      by_cases w : W
      · have := hg w
        simp only [Gaps.args, Option.bind_eq_bind, Option.bind_eq_some_iff] at this
        obtain ⟨g₁, h⟩ := this
        exact ⟨g₁, fun _ => h⟩
      · exact ⟨g, fun h => absurd h w⟩
    have hj : args[j]? = some o := by
      rw [← List.head?_drop, ho]; rfl
    have rest : args.drop (j + 1) = os := by
      rw [← List.tail_drop, ho]; rfl
    have con := one_contains (K := K) (fn := fn) (c := .assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1)
      (A := entry K fn k T L n ρ) (B := entry K fn k T L n ρ) (C := entry K fn k T L n ρ) k
    have named : ∀ {s : State}, s.env = E k → join (put E (k + 1) t.env) k s = join E (k + 1) { s with env := t.env } :=
      fun h => join_swap E k (by omega) t.env h
    have e : join E (k + 1) t = join (put E (k + 1) t.env) k { t with env := E k } :=
      (named (s := { t with env := E k }) rfl).symm
    -- nothing that the argument needs is missing, and there is storage for the parameter
    have ready : W → { t with env := E k }.operand ((fn k).program K) o ≠ .error .uninit := fun w h' => by
      have wt := (arg_laws H hj).typed rfl
      simp only [Instr.wellTyped, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at wt
      obtain ⟨⟨⟨_, _, tyD⟩, _⟩, wt⟩ := wt
      rw [tyD, Option.map_some, Option.map_eq_some_iff] at wt
      obtain ⟨T₁, hT, _⟩ := wt
      have F : Filled (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1) (entry K fn k T L n ρ)
          (entry K fn k T L n ρ) (entry K fn k T L n ρ)) (fun _ => False)
          (lacks (put (put G k g.lack) (k + 1) ((fn (k + 1)).params j))) (join E (k + 1) t) := ⟨(h.2 w).live, (h.2 w).hole⟩
      have typed : Typed (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1) (entry K fn k T L n ρ)
          (entry K fn k T L n ρ) (entry K fn k T L n ρ)) S (join E (k + 1) t) :=
        ⟨h.1.typed.env, h.1.typed.fresh, h.1.typed.fits⟩
      have := F.operand (k := k) (g := g) (by rw [put_other _ _ (by omega), put_same]) typed hT (hg₁ w).1
        fun _ _ _ _ _ _ _ => id
      rw [e, operand_ren con, h'] at this
      exact this rfl
    have room : W → t.env (j + 1) ≠ none := fun w => by
      have := (h.2 w).live (x := enc (k + 1) (j + 1)) (lacks_live.2 (by
        rw [put_same]
        refine Fn.param_live H.callee.typed ?_
        have h₁ := congrArg List.length H.typed.2.1
        have h₂ := (List.getElem?_eq_some_iff.1 hj).1
        simp only [List.length_map] at h₁; omega))
      rwa [join_env, put_same] at this
    have run : step (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1) (entry K fn k T L n ρ)
        (entry K fn k T L n ρ) (entry K fn k T L n ρ)) ⟨0, join E (k + 1) t⟩ = (do
          let (v, s) ← { t with env := E k }.operand ((fn k).program K) o
          match t.env (j + 1) with
          | none => .error .uninit
          | some b => .ok (some ⟨1, join E (k + 1) { (← s.write ⟨b, []⟩ v) with env := t.env }⟩)) := by
      rw [e]
      show (do
        let (v, s) ← (join (put E (k + 1) t.env) k { t with env := E k }).operand _ (o.ren k)
        let a ← (match s.env (enc (k + 1) (j + 1)) with
          | none => .error .uninit
          | some b => .ok ⟨b, []⟩ : Except Err Addr)
        let s ← s.write a v
        (.ok (some ⟨1, s⟩) : Except Err (Option Config))) = _
      rw [operand_ren con]
      cases hs : { t with env := E k }.operand ((fn k).program K) o with
      | error e => rfl
      | ok vs =>
        obtain ⟨v, s⟩ := vs
        have he : s.env = E k := State.operand_env hs
        simp only [Except.map, bind, Except.bind, join_env]
        rw [put_other _ _ (by omega : k + 1 ≠ k), put_same]
        cases t.env (j + 1) with
        | none => rfl
        | some b =>
          simp only [join_write]
          cases hw : s.write ⟨b, []⟩ v with
          | error e => rfl
          | ok s' => simp only [Except.map]; rw [named ((State.write_env hw).trans he)]
    have := one_step (arg_laws H hj) rfl (join_named E (k + 1) t) h
    rw [run] at this
    have enough : V → (entry K fn k T L n ρ).sure.Enough (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1) := fun v => by
      refine ⟨fun q hq => ?_, .nil⟩
      have hq : q ∈ (o.ren k).places := hq
      rw [Operand.places_ren, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      refine Snap.sure_way fun σ π hs hσ => ?_
      rw [entry, Snap.push_view (by omega), below, Snap.push_view_same]
      exact hV v o (List.mem_of_getElem? hj) p hp σ π hs hσ
    simp only [State.pass]
    revert this ready room
    cases { t with env := E k }.operand ((fn k).program K) o with
    | error e => exact fun ready _ h => ⟨h.1, fun w he => ready w (by rw [he]), fun v => h.2 (enough v)⟩
    | ok vs =>
      obtain ⟨v, s⟩ := vs
      simp only [bind, Except.bind]
      cases t.env (j + 1) with
      | none => exact fun _ room h => ⟨h.1, fun w => absurd rfl (room w), fun v => h.2 (enough v)⟩
      | some b =>
        simp only
        cases hw : s.write ⟨b, []⟩ v with
        | error e => exact fun _ _ h => ⟨h.1, fun _ he => write_uninit (by rw [hw, he]), fun v => h.2 (enough v)⟩
        | ok s' =>
          intro _ _ this
          obtain ⟨S', h⟩ := this rfl (join_named _ _ _)
          rw [show j + (o :: os).length = j + 1 + os.length by simp only [List.length_cons]; omega]
          refine ih rest (fun w => (hg₁ w).2) ⟨h.1, fun w => ?_⟩
          have holes := Gaps.operand_holes (hg₁ w).1
          have moves : ∀ {i} {q : Place}, (Rvalue.make (.op (o.ren k))).Moves (q.ren i) → i = k ∧ o = .move q := by
            intro i q h
            obtain ⟨q', hq, π, h⟩ := Rvalue.moves_ren (e := .make (.op o)) h
            cases h
            by_cases hi : i = k
            · subst hi; exact ⟨rfl, by rw [Place.ren_inj.1 hq]⟩
            · exact (Place.ren_ne hi hq).elim
          refine (h.2 w).change₂ (join_named _ _ _) (fun {x} hl => lacks_live.2 ?_) (fun {q} ⟨h, _⟩ => ?_)
            (fun {x} hl => lacks_live.2 ?_) (fun {q} ⟨h, hw⟩ => ?_) (fun hi hi' hl => lacks_live.2 ?_)
            fun {i q} hi hi' ⟨h, _⟩ => ?_
          · rw [put_other _ _ (by omega), put_same]
            show g.live.testBit x = true
            rw [← holes.1]; exact hl
          · refine holes.2 (h.imp (fun h => ?_) fun h => (moves h).2)
            have h := lacks_hole.1 h
            rwa [put_other _ _ (by omega), put_same] at h
          · rw [put_same]; exact hl
          · have h := lacks_hole.1 (h.resolve_right fun h => by have := (moves h).1; omega)
            rw [put_same] at h
            obtain ⟨h₁, h₂, h₃⟩ := h
            refine ⟨h₁, h₂, h₃.imp_right fun h => ?_⟩
            have : q.var ≠ j + 1 := fun h' => by
              have := (Place.within_ren (i := k + 1) (q := q) (p := ⟨j + 1, []⟩)).symm.trans hw
              simp [Place.within, h'] at this
            exact Nat.lt_of_le_of_ne h (Ne.symm this)
          · rw [put_other _ _ hi', put_other _ _ hi]; exact hl
          · have h := lacks_hole.1 (h.resolve_right fun h => hi (moves h).1)
            rwa [put_other _ _ hi', put_other _ _ hi] at h

/-- The storage of a function is freed. -/
theorem leave_holds {to : Node} (tagged : ∀ {t p vs}, ¬ (after K fn k T L to).sure.tagged t p vs)
    (E : Nat → Var → Option Block) {W V : Prop} {G : Nat → Lack} (xs : List Var) :
    ∀ {t : State} {S : Block → Ty},
    Holds K fn (after K fn k T L to) W (lacks (put G (k + 1) .any)) (join E (k + 1) t) S →
    match t.leave xs with
    | .error e => Allowed W V e
    | .ok t' => ∃ S', Holds K fn (after K fn k T L to) W (lacks (put G (k + 1) .any)) (join E (k + 1) t') S' := by
  induction xs with
  | nil => intro t S h; exact ⟨S, h⟩
  | cons x xs ih =>
    intro t S h
    -- what is said about the other levels stays as it is
    have still : ∀ {s}, Named s → Filled (levels K fn none fun _ => after K fn k T L to) (fun _ => False)
        ((Instr.storageDead (enc (k + 1) x) 1).lack (lacks (put G (k + 1) .any))) s →
        Filled (levels K fn none fun _ => after K fn k T L to) (fun _ => False) (lacks (put G (k + 1) .any)) s := by
      intro s named F
      refine F.change named (fun h => h.elim) (fun _ => trivial) (fun hi h => ⟨lacks_live.2 ?_, fun h' => ?_⟩)
        fun hi h => ?_
      · rw [put_other _ _ hi]; exact h
      · exact hi (enc_inj.1 h').1
      · have h := lacks_hole.1 h.1
        rwa [put_other _ _ hi] at h
    have run : step (one K fn (.storageDead (enc (k + 1) x) 1) (after K fn k T L to) (after K fn k T L to)
        (after K fn k T L to)) ⟨0, join E (k + 1) t⟩ = (match t.env x with
          | none => .ok (some ⟨1, join E (k + 1) t⟩)
          | some b => do
            let s ← t.free b
            .ok (some ⟨1, join E (k + 1) { s with env := fun y => if y = x then none else s.env y }⟩)) := by
      show (match (join E (k + 1) t).env (enc (k + 1) x) with
        | none => .ok (some ⟨1, join E (k + 1) t⟩)
        | some b => do
          let s ← (join E (k + 1) t).free b
          .ok (some ⟨1, { s with env := fun y => if y = enc (k + 1) x then none else s.env y }⟩) :
            Except Err (Option Config)) = _
      rw [join_env, put_same]
      cases t.env x with
      | none => rfl
      | some b =>
        simp only [join_free]
        cases t.free b with
        | error e => rfl
        | ok s => simp only [Except.map, bind, Except.bind, join_forget]
    have := one_step (dead_laws H x tagged) rfl (join_named E (k + 1) t) h
    rw [run] at this
    simp only [State.leave]
    revert this
    cases t.env x with
    | none =>
      intro this
      obtain ⟨S', h⟩ := this rfl (join_named _ _ _)
      exact ih ⟨h.1, fun w => still (join_named _ _ _) (h.2 w)⟩
    | some b =>
      simp only [bind, Except.bind]
      cases hs : t.free b with
      | error e => exact fun h => ⟨h.1, fun _ he => free_uninit (by rw [hs, he]), fun _ => h.2 trivial⟩
      | ok s =>
        intro this
        obtain ⟨S', h⟩ := this rfl (join_named _ _ _)
        simp only [State.free_env hs] at h
        exact ih ⟨h.1, fun w => still (join_named _ _ _) (h.2 w)⟩

/-- **A call.** If the invariant holds at a call, then it holds at the start of the function that is called, or its
storage and arguments end in an error that the theorem allows. -/
theorem call_step {fn₀ : Nat → Fn} (hfn : ∀ i, i ≤ k → fn₀ i = fn i) {E : Nat → Var → Option Block}
    (hE : ∀ i, k < i → ∀ x, E i x = none) {s : State} {S : Block → Ty}
    (inv : Inv (running K fn₀ k T L) (enc k n) (join E k s) S) {W V : Prop} {G : Nat → Lack} {g g' : Gaps}
    (hg : W → g.args args = some g') (hV : V → ((fn k).sure n).Enough (.call d f ρ args next unwind))
    (fill : W → Filled (running K fn₀ k T L) (Refill (running K fn₀ k T L) (enc k n) (join E k s))
      (lacks (put G k g.lack)) (join E k s)) :
    match ((fn (k + 1)).enter s).pass ((fn k).program K) s.env args 1 with
    | .error e => Allowed W V e
    | .ok t => ∃ S', Inv (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) 0)
        (join (put E k s.env) (k + 1) t) S' ∧
        (W → Filled (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ))
          (Refill (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) 0)
            (join (put E k s.env) (k + 1) t))
          (lacks (put (put G k g'.lack) (k + 1) (fn (k + 1)).gaps.lack)) (join (put E k s.env) (k + 1) t)) := by
  have hk := hfn k (Nat.le_refl k)
  have code : (running K fn₀ k T L).code (enc k n) = some .ret := by
    rw [(running_contains k).code]
    simp [Fn.program, hk, H.code, Instr.ren]
  -- only variables up to level `k` have a block
  have block : ∀ {v b}, (join E k s).env v = some b → ∃ i x, v = enc i x ∧ i ≤ k := by
    intro v b hb
    obtain ⟨i, x, rfl⟩ := join_named E k s hb
    refine ⟨i, x, rfl, Nat.le_of_not_lt fun hi => ?_⟩
    rw [join_env, put_other _ _ (by omega), hE i hi] at hb
    cases hb
  -- before the call
  have h₁ : Holds K fn (T.push k ((fn k).view K (start n)) L) W (lacks (put G k g.lack)) (join E k s) S := by
    have sub : (T.push k ((fn k).view K (start n)) L).sure.Sub
        (T.push k ((fn₀ k).view K (point (start (enc k n)))) L).sure := by rw [point_start, hk]; exact .refl _
    refine ⟨Inv.move inv (fun hb => ?_) rfl rfl (no_hole code (by simp)) (fun h => ?_) (fun _ h => ?_) rfl sub.toLess
      (fun _ => rfl) (fun h => .inl (sub.free h)) sub.never, fun w => ?_⟩
    · obtain ⟨i, x, rfl, hi⟩ := block hb
      refine ⟨hb, i, x, rfl, (hfn i hi).symm, ?_⟩
      simp only [point_start, hk]; exact ⟨id, fun _ => id⟩
    · simpa only [point_start, hk] using h
    · simpa only [point_start, hk] using h
    · refine Filled.move (fill w) (join_named _ _ _) rfl (fun {i x b} hb => ⟨hb, ?_⟩)
        (fun h => (fill w).live (lacks_live.2 h)) (fun _ h => lacks_hole.1 h) (Refill.not code (by simp) _)
      obtain ⟨i', x', h, hi⟩ := block hb
      obtain ⟨rfl, rfl⟩ := enc_inj.1 h
      exact (hfn i hi).symm
  -- the caller waits
  have h₂ : ∃ S₂, Holds K fn (below K fn k T L n) W (lacks (put G k g.lack)) (join E k s) S₂ := by
    have := one_step (goto_laws H) rfl (join_named E k s) h₁
    exact this rfl (join_named E k s)
  obtain ⟨S₂, h₂⟩ := h₂
  have wait := H.wait
  -- a new level, still without variables
  have h₃ : Holds K fn (entry K fn k T L n ρ) W (lacks (put (put G k g.lack) (k + 1) (.fresh [])))
      (join (put E k s.env) (k + 1) { s with env := fun _ => none }) S₂ := by
    have view : ∀ {i a b}, ((below K fn k T L n).view i).le a b → ((entry K fn k T L n ρ).view i).le a b := by
      intro i a b h
      by_cases hi : i = k + 1
      · subst hi
        rw [wait.free (Nat.le_refl _)] at h
        rw [entry, Snap.push_view_same]; exact h
      · rwa [entry, Snap.push_view hi]
    have links : ∀ {i a u}, (below K fn k T L n).link i a u → (entry K fn k T L n ρ).link i a u := by
      intro i a u h
      rw [entry, Snap.push_link, if_neg (by have := wait.link h; omega)]; exact h
    have sub : (entry K fn k T L n ρ).sure.Sub (below K fn k T L n).sure := Snap.sure_sub fun i => by
      by_cases hi : i = k + 1
      · subst hi; rw [entry_sure]; exact Sure.nothing_sub _
      · rw [entry, Snap.push_view hi]; exact .refl _
    refine ⟨Inv.move h₂.1 (fun {v b} hb => ?_) rfl rfl (no_hole_at nothing_at_one)
      (fun h => Snap.Le.mono view links h) (fun {r i l x b} _ h => Snap.In.mono view links (fun {i b} h => ?_) h) rfl
      sub.toLess (fun h => (entry_tagged H h).elim) (fun h => .inl (sub.free h)) sub.never,
      fun w => Filled.move (h₂.2 w) (join_named _ _ _) rfl (fun {i x b} hb => ⟨?_, rfl⟩) (fun {i x} h => ?_)
        (fun {i q b} hb h => ?_) id⟩
    · obtain ⟨i, x, rfl⟩ := join_named _ _ _ hb
      rw [join_env] at hb
      by_cases hi : i = k + 1
      · subst hi; rw [put_same] at hb; cases hb
      · rw [put_other _ _ hi] at hb
        refine ⟨by rwa [join_env], i, x, rfl, rfl, ?_⟩
        simp only [entry, Snap.push_view hi]; exact ⟨id, fun _ => id⟩
    · rcases h with h | ⟨hi, h⟩
      · exact (wait.left _ h).elim
      refine .inr ⟨hi, ?_⟩
      by_cases hi : i = k + 1
      · subst hi; rw [wait.free (Nat.le_refl _)] at h; exact h.elim
      · rwa [entry, Snap.push_view hi]
    · rw [join_env] at hb ⊢
      by_cases hi : i = k + 1
      · subst hi; rw [put_same] at hb; cases hb
      · rwa [put_other _ _ hi] at hb
    · by_cases hi : i = k + 1
      · subst hi; rw [put_same] at h; cases h
      · rw [put_other _ _ hi] at h
        rw [join_env, put_other _ _ hi, ← join_env]
        exact (h₂.2 w).live (lacks_live.2 h)
    · by_cases hi : i = k + 1
      · subst hi; rw [join_env, put_same] at hb; cases hb
      · rw [put_other _ _ hi]; exact lacks_hole.1 h
  obtain ⟨S₄, h₄⟩ := alloc_holds (k + 1) (live_laws H) (put E k s.env) (fn (k + 1)).alwaysLive
    (Fn.alwaysLive_nodup _) (fun _ _ => rfl) h₃
  have h₄ : Holds K fn (entry K fn k T L n ρ) W (lacks (put (put G k g.lack) (k + 1) ((fn (k + 1)).params 0)))
      (join (put E k s.env) (k + 1) ((fn (k + 1)).enter s)) S₄ := by
    refine ⟨h₄.1, fun w => (h₄.2 w).change (join_named _ _ _) (fun h => lacks_live.2 ?_) (fun {q} h => ?_)
      (fun hi h => lacks_live.2 (by rw [put_other _ _ hi]; exact h)) fun {i q} hi h => ?_⟩
    · rw [put_same]
      exact List.mem_append_left _ (List.mem_reverse.2 h)
    · have h := lacks_hole.1 h
      rw [put_same] at h
      refine ⟨h.1, by simpa using h.2, ?_⟩
      exact Nat.eq_zero_or_pos _
    · have h := lacks_hole.1 h
      rwa [put_other _ _ hi] at h
  have h₅ := pass_holds H (put E k s.env) hV args (j := 0) rfl hg h₄
  rw [put_same] at h₅
  revert h₅
  cases ht : State.pass ((fn k).program K) s.env ((fn (k + 1)).enter s) args 1 with
  | error e => exact id
  | ok t =>
    rintro ⟨S₅, h₅⟩
    have ⟨inv', fill'⟩ := begin_holds _ h₅ fun x hx => by rw [pass_env args ht, Fn.enter, alloc_env _ hx]
    refine ⟨S₅, inv', fun w => ?_⟩
    have len : 0 + args.length = (fn (k + 1)).sig.inputs.length := by
      have := congrArg List.length H.typed.2.1
      simpa only [List.length_map, Nat.zero_add] using this
    rw [len] at fill'
    refine (fill' w).change (join_named _ _ _) (fun h => lacks_live.2 ?_) (fun {q} h => Fn.gaps_holes ?_)
      (fun hi h => lacks_live.2 (by rw [put_other _ _ hi]; exact h)) fun {i q} hi h => ?_
    · rw [put_same]; exact Fn.gaps_live h
    · have h := lacks_hole.1 h
      rwa [put_same] at h
    · have h := lacks_hole.1 h
      rwa [put_other _ _ hi] at h

omit H in
/-- The function on level `k + 1` is at its end. `E k` has the variables of the caller. -/
theorem final_holds {result : Bool} {E : Nat → Var → Option Block} {env : Var → Option Block} {r : Node}
    (hr : (fn (k + 1)).code[r]? = some (final result)) {s : State} {S : Block → Ty}
    (inv : Inv (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) r)
      (join (put E k env) (k + 1) s) S) {W : Prop} {m : Lack}
    (fill : W → Filled (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ))
      (Refill (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) r)
        (join (put E k env) (k + 1) s)) m (join (put E k env) (k + 1) s)) :
    Holds K fn ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ)) W m
      (join (put E k env) (k + 1) s) S := by
  have code : (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)).code (enc (k + 1) r) = some .ret := by
    rw [(running_contains (k + 1)).code]
    cases result <;> simp [Fn.program, hr, final, Instr.ren]
  have sub : ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ)).sure.Sub
      ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (point (start (enc (k + 1) r)))) (link (fn (k + 1)) ρ)).sure := by
    rw [point_start]; exact .refl _
  refine ⟨Inv.move inv (fun hb => ?_) rfl rfl (no_hole code (by simp)) (fun h => ?_) (fun _ h => ?_) rfl sub.toLess
    (fun _ => rfl) (fun h => .inl (sub.free h)) sub.never, fun w =>
    ⟨(fill w).live, fun ho ha hu => ((fill w).hole ho ha hu).imp_right (Refill.not code (by simp) _)⟩⟩
  · obtain ⟨i, x, rfl⟩ := join_named _ _ _ hb
    refine ⟨hb, i, x, rfl, rfl, ?_⟩
    simp only [point_start]; exact ⟨id, fun _ => id⟩
  · simpa only [point_start] using h
  · simpa only [point_start] using h

/-- The storage of the function that has ended is freed, and its caller goes on at `to`. -/
theorem end_holds {fn₀ : Nat → Fn} (hfn : ∀ i, i ≤ k → fn₀ i = fn i) {E : Nat → Var → Option Block}
    (hE : ∀ i, k < i → ∀ x, E i x = none) (env : Var → Option Block) {to : Node} {s : State} {S₂ : Block → Ty}
    {W V : Prop} {G : Nat → Lack} {g : Gaps} (hG : W → ∀ i, k < i → ∀ x, ¬ (G i).live x)
    (tagged : ∀ {t p vs}, ¬ (after K fn k T L to).sure.tagged t p vs)
    (h₂ : Holds K fn (after K fn k T L to) W (lacks (put (put G k g.lack) (k + 1) .any)) (join (put E k env) (k + 1) s) S₂)
    (xs : List Var) :
    match s.leave xs with
    | .error e => Allowed W V e
    | .ok t => ∃ S', Inv (running K fn₀ k T L) (enc k to) (join E k { t with env }) S' ∧
        (W → Filled (running K fn₀ k T L) (Refill (running K fn₀ k T L) (enc k to) (join E k { t with env }))
          (lacks (put G k g.lack)) (join E k { t with env })) := by
  have hk := hfn k (Nat.le_refl k)
  have h₃ := leave_holds H tagged (put E k env) (V := V) xs h₂
  revert h₃
  cases s.leave xs with
  | error e => exact id
  | ok t =>
  rintro ⟨S₃, h₃⟩
  have wait := H.waiting
  have view : ∀ {i a b}, ((after K fn k T L to).view i).le a b →
      ((T.push k ((fn k).view K (start to)) L).view i).le a b := by
    intro i a b h
    by_cases hi : i = k + 1
    · subst hi; rw [after_top] at h; cases h; exact View.refl _ _
    · rwa [after_view hi] at h
  -- only variables up to level `k` have a block
  have level : ∀ {i x b}, (join E k { t with env }).env (enc i x) = some b → i ≤ k := by
    intro i x b hb
    rw [join_env] at hb
    exact Nat.le_of_not_lt fun hi => by rw [put_other _ _ (by omega), hE i hi] at hb; cases hb
  have sub : (T.push k ((fn₀ k).view K (point (start (enc k to)))) L).sure.Sub (after K fn k T L to).sure := by
    rw [point_start, hk]
    refine Snap.sure_sub fun i => ?_
    by_cases hi : i = k + 1
    · subst hi; rw [after_top, Snap.push_view (by omega), wait.free (by omega)]; exact .refl _
    · rw [after_view hi]; exact .refl _
  refine ⟨S₃, Inv.move h₃.1 (fun {v b} hb => ?_) rfl rfl (no_hole_at nothing_at_one) (fun h => ?_)
    (fun {r i l x b} hb h => ?_) rfl sub.toLess (fun h => (tagged (sub.tagged h)).elim) (fun h => .inl (sub.free h)) sub.never, fun w => Filled.move (h₃.2 w) (join_named _ _ _) rfl (fun {i x b} hb => ?_)
      (fun {i x} h => ?_) (fun {i q b} hb h => ?_) False.elim⟩
  · obtain ⟨i, x, rfl⟩ := join_named _ _ _ hb
    rw [join_env] at hb
    have hi : i ≤ k := Nat.le_of_not_lt fun hi => by
      rw [put_other _ _ (by omega), hE i hi] at hb; cases hb
    refine ⟨by rw [join_env, put_other _ _ (by omega)]; exact hb, i, x, rfl, hfn i hi, ?_⟩
    simp only [point_start, hk]
    rw [after_view (by omega)]; exact ⟨id, fun _ => id⟩
  · simp only [point_start, hk]
    exact Snap.Le.mono (T' := T.push k ((fn k).view K (start to)) L) view (fun h => h) h
  · simp only [point_start, hk]
    refine Snap.In.mono (T' := T.push k ((fn k).view K (start to)) L) view (fun h => h) (fun {j b} h => ?_) h
    rw [join_env] at hb
    have hi : i ≤ k := Nat.le_of_not_lt fun hi => by
      rw [put_other _ _ (by omega), hE i hi] at hb; cases hb
    rcases h with ⟨m, _, hm, _⟩ | ⟨rfl, h⟩
    · have := (enc_inj.1 hm).1; omega
    · refine .inr ⟨rfl, ?_⟩
      rw [dec_enc] at h ⊢
      rwa [after_view (by simp only; omega)] at h
  · have hi := level hb
    refine ⟨?_, hfn i hi⟩
    rw [join_env] at hb ⊢
    rwa [put_other _ _ (by omega)]
  · have hi : i ≤ k := Nat.le_of_not_lt fun hi => by
      rw [put_other _ _ (by omega)] at h; exact hG w i hi x h
    have := (h₃.2 w).live (x := enc i x) (lacks_live.2 (by rw [put_other _ _ (by omega)]; exact h))
    rw [join_env, put_other _ _ (by omega)] at this
    rwa [join_env]
  · have hi := level hb
    have h := lacks_hole.1 h
    rwa [put_other _ _ (by omega)] at h

/-- **The end of a function** with a result. -/
theorem ret_step {fn₀ : Nat → Fn} (hfn : ∀ i, i ≤ k → fn₀ i = fn i) {E : Nat → Var → Option Block}
    (hE : ∀ i, k < i → ∀ x, E i x = none) (env : Var → Option Block) {r : Node}
    (hr : (fn (k + 1)).code[r]? = some .ret) {s : State} {S : Block → Ty}
    (inv : Inv (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) r)
      (join (put E k env) (k + 1) s) S) {W V : Prop} {G : Nat → Lack} {g g' : Gaps}
    (hG : W → ∀ i, k < i → ∀ x, ¬ (G i).live x) (hg : W → g.live.testBit d = true) (full : W → g'.full ⟨0, []⟩ = true)
    (fill : W → Filled (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ))
      (Refill (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) r)
        (join (put E k env) (k + 1) s))
      (lacks (put (put G k g.lack) (k + 1) g'.lack)) (join (put E k env) (k + 1) s)) (xs : List Var) :
    match (do
      let (v, s) ← s.operand ((fn (k + 1)).program K) (.move ⟨0, []⟩)
      match env d with
      | none => .error .uninit
      | some b => (← s.write ⟨b, []⟩ v).leave xs : Except Err State) with
    | .error e => Allowed W V e
    | .ok t => ∃ S', Inv (running K fn₀ k T L) (enc k next) (join E k { t with env }) S' ∧
        (W → Filled (running K fn₀ k T L) (Refill (running K fn₀ k T L) (enc k next) (join E k { t with env }))
          (lacks (put G k (g.fill ⟨d, []⟩).lack)) (join E k { t with env })) := by
  have con := one_contains (K := K) (fn := fn)
    (c := .assign ⟨enc k d, []⟩ (.make (.op (.move ⟨enc (k + 1) 0, []⟩))) 1)
    (A := (below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
    (B := (below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
    (C := after K fn k T L next) (k + 1)
  have run : step (one K fn (.assign ⟨enc k d, []⟩ (.make (.op (.move ⟨enc (k + 1) 0, []⟩))) 1)
      ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
      ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
      (after K fn k T L next)) ⟨0, join (put E k env) (k + 1) s⟩ = (do
        let (v, s) ← s.operand ((fn (k + 1)).program K) (.move ⟨0, []⟩)
        match env d with
        | none => .error .uninit
        | some b => .ok (some ⟨1, join (put E k env) (k + 1) (← s.write ⟨b, []⟩ v)⟩)) := by
    show (do
      let (v, s) ← (join (put E k env) (k + 1) s).operand _ ((Operand.move ⟨0, []⟩).ren (k + 1))
      let a ← (match s.env (enc k d) with
        | none => .error .uninit
        | some b => .ok ⟨b, []⟩ : Except Err Addr)
      let s ← s.write a v
      (.ok (some ⟨1, s⟩) : Except Err (Option Config))) = _
    rw [operand_ren con]
    cases s.operand ((fn (k + 1)).program K) (.move ⟨0, []⟩) with
    | error e => rfl
    | ok vs =>
      obtain ⟨v, s⟩ := vs
      simp only [Except.map, bind, Except.bind, join_env]
      rw [put_other _ _ (by omega : k ≠ k + 1), put_same]
      cases env d with
      | none => rfl
      | some b =>
        simp only [join_write]
        cases s.write ⟨b, []⟩ v <;> rfl
  have h₁ := final_holds (result := true) hr inv fill
  -- the function has a result, and there is storage for it in the caller
  have ready : W → s.operand ((fn (k + 1)).program K) (.move ⟨0, []⟩) ≠ .error .uninit := fun w h' => by
    have F : Filled (one K fn (.assign ⟨enc k d, []⟩ (.make (.op (.move ⟨enc (k + 1) 0, []⟩))) 1)
        ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
        ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
        (after K fn k T L next)) (fun _ => False)
        (lacks (put (put G k g.lack) (k + 1) g'.lack)) (join (put E k env) (k + 1) s) := ⟨(h₁.2 w).live, (h₁.2 w).hole⟩
    have typed : Typed (one K fn (.assign ⟨enc k d, []⟩ (.make (.op (.move ⟨enc (k + 1) 0, []⟩))) 1)
        ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
        ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
        (after K fn k T L next)) S (join (put E k env) (k + 1) s) := ⟨h₁.1.typed.env, h₁.1.typed.fresh, h₁.1.typed.fits⟩
    have := F.operand (k := k + 1) (o := .move ⟨0, []⟩) (g := g') (by rw [put_same]) typed rfl
      (by simp only [Gaps.operand, full w, if_true]; rfl) fun _ _ _ _ _ _ _ => id
    rw [operand_ren con, h'] at this
    exact this rfl
  have room : W → env d ≠ none := fun w => by
    have := (h₁.2 w).live (x := enc k d) (lacks_live.2 (by
      rw [put_other _ _ (by omega), put_same]; exact hg w))
    rwa [join_env, put_other _ _ (by omega), put_same] at this
  have := one_step (c := finish k d true) (end_laws H true hr (.head _)) rfl (join_named _ _ _) h₁
  rw [show finish k d true = .assign ⟨enc k d, []⟩ (.make (.op (.move ⟨enc (k + 1) 0, []⟩))) 1 from rfl, run] at this
  have enough : ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ)).sure.Enough
      (.assign ⟨enc k d, []⟩ (.make (.op (.move ⟨enc (k + 1) 0, []⟩))) 1) :=
    ⟨fun p hp => by cases List.mem_singleton.1 hp; exact .nil, .nil⟩
  revert this ready room
  cases s.operand ((fn (k + 1)).program K) (.move ⟨0, []⟩) with
  | error e => exact fun ready _ h => ⟨h.1, fun w he => ready w (by rw [he]), fun _ => h.2 enough⟩
  | ok vs =>
  obtain ⟨v, s⟩ := vs
  simp only [bind, Except.bind]
  cases env d with
  | none => exact fun _ room h => ⟨h.1, fun w => absurd rfl (room w), fun _ => h.2 enough⟩
  | some b =>
  simp only
  cases hw : s.write ⟨b, []⟩ v with
  | error e => exact fun _ _ h => ⟨h.1, fun _ he => write_uninit (by rw [hw, he]), fun _ => h.2 enough⟩
  | ok s =>
  intro _ _ this
  obtain ⟨S₂, h₂⟩ := this rfl (join_named _ _ _)
  refine end_holds H hfn hE env hG (H.after_tagged (.head _) (never_below h₁.1.sure.never)) ⟨h₂.1, fun w => ?_⟩ xs
  have moves : ∀ {i} {q : Place}, (Rvalue.make (.op (.move ⟨enc (k + 1) 0, []⟩))).Moves (q.ren i) → i = k + 1 := by
    intro i q h
    obtain ⟨q', hq, _⟩ := Rvalue.moves_ren (k := k + 1) (e := .make (.op (.move ⟨0, []⟩))) h
    exact Classical.byContradiction fun hi => Place.ren_ne hi hq
  refine (h₂.2 w).change₂ (join_named _ _ _) (fun {x} hl => lacks_live.2 ?_) (fun {q} ⟨h, hw⟩ => ?_)
    (fun h => h.elim) (fun _ => trivial) (fun hi hi' hl => lacks_live.2 ?_) fun {i q} hi hi' ⟨h, _⟩ => ?_
  · rw [put_other _ _ (by omega), put_same]; exact hl
  · refine Gaps.mem_fill.2 ⟨?_, (Place.within_ren (i := k) (p := ⟨d, []⟩)).symm.trans hw⟩
    have h := lacks_hole.1 (h.resolve_right fun h => by have := moves h; omega)
    rwa [put_other _ _ (by omega), put_same] at h
  · rw [put_other _ _ hi', put_other _ _ hi]; exact hl
  · have h := lacks_hole.1 (h.resolve_right fun h => hi' (moves h))
    rwa [put_other _ _ hi', put_other _ _ hi] at h

/-- **The end of a function after a panic.** The variable for the result has no value then. -/
theorem panic_step {fn₀ : Nat → Fn} (hfn : ∀ i, i ≤ k → fn₀ i = fn i) {E : Nat → Var → Option Block}
    (hE : ∀ i, k < i → ∀ x, E i x = none) (env : Var → Option Block) {r : Node}
    (hr : (fn (k + 1)).code[r]? = some .resume) {to : Node} (hto : to ∈ next :: unwind.toList) {s : State} {S : Block → Ty}
    (inv : Inv (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) r)
      (join (put E k env) (k + 1) s) S) {W V : Prop} {G : Nat → Lack} {g : Gaps} {a : Lack}
    (hG : W → ∀ i, k < i → ∀ x, ¬ (G i).live x) (hg : W → g.live.testBit d = true)
    (fill : W → Filled (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ))
      (Refill (running K fn (k + 1) (below K fn k T L n) (link (fn (k + 1)) ρ)) (enc (k + 1) r)
        (join (put E k env) (k + 1) s))
      (lacks (put (put G k g.lack) (k + 1) a)) (join (put E k env) (k + 1) s)) (xs : List Var) :
    match (match env d with
      | none => .error .uninit
      | some b => do (← s.write ⟨b, []⟩ .uninit).leave xs : Except Err State) with
    | .error e => Allowed W V e
    | .ok t => ∃ S', Inv (running K fn₀ k T L) (enc k to) (join E k { t with env }) S' ∧
        (W → Filled (running K fn₀ k T L) (Refill (running K fn₀ k T L) (enc k to) (join E k { t with env }))
          (lacks (put G k (g.take ⟨d, []⟩).lack)) (join E k { t with env })) := by
  have room : W → env d ≠ none := fun w => by
    have := (fill w).live (x := enc k d) (lacks_live.2 (by
      rw [put_other _ _ (by omega), put_same]; exact hg w))
    rwa [join_env, put_other _ _ (by omega), put_same] at this
  cases hd : env d with
  | none => exact ⟨by simp [Bad], fun w => absurd hd (room w), fun _ => by simp [Odd]⟩
  | some b =>
  have hx : (join (put E k env) (k + 1) s).env (enc k d) = some b := by
    rw [join_env, put_other _ _ (by omega : k ≠ k + 1), put_same, hd]
  have h₁ := final_holds (result := false) hr inv fill
  have never := never_below h₁.1.sure.never
  obtain ⟨hw, S₂, h₂⟩ := one_forget (end_laws H false hr hto) (H.after_sub hto never).free (join_named _ _ _) h₁ hx
  rw [join_write] at hw
  simp only [bind, Except.bind]
  cases hs : s.write ⟨b, []⟩ .uninit with
  | error e => rw [hs] at hw; cases hw
  | ok t =>
    rw [hs] at hw
    rw [← Except.ok.inj hw] at h₂
    refine end_holds H hfn hE env hG (H.after_tagged hto never) ⟨h₂.1, fun w => ?_⟩ xs
    refine (h₂.2 w).change₂ (join_named _ _ _) (fun {x} hl => lacks_live.2 ?_) (fun {q} h => Gaps.mem_take.2 ?_)
      (fun h => h.elim) (fun _ => trivial) (fun hi hi' hl => lacks_live.2 ?_) fun {i q} hi hi' h => ?_
    · rw [put_other _ _ (by omega), put_same]; exact hl
    · refine h.imp (fun h => (Place.ren_inj (i := k) (q := ⟨d, []⟩)).1 h) fun ⟨h, hw⟩ =>
        ⟨?_, (Place.within_ren (i := k) (p := ⟨d, []⟩)).symm.trans hw⟩
      have h := lacks_hole.1 h
      rwa [put_other _ _ (by omega), put_same] at h
    · rw [put_other _ _ hi', put_other _ _ hi]; exact hl
    · have h := lacks_hole.1 (h.resolve_left fun h => Place.ren_ne (q := ⟨d, []⟩) hi h).1
      rwa [put_other _ _ hi', put_other _ _ hi] at h

end calls

/-- A step inside of the function on level `k`. -/
theorem inner_step {K : Crate} {fn : Nat → Fn} {k : Nat} {T : Snap} {L : Region → Region → Prop}
    (H : (fn k).Accepted K) (hf : Checked K fn) (hT : Waiting T k) (hL : ∀ {a u}, L a u → u < (fn k).sig.lifetimes)
    {n : Node} {c : Instr} (hc : (fn k).code[n]? = some c) (hin : c.inner = true) (E : Nat → Var → Option Block)
    {s : State} {S : Block → Ty} (inv : Inv (running K fn k T L) (enc k n) (join E k s) S) {W V : Prop} {G : Nat → Lack}
    {g : Gaps} {l : List (Node × Gaps)} (hg : W → g.after c = some l) (hV : V → ((fn k).sure n).Enough c)
    (fill : W → Filled (running K fn k T L) (Refill (running K fn k T L) (enc k n) (join E k s)) (lacks (put G k g.lack))
      (join E k s)) :
    match step ((fn k).program K) ⟨n, s⟩ with
    | .error e => Allowed W V e
    | .ok none => True
    | .ok (some t) => ∃ S', Inv (running K fn k T L) (enc k t.node) (join E k t.st) S' ∧
        (W → ∃ g', (t.node, g') ∈ l ∧
          Filled (running K fn k T L) (Refill (running K fn k T L) (enc k t.node) (join E k t.st))
            (lacks (put G k g'.lack)) (join E k t.st)) := by
  have laws := inner_laws (L := L) H hf hT hL hc hin
  have code : (running K fn k T L).code (enc k n) = some (c.ren k) := by
    rw [(running_contains k).code]
    cases c <;> first | simp [Fn.program, hc, Instr.ren]; done | cases hin
  have ready : W → step (running K fn k T L) ⟨enc k n, join E k s⟩ ≠ .error .uninit := fun w =>
    step_ready laws inv code (hg w) (fill w) (put_same ..)
  have odd : V → ∀ {e}, step (running K fn k T L) ⟨enc k n, join E k s⟩ = .error e → ¬ Odd e := fun v e =>
    step_sure laws inv code (by
      simp only [running, levels, point_start]
      exact Snap.sure_enough (by rw [Snap.push_view_same, Fn.view_sure]; exact hV v))
  have := step_safe laws inv
  have ren := step_ren (levels_contains (K := K) (fn := fn) (now := none)
    (snap := fun p => T.push k ((fn k).view K (point p)) L) k) E n s
  replace ren : step (running K fn k T L) ⟨enc k n, join E k s⟩ = _ := ren
  rw [ren] at this ready odd
  revert this ready ren odd
  rcases step ((fn k).program K) ⟨n, s⟩ with e | _ | t
  · exact fun ready odd h _ => ⟨h, fun w he => ready w (by rw [he]; rfl), fun v => odd v rfl⟩
  · exact fun _ _ _ _ => trivial
  · rintro _ _ ⟨⟨S', h⟩, keeps⟩ run
    refine ⟨S', h, fun w => ?_⟩
    obtain ⟨n', g', hl, hn, F⟩ := (keeps code (fill w)).next code hin (put_same ..) (hg w) run (join_named _ _ _)
    obtain ⟨_, rfl⟩ := enc_inj.1 hn
    exact ⟨g', hl, by rwa [put_put] at F⟩

end Safety
