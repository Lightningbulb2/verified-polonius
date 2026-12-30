/-
# What the check for the variants of enums guarantees

If `Fn.tests` succeeds, then what it says about each node follows from what it says about the nodes before (`Fn.sure_leads`), and
is enough for the instruction there (`Fn.sure_allows`). That it is really so while the program runs is then a part of the
invariant (`Safety/Invariant.lean`).
-/
import Safety.Invariant
import Safety.Variants

namespace Safety

theorem Place.within_def {q p : Place} : q.within p = true ↔ q.var = p.var ∧ p.path <:+ q.path := by
  simp only [Place.within, Bool.and_eq_true, beq_iff_eq, List.isSuffixOf_iff_suffix]

theorem Place.mem_minus {ps qs : List Place} {w : Place} (h : w ∈ ps) : w ∈ qs ∨ w ∈ Place.minus ps qs := by
  induction ps, qs using Place.minus.induct with
  | case1 => cases h
  | case2 ps => exact .inr (by cases ps with | nil => cases h | cons => rw [Place.minus]; exact h; simp)
  | case3 ps q qs ih =>
    rw [Place.minus, if_pos rfl]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (.head _)
    · exact (ih h).imp_left (.tail _)
  | case4 p ps q qs h₁ h₂ ih =>
    rw [Place.minus, if_neg h₁, if_pos h₂]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.head _)
    · exact (ih h).imp_right (.tail _)
  | case5 p ps q qs h₁ h₂ ih =>
    rw [Place.minus, if_neg h₁, if_neg h₂]
    exact (ih h).imp_left (.tail _)

/-- A step into a variant that is on the way to a place is on the shortened way, too. -/
theorem upToVariant_suffix {x : Var} {ρ π : List Proj} (hi : (⟨x, ρ⟩ : Place).inside = true) (h : ρ <:+ π) :
    ρ <:+ upToVariant π := by
  induction π with
  | nil => exact h
  | cons σ π ih =>
    cases σ with
    | left | right => exact h
    | _ =>
      rcases List.suffix_cons_iff.1 h with rfl | h
      · cases hi
      · exact ih h

namespace Found

/-- The meaning of what the check says. -/
def sure (k : Found) : Sure where
  known q := q.inside = true ∧ ∃ w ∈ k.ways, w.within q = true
  tagged t p vs := k.tag = some (t, p, vs)
  free x := k.free.testBit x = true
  never := False

variable {k h : Found}

theorem way_known {p : Place} (hp : k.way p = true) {q : Place} (hv : q.var = p.var) (hs : q.path <:+ p.path)
    (hi : q.inside = true) : k.sure.known q := by
  have hs := upToVariant_suffix (x := q.var) hi hs
  unfold way at hp
  split at hp
  · next h => rw [h, List.suffix_nil] at hs; simp [Place.inside, hs] at hi
  · obtain ⟨w, hw, h⟩ := List.any_eq_true.1 hp
    obtain ⟨h₁, h₂⟩ := Place.within_def.1 h
    exact ⟨hi, w, hw, Place.within_def.2 ⟨h₁.trans hv.symm, hs.trans h₂⟩⟩

/-- A step into a variant that is on the way into variant number `j` is on the way to the enum, or it is one of those that say in
which variant the enum is. -/
theorem inVariant {p q : Place} {n j : Nat} (h : (p.variant n j).within q = true) (hq : ¬ q.path <:+ p.path) :
    InVariant p n j q := by
  obtain ⟨hv, hs⟩ := Place.within_def.1 h
  refine ⟨hv.symm, ?_⟩
  have right : ∀ {j}, q.path <:+ List.replicate j .right ++ p.path →
      ∃ i < j, q.path = .right :: (List.replicate i .right ++ p.path) := fun {j} hs => by
    induction j with
    | zero => exact absurd (by simpa using hs) hq
    | succ j ih =>
      rw [List.replicate_succ, List.cons_append] at hs
      rcases List.suffix_cons_iff.1 hs with h | h
      · exact ⟨j, Nat.lt_succ_self _, h⟩
      · obtain ⟨i, hi, h⟩ := ih h
        exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
  simp only [Place.variant] at hs
  split at hs
  · next hj =>
    rcases List.suffix_cons_iff.1 hs with h | h
    · exact .inr ⟨hj, h⟩
    · exact .inl (right h)
  · exact .inl (right hs)

/-- Nothing is known about what is below a place that is forgotten. -/
theorem forgets_known {p : Place} (hf : h.forgets p = true) {σ : Proj} {ρ : List Proj} (hk : h.sure.known ⟨p.var, σ :: ρ⟩) :
    ¬ p.path <:+ ρ := fun hs => by
  obtain ⟨_, w, hw, hk⟩ := hk
  obtain ⟨h₁, h₂⟩ := Place.within_def.1 hk
  have := List.all_eq_true.1 hf w hw
  have hw' : w.within p = true := Place.within_def.2 ⟨h₁, (hs.trans (List.suffix_cons σ ρ)).trans h₂⟩
  rw [hw', Bool.not_true, Bool.false_or] at this
  have l₁ := (Place.within_def.1 this).2.length_le
  have l₂ := h₂.length_le
  have l₃ := hs.length_le
  simp only [List.length_cons] at l₂
  omega

theorem branches_some {i : Instr} {b : Branches} (hb : k.branches i = some b) : ∃ o cs other t vs, i = .switch o cs other ∧
    o.places = [⟨t, []⟩] ∧ k.tag = some (t, b.place, vs) ∧ b.variants = vs.length ∧
    b.targets = vs.zipIdx.map fun (v, j) => (target cs other v, j) := by
  unfold branches at hb
  split at hb
  · next o cs other =>
    cases ht : k.tag with
    | none => rw [ht] at hb; cases hb
    | some x =>
      obtain ⟨t, p, vs⟩ := x
      simp only [ht, Option.bind_eq_bind, Option.bind_some] at hb
      split at hb
      · next hp =>
        cases hb
        exact ⟨o, cs, other, t, vs, rfl, hp, rfl, rfl, rfl⟩
      · cases hb
  · cases hb

theorem mem_targets {cs : List (Int × Node)} {other : Node} {vs : List Int} {j : Nat} {v : Int} (h : vs[j]? = some v) :
    (target cs other v, j) ∈ vs.zipIdx.map fun (v, j) => (target cs other v, j) :=
  List.mem_map.2 ⟨(v, j), List.mem_zipIdx_iff_getElem?.2 h, rfl⟩

theorem skips_sound {i : Instr} {m : Node} (h : skips (k.branches i) m = true) : k.sure.Skips i m := by
  obtain ⟨b, hb, all⟩ := (Option.any_eq_true ..).1 h
  obtain ⟨o, cs, other, t, vs, rfl, ho, ht, -, targets⟩ := branches_some hb
  refine ⟨o, cs, other, t, b.place, vs, rfl, ho, ht, fun v hv => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
  simpa using List.all_eq_true.1 all _ (targets ▸ mem_targets hj)

theorem leads_sound {P : Program} {i : Instr} {m : Node} (hm : m ∈ i.succs) (go : skips (k.branches i) m = false)
    (hl : k.leads i (k.branches i) m h = true) : k.sure.Leads P i m h.sure := by
  simp only [leads, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨ways, forgets⟩, tag⟩, free⟩ := hl
  have known : ∀ {q}, h.sure.known q → k.sure.known q ∨
      (∃ p no, i = .test p m no ∧ m ≠ no ∧ q.var = p.var ∧ q.path <:+ p.path ∧ q.path.head? ≠ some .deref) ∨
      ∃ o cs other t p vs, i = .switch o cs other ∧ o.places = [⟨t, []⟩] ∧ k.sure.tagged t p vs ∧
        ∀ j v, vs[j]? = some v → target cs other v = m → InVariant p vs.length j q := by
    rintro q ⟨hi, w, hw, hq⟩
    rcases Place.mem_minus (qs := k.ways) hw with hw | hw
    · exact .inl ⟨hi, w, hw, hq⟩
    obtain ⟨hv, hs⟩ := Place.within_def.1 hq
    have way := List.all_eq_true.1 ways w hw
    simp only [Bool.or_eq_true] at way
    clear go hm ways forgets tag free
    rcases way with (h | h) | h
    · obtain ⟨w', hw', h⟩ := List.any_eq_true.1 h
      obtain ⟨h₁, h₂⟩ := Place.within_def.1 h
      exact .inl ⟨hi, w', hw', Place.within_def.2 ⟨h₁.trans hv, hs.trans h₂⟩⟩
    · split at h
      · next p yes no =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hne⟩, h⟩ := h
        obtain ⟨h₁, h₂⟩ := Place.within_def.1 h
        refine .inr (.inl ⟨p, no, rfl, hne, hv.symm.trans h₁.symm, hs.trans h₂, fun e => ?_⟩)
        obtain ⟨x, π⟩ := q
        cases π with
        | nil => cases e
        | cons σ π => cases e; cases hi
      · cases h
    · obtain ⟨b, hb, all⟩ := (Option.any_eq_true ..).1 h
      obtain ⟨o, cs, other, t, vs, rfl, ho, ht, hn, targets⟩ := branches_some hb
      obtain ⟨way, all⟩ := Bool.and_eq_true_iff.1 all
      by_cases hp : q.var = b.place.var ∧ q.path <:+ b.place.path
      · exact .inl (way_known way hp.1 hp.2 hi)
      · refine .inr (.inr ⟨o, cs, other, t, b.place, vs, rfl, ho, ht, fun j v hj hm => ?_⟩)
        have := List.all_eq_true.1 all _ (targets ▸ mem_targets hj)
        simp only [hm, bne_self_eq_false, Bool.false_or, hn] at this
        obtain ⟨h₁, h₂⟩ := Place.within_def.1 this
        have hq : (b.place.variant vs.length j).within q = true := Place.within_def.2 ⟨h₁.trans hv, hs.trans h₂⟩
        exact inVariant hq fun h => hp ⟨(Place.within_def.1 hq).1.symm, h⟩
  have tagged : ∀ {t p vs}, h.sure.tagged t p vs → (i = .goto m ∧ k.sure.tagged t p vs) ∨
      i = .assign ⟨t, []⟩ (.tag p vs) m ∧ t ≠ p.var := by
    intro t p vs ht
    have ht : h.tag = some (t, p, vs) := ht
    rw [ht, Option.isNone_some, Bool.false_or] at tag
    split at tag
    · next m' =>
      cases List.mem_singleton.1 hm
      exact .inl ⟨rfl, (of_decide_eq_true tag).symm⟩
    · next t' p' vs' m' =>
      cases List.mem_singleton.1 hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at tag
      obtain ⟨⟨rfl, rfl, rfl⟩, hne⟩ := tag
      exact .inr ⟨rfl, hne⟩
    · cases tag
  -- if a place is mentioned in what is sure, then either as the way to something known or by the variable with the number
  have forgotten : ∀ {p : Place} {π}, h.forgets p = true → (∀ {t p' vs}, h.sure.tagged t p' vs → p'.var ≠ p.var) →
      h.sure.fixed p.var π → ¬ p.path <:+ π := by
    rintro p π hf ht (⟨σ, ρ, hk, hπ⟩ | ⟨t, p', vs, j, hk, hx, _⟩) hp
    · exact forgets_known hf hk (hp.trans hπ)
    · exact ht hk hx
  refine ⟨known, tagged, fun {x} hx => ?_, id, fun {x π} hf => ?_, fun {d r p m' π} he hf => ?_, fun {d e m' π} he hf => ?_,
    fun {d f ρ args next unwind π} he hf => ?_⟩
  · have hx : h.free.testBit x = true := hx
    split at free
    · next y m' =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at free
      refine .inl ⟨?_, ?_⟩
      · have := congrArg (·.testBit x) free.1
        simpa [hx] using this
      · rintro m' ⟨⟩
        rw [hx] at free; cases free.2
    · next y m' =>
      have := congrArg (·.testBit x) (eq_of_beq free)
      simp only [Nat.testBit_and, hx, Nat.testBit_or, Bool.true_and, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at this
      rcases this with h | rfl
      · exact .inl ⟨h, fun _ => by rintro ⟨⟩⟩
      · exact .inr ⟨m', rfl⟩
    · next hne _ =>
      have := congrArg (·.testBit x) (eq_of_beq free)
      exact .inl ⟨by simpa [hx] using this, fun m' e => hne _ _ e⟩
  · -- an access to a place conflicts with the loans of all places on the way, and of those further on, but not behind a pointer
    have reads : ∀ {p : Place} {κ : List Proj}, ⟨p, .shallow, false⟩ ∈ i.accesses → .deref ∉ κ → p.var = x → π <:+ κ ++ p.path →
        ∀ {l L}, P.loan l = some L → L.kind = .mut → L.place.var = x → L.place.path <:+ π → i.invalidates P L = true := by
      intro p κ ha hκ hx hπ l L _ kind var path
      refine Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨_, ha, ?_⟩))
      simp only [Access.conflicts, hx, var, beq_self_eq_true, kind, Bool.or_true, Bool.and_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, List.isSuffixOf_iff_suffix, Depth.reaches, decide_eq_true_eq]
      rcases List.suffix_or_suffix_of_suffix (path.trans hπ) (List.suffix_append κ p.path) with h | ⟨κ', h⟩
      · exact .inl h
      · refine .inr ⟨⟨κ', h⟩, fun hd => hκ ?_⟩
        rw [← h, List.length_append, Nat.add_sub_cancel, List.take_left' rfl] at hd
        obtain ⟨μ, hμ⟩ := path.trans hπ
        rw [← h, ← List.append_assoc] at hμ
        exact List.append_cancel_right hμ ▸ List.mem_append_right _ hd
    rcases hf with ⟨σ, ρ, hk, hπ⟩ | ⟨t, p, vs, j, hk, hx, hj, hπ⟩
    · rcases known hk with hk | ⟨p, no, rfl, _, hv, hs, _⟩ | ⟨o, cs, other, t, p, vs, rfl, ho, ht, hq⟩
      · exact .inl (.inl ⟨σ, ρ, hk, hπ⟩)
      · exact .inr (reads (κ := []) (.head _) (by simp) hv.symm (hπ.trans ((List.suffix_cons σ ρ).trans hs)))
      · -- there is a variant for which the program goes on here
        obtain ⟨j, v, hj, hv⟩ : ∃ j v, vs[j]? = some v ∧ target cs other v = m := by
          apply Classical.byContradiction
          intro hn
          have : skips (k.branches (.switch o cs other)) m = true := by
            have ht : k.tag = some (t, p, vs) := ht
            simp only [branches, ht, Option.bind_eq_bind, Option.bind_some, ho, if_true, skips, Option.any_some]
            refine List.all_eq_true.2 fun x hx => ?_
            obtain ⟨⟨v, j⟩, hv, rfl⟩ := List.mem_map.1 hx
            exact bne_iff_ne.2 fun e => hn ⟨j, v, List.mem_zipIdx_iff_getElem?.1 hv, e⟩
          rw [go] at this; cases this
        obtain ⟨hx, h⟩ := hq j v hj hv
        have hj := (List.getElem?_eq_some_iff.1 hj).1
        rcases h with ⟨i, hi, h⟩ | ⟨hn, h⟩
        · cases h; exact .inl (.inr ⟨t, p, vs, i, ht, hx.symm, by omega, hπ⟩)
        · cases h; exact .inl (.inr ⟨t, p, vs, j, ht, hx.symm, hn, hπ⟩)
    · rcases tagged hk with ⟨rfl, ht⟩ | ⟨rfl, _⟩
      · exact .inl (.inr ⟨t, p, vs, j, ht, hx, hj, hπ⟩)
      · exact .inr (reads (.head _) (by simp [List.mem_replicate]) hx hπ)
  · subst he
    simp only [Bool.and_eq_true] at forgets
    exact forgotten forgets.2 (fun ht => by rcases tagged ht with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h) hf
  · subst he
    refine forgotten (p := d) (by
      split at forgets
      · next h => cases h; exact (Bool.and_eq_true_iff.1 forgets).1
      · next h => cases h; exact forgets
      · next h => cases h
      · next h _ => exact absurd rfl (h _ _ _)) (fun ht => ?_) hf
    rcases tagged ht with ⟨h, _⟩ | ⟨h, hne⟩
    · cases h
    · cases h; exact Ne.symm hne
  · subst he
    exact forgotten (p := ⟨d, []⟩) forgets (fun ht => by rcases tagged ht with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h) hf (List.nil_suffix ..)

/-- What is said about a node. `none` stands for one where the program never gets. -/
def atNode : Option Found → Sure
  | some k => k.sure
  | none => ⟨fun _ => False, fun _ _ _ => False, fun _ => False, True⟩

end Found

/-- What is sure before each node of a function: what the check says, or nothing at all if the function does not pass it. -/
noncomputable def Fn.sure (F : Fn) (n : Node) : Sure :=
  open Classical in if h : ∃ g, F.tests g = true then Found.atNode (h.choose n) else .nothing

theorem Sure.leads_nothing (P : Program) (i : Instr) (m : Node) (k : Sure) : k.Leads P i m .nothing := by
  have fixed : ∀ {x π}, ¬ Sure.nothing.fixed x π := by rintro x π (⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> exact h
  exact ⟨False.elim, False.elim, False.elim, id, fun h => (fixed h).elim, fun _ h => (fixed h).elim, fun _ h => (fixed h).elim,
    fun _ => fixed⟩

/-- What is sure before a node follows from what is sure before the nodes that lead there. -/
theorem Fn.sure_leads (P : Program) {F : Fn} {n m : Node} {i : Instr} (hi : F.code[n]? = some i) (hm : m ∈ i.succs)
    (hn : ¬ (F.sure n).never) : (F.sure n).Skips i m ∨ (F.sure n).Leads P i m (F.sure m) := by
  unfold Fn.sure at hn ⊢
  split
  · next h =>
    rw [dif_pos h] at hn
    have := (Bool.and_eq_true_iff.1 h.choose_spec).2
    have := List.all_eq_true.1 this (i, n) (List.mem_zipIdx_iff_getElem?.2 hi)
    simp only at this
    cases hk : h.choose n with
    | none => rw [hk] at hn; exact absurd trivial hn
    | some k =>
      rw [hk] at this
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 this).2 m hm
      cases hs : Found.skips (k.branches i) m with
      | true => exact .inl (Found.skips_sound hs)
      | false =>
        rw [hs, Bool.false_or] at this
        obtain ⟨k', hk', this⟩ := (Option.any_eq_true ..).1 this
        rw [hk']
        exact .inr (Found.leads_sound hm hs this)
  · exact .inr (Sure.leads_nothing ..)

/-- At the start of a function nothing is known about its variables, except that most have no storage. -/
theorem Fn.sure_start (F : Fn) : ¬ (F.sure 0).never ∧ (∀ {q}, ¬ (F.sure 0).known q) ∧ (∀ {t p vs}, ¬ (F.sure 0).tagged t p vs) ∧
    ∀ {x}, (F.sure 0).free x → x ∉ F.alwaysLive := by
  unfold Fn.sure
  split
  · next h =>
    obtain ⟨k, hk, this⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h.choose_spec).1).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, List.all_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨ways, tag⟩, free⟩ := this
    rw [hk]
    refine ⟨id, fun ⟨_, w, hw, _⟩ => ?_, fun {t p vs} h => ?_, fun {x} hx hm => ?_⟩
    · rw [ways] at hw; cases hw
    · cases tag.symm.trans h
    · have hx : k.free.testBit x = true := hx
      rw [free x hm] at hx; cases hx
  · exact ⟨id, id, id, False.elim⟩

/-- A function that passes the check has a first node. -/
theorem Fn.tests_node {F : Fn} {g : Node → Option Found} (h : F.tests g = true) : 0 < F.code.length := by
  have := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
  exact List.length_pos_iff.2 fun h => by rw [h] at this; cases this

/-- If a function passes the check, then what is sure before a node is enough for the instruction there. -/
theorem Fn.sure_allows {F : Fn} {g : Node → Option Found} (h : F.tests g = true) {n : Node} {i : Instr}
    (hi : F.code[n]? = some i) (hn : ¬ (F.sure n).never) : ∃ k : Found, F.sure n = k.sure ∧ k.allows i = true := by
  unfold Fn.sure at hn ⊢
  have h : ∃ g, F.tests g = true := ⟨g, h⟩
  rw [dif_pos h] at hn ⊢
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h.choose_spec).2 (i, n) (List.mem_zipIdx_iff_getElem?.2 hi)
  simp only at this
  cases hk : h.choose n with
  | none => rw [hk] at hn; exact absurd trivial hn
  | some k => rw [hk] at this; exact ⟨k, rfl, (Bool.and_eq_true_iff.1 this).1⟩

end Safety
