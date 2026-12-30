/-
# Lemmas about types and paths

A path has its last step first, so `ρ ++ π` is the path `π` and then `ρ`.
-/
import Safety.Facts

namespace Safety

/-- One of the references on the path is a `&mut`. -/
def Ty.viaMut (t : Ty) : List Proj → Bool
  | [] => false
  | _ :: π => t.viaMut π || match t.at π with
    | some (.ref _ .mut _) => true
    | _ => false

/-! ## Types that contain themselves -/

theorem Ty.erase_eq (t : Ty) : t.erase = t.map fun _ => 0 := by
  induction t <;> simp_all [Ty.erase, Ty.map]

theorem Ty.map_nth (f : Region → Region) (d : Ty) (i : Nat) : (d.nth i).map f = (d.map f).nth i := by
  induction d generalizing i with
  | pair t u _ ih => cases i <;> simp only [Ty.nth, Ty.map, ih]
  | _ => simp [Ty.nth, Ty.map]

theorem Ty.map_close (f : Region → Region) (t d : Ty) : (t.close d).map f = (t.map f).close (d.map f) := by
  induction t <;> simp_all [Ty.close, Ty.map]

theorem Ty.map_unfold (f : Region → Region) (t : Ty) : t.unfold.map f = (t.map f).unfold := by
  cases t with
  | recur d i =>
    have := Ty.map_close f (d.nth i) d
    rw [Ty.map_nth] at this
    simp only [Ty.unfold, Ty.map, ← this]
    cases (d.nth i).close d <;> rfl
  | _ => rfl

theorem Ty.erase_unfold (t : Ty) : t.unfold.erase = t.erase.unfold := by
  simp only [Ty.erase_eq, Ty.map_unfold]

theorem Ty.unfold_cases (t : Ty) : t.unfold = t ∨ ∃ d i, t = .recur d i ∧ t.unfold = (d.nth i).close d ∧
    ((∃ u v, t.unfold = .pair u v) ∨ ∃ u v, t.unfold = .sum u v) := by
  cases t with
  | recur d i =>
    simp only [Ty.unfold]
    split
    · next h => exact .inr ⟨d, i, rfl, h.symm, .inl ⟨_, _, rfl⟩⟩
    · next h => exact .inr ⟨d, i, rfl, h.symm, .inr ⟨_, _, rfl⟩⟩
    · exact .inl rfl
  | _ => exact .inl rfl

/-- What is no struct or enum has no other name. -/
theorem Ty.unfold_eq {t u : Ty} (h : t.unfold = u) (h₁ : ∀ a b, u ≠ .pair a b) (h₂ : ∀ a b, u ≠ .sum a b) : t = u := by
  rcases Ty.unfold_cases t with h' | ⟨_, _, _, _, ⟨_, _, h'⟩ | ⟨_, _, h'⟩⟩
  · exact h'.symm.trans h
  · exact (h₁ _ _ (h.symm.trans h')).elim
  · exact (h₂ _ _ (h.symm.trans h')).elim

theorem Ty.erase_erase (t : Ty) : t.erase.erase = t.erase := by
  induction t <;> simp_all [Ty.erase]

theorem Ty.unfold_unfold (t : Ty) : t.unfold.unfold = t.unfold := by
  rcases Ty.unfold_cases t with h | ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> rw [h]
  · exact h
  · rfl
  · rfl

/-- Where a step leads. -/
theorem Ty.proj_cases {t u : Ty} {σ : Proj} (h : t.proj σ = some u) :
    (σ = .deref ∧ (t = .box u ∨ ∃ r m, t = .ref r m u)) ∨ (σ = .fst ∧ ∃ v, t.unfold = .pair u v) ∨
      (σ = .snd ∧ ∃ v, t.unfold = .pair v u) ∨ (σ = .left ∧ ∃ v, t.unfold = .sum u v) ∨
      (σ = .right ∧ ∃ v, t.unfold = .sum v u) := by
  cases σ with
  | deref => cases t <;> simp_all [Ty.proj]
  | _ => simp only [Ty.proj] at h; split at h <;> simp_all

/-- Only a pointer has a step `deref`, and it has no other. -/
theorem Ty.proj_fields {t u : Ty} {σ : Proj} (h : t.proj σ = some u) (hσ : σ ≠ .deref) :
    (∀ r m v, t ≠ .ref r m v) ∧ ∀ v, t ≠ .box v := by
  constructor <;> (intros; rintro rfl; cases σ <;> simp [Ty.proj, Ty.unfold] at h hσ)

theorem Ty.regions_nth {d : Ty} {i : Nat} {r : Region} (h : r ∈ (d.nth i).regions) : r ∈ d.regions := by
  induction d generalizing i with
  | pair t u _ ih =>
    cases i with
    | zero => exact List.mem_append_left _ h
    | succ i => exact List.mem_append_right _ (ih h)
  | _ => simp [Ty.nth, Ty.regions] at h

theorem Ty.varViaMut_mono {t : Ty} {m : Bool} (h : t.varViaMut m = true) : t.varViaMut true = true := by
  induction t generalizing m with
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.varViaMut, Bool.or_eq_true] at h ⊢; exact h.imp iht ihu
  | box t ih => exact ih h
  | ref r w t ih => exact ih h
  | var i => rfl
  | _ => simp [Ty.varViaMut] at h

theorem Ty.varViaMut_nth {d : Ty} {i : Nat} {m : Bool} (h : (d.nth i).varViaMut m = true) : d.varViaMut m = true := by
  induction d generalizing i with
  | pair t u _ ih =>
    simp only [Ty.varViaMut, Bool.or_eq_true]
    cases i with
    | zero => exact .inl h
    | succ i => exact .inr (ih h)
  | _ => simp [Ty.nth, Ty.varViaMut] at h

theorem Ty.regions_close {t d : Ty} {r : Region} (h : r ∈ (t.close d).regions) :
    r ∈ t.regions ∨ t.varViaMut true = true ∧ r ∈ d.regions := by
  induction t with
  | var i => exact .inr ⟨rfl, h⟩
  | box t ih => exact ih h
  | ref a m t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (.head _)
    · exact (ih h).imp (.tail _) id
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.regions, Ty.varViaMut, List.mem_append, Bool.or_eq_true]
    rcases List.mem_append.1 h with h | h
    · exact (iht h).imp .inl fun h => ⟨.inl h.1, h.2⟩
    · exact (ihu h).imp .inr fun h => ⟨.inr h.1, h.2⟩
  | _ => exact .inl h

theorem Ty.regions_unfold {t : Ty} {r : Region} (h : r ∈ t.unfold.regions) : r ∈ t.regions := by
  rcases Ty.unfold_cases t with h' | ⟨d, i, rfl, h', _⟩ <;> rw [h'] at h
  · exact h
  · exact (Ty.regions_close h).elim Ty.regions_nth And.right

theorem Ty.mutRegions_regions {t : Ty} {r : Region} (h : r ∈ t.mutRegions) : r ∈ t.regions := by
  induction t with
  | int | var => simp [Ty.mutRegions] at h
  | named n co inv => exact List.mem_append_right co h
  | box t ih => exact ih h
  | ref a m t ih =>
    cases m with
    | shr => exact .tail _ (ih h)
    | «mut» => exact .tail _ h
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.mutRegions, Ty.regions, List.mem_append] at h ⊢
    exact h.imp iht ihu
  | recur d i ih =>
    simp only [Ty.mutRegions] at h
    split at h
    · exact h
    · exact ih h

theorem Ty.mutRegions_nth {d : Ty} {i : Nat} {r : Region} (h : r ∈ (d.nth i).mutRegions) : r ∈ d.mutRegions := by
  induction d generalizing i with
  | pair t u _ ih =>
    cases i with
    | zero => exact List.mem_append_left _ h
    | succ i => exact List.mem_append_right _ (ih h)
  | _ => simp [Ty.nth, Ty.mutRegions] at h

/-- The definitions of a type have all lifetimes behind a `&mut` that the type has there. -/
theorem Ty.mutRegions_close {t d : Ty} {r : Region} (h : r ∈ (t.close d).mutRegions) :
    r ∈ t.mutRegions ∨ t.varViaMut false = true ∧ r ∈ d.regions ∨ r ∈ (Ty.recur d 0).mutRegions := by
  induction t with
  | var i => exact .inr (.inr h)
  | box t ih => exact ih h
  | ref a m t ih =>
    cases m with
    | shr => exact ih h
    | «mut» => exact (Ty.regions_close h).imp id .inl
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.varViaMut, Bool.or_eq_true]
    rcases List.mem_append.1 h with h | h
    · exact (iht h).imp (List.mem_append_left _) (Or.imp_left fun h => ⟨.inl h.1, h.2⟩)
    · exact (ihu h).imp (List.mem_append_right _) (Or.imp_left fun h => ⟨.inr h.1, h.2⟩)
  | _ => exact .inl h

theorem Ty.mutRegions_unfold {t : Ty} {r : Region} (h : r ∈ t.unfold.mutRegions) : r ∈ t.mutRegions := by
  rcases Ty.unfold_cases t with h' | ⟨d, i, rfl, h', _⟩ <;> rw [h'] at h
  · exact h
  · rcases Ty.mutRegions_close h with h | ⟨h₁, h₂⟩ | h
    · have := Ty.mutRegions_nth h
      simp only [Ty.mutRegions]; split
      · exact Ty.mutRegions_regions this
      · exact this
    · simpa only [Ty.mutRegions, Ty.varViaMut_nth h₁, if_true] using h₂
    · exact h

/-! ## Paths -/

theorem Ty.at_append {t u : Ty} {π : List Proj} (ρ : List Proj) (h : t.at π = some u) :
    t.at (ρ ++ π) = u.at ρ := by
  induction ρ with
  | nil => exact h
  | cons σ ρ ih => simp only [List.cons_append, Ty.at, ih]

theorem Ty.at_prefix {t v : Ty} {ρ π : List Proj} (h : t.at (ρ ++ π) = some v) : ∃ u, t.at π = some u := by
  induction ρ generalizing v with
  | nil => exact ⟨v, h⟩
  | cons σ ρ ih =>
    simp only [List.cons_append, Ty.at, Option.bind_eq_some_iff] at h
    obtain ⟨w, h, _⟩ := h
    exact ih h

theorem Ty.owned_append {t u : Ty} {π : List Proj} (ρ : List Proj) (h : t.at π = some u) :
    t.owned (ρ ++ π) = (t.owned π && u.owned ρ) := by
  induction ρ with
  | nil => simp [Ty.owned]
  | cons σ ρ ih => simp only [List.cons_append, Ty.owned, ih, Ty.at_append ρ h, Bool.and_assoc]

theorem Ty.mutable_append {t u : Ty} {π : List Proj} (ρ : List Proj) (h : t.at π = some u) :
    t.mutable (ρ ++ π) = (t.mutable π && u.mutable ρ) := by
  induction ρ with
  | nil => simp [Ty.mutable]
  | cons σ ρ ih => simp only [List.cons_append, Ty.mutable, ih, Ty.at_append ρ h, Bool.and_assoc]

theorem Ty.viaMut_append {t u : Ty} {π : List Proj} (ρ : List Proj) (h : t.at π = some u) :
    t.viaMut (ρ ++ π) = (t.viaMut π || u.viaMut ρ) := by
  induction ρ with
  | nil => simp [Ty.viaMut]
  | cons σ ρ ih => simp only [List.cons_append, Ty.viaMut, ih, Ty.at_append ρ h, Bool.or_assoc]

theorem Ty.owned_prefix {t : Ty} {ρ π : List Proj} (h : t.owned (ρ ++ π) = true) : t.owned π = true := by
  induction ρ with
  | nil => exact h
  | cons σ ρ ih => simp only [List.cons_append, Ty.owned, Bool.and_eq_true] at h; exact ih h.1

theorem Ty.mutable_prefix {t : Ty} {ρ π : List Proj} (h : t.mutable (ρ ++ π) = true) :
    t.mutable π = true := by
  induction ρ with
  | nil => exact h
  | cons σ ρ ih => simp only [List.cons_append, Ty.mutable, Bool.and_eq_true] at h; exact ih h.1

theorem Ty.owned_mutable {t : Ty} {π : List Proj} (h : t.owned π = true) : t.mutable π = true := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.owned, Ty.mutable, Bool.and_eq_true] at h ⊢
    refine ⟨ih h.1, ?_⟩
    split <;> simp_all

/-- Without `&mut` and shared references on the way, there are no references at all. -/
theorem Ty.owned_of_not_viaMut {t : Ty} {π : List Proj} (h : t.mutable π = true) (hv : t.viaMut π = false) :
    t.owned π = true := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.mutable, Ty.viaMut, Ty.owned, Bool.and_eq_true, Bool.or_eq_false_iff] at h hv ⊢
    refine ⟨ih h.1 hv.1, ?_⟩
    have h₁ := h.2
    have h₂ := hv.2
    split
    · next r m u he => cases m <;> simp [he] at h₁ h₂
    · rfl

/-- A place behind a reference does not belong to its variable. -/
theorem Ty.not_owned {t u : Ty} {ρ : List Proj} {r : Region} {w : Mut} (h : t.at ρ = some (.ref r w u))
    (σ : Proj) (μ : List Proj) : t.owned (μ ++ σ :: ρ) = false := by
  refine Bool.eq_false_iff.2 fun ho => ?_
  have := Ty.owned_prefix ho
  simp [Ty.owned, h] at this

theorem Ty.not_mutable {t u : Ty} {ρ : List Proj} {r : Region} (h : t.at ρ = some (.ref r .shr u))
    (σ : Proj) (μ : List Proj) : t.mutable (μ ++ σ :: ρ) = false := by
  refine Bool.eq_false_iff.2 fun ho => ?_
  have := Ty.mutable_prefix ho
  simp [Ty.mutable, h] at this

/-- The only step from a pointer goes to what it points to. -/
theorem Ty.proj_deref {t u : Ty} (h : t.proj .deref = some u) :
    t = .box u ∨ ∃ r m, t = .ref r m u := by
  cases t <;> simp_all [Ty.proj]

/-- A path within a struct or an enum goes through no reference. -/
theorem Ty.fields_owned {t u : Ty} {ρ : List Proj} (h : t.at ρ = some u) (hd : .deref ∉ ρ) : t.owned ρ = true := by
  induction ρ generalizing u with
  | nil => rfl
  | cons σ ρ ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    simp only [List.mem_cons, not_or] at hd
    simp only [Ty.owned, ih hv hd.2, hv, Bool.true_and]
    split
    · next r m w he => exact absurd (Option.some.inj he) ((Ty.proj_fields h (Ne.symm hd.1)).1 r m w)
    · rfl

theorem Ty.fields_viaMut {t u : Ty} {ρ : List Proj} (h : t.at ρ = some u) (hd : .deref ∉ ρ) : t.viaMut ρ = false := by
  induction ρ generalizing u with
  | nil => rfl
  | cons σ ρ ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    simp only [List.mem_cons, not_or] at hd
    simp only [Ty.viaMut, ih hv hd.2, hv, Bool.false_or]
    split
    · next r w he => exact absurd (Option.some.inj he) ((Ty.proj_fields h (Ne.symm hd.1)).1 r .mut w)
    · rfl

/-! ## Same shape -/

theorem Ty.proj_erase (t : Ty) (σ : Proj) : t.erase.proj σ = (t.proj σ).map Ty.erase := by
  cases σ with
  | deref => cases t <;> rfl
  | _ => simp only [Ty.proj, ← Ty.erase_unfold]; cases t.unfold <;> rfl

theorem Ty.at_erase (t : Ty) (π : List Proj) : t.erase.at π = (t.at π).map Ty.erase := by
  induction π with
  | nil => rfl
  | cons σ π ih => simp only [Ty.at, ih]; cases t.at π <;> simp [Ty.proj_erase]

/-- The two have the same shape, if one looks into the definition of each. A new list is made with the type of the definition,
and put in a place with the type of the list. -/
def Ty.Like (s t : Ty) : Prop := s.unfold.erase = t.unfold.erase

theorem Ty.Like.of_eq {s t : Ty} (h : s.erase = t.erase) : s.Like t := by
  rw [Ty.Like, Ty.erase_unfold, Ty.erase_unfold, h]
theorem Ty.Like.refl (t : Ty) : t.Like t := rfl
theorem Ty.Like.symm {s t : Ty} (h : s.Like t) : t.Like s := Eq.symm h
theorem Ty.Like.trans {s t u : Ty} (h₁ : s.Like t) (h₂ : t.Like u) : s.Like u := Eq.trans h₁ h₂
theorem Ty.Like.unfold (t : Ty) : t.unfold.Like t := by rw [Ty.Like, Ty.unfold_unfold]

/-- A type like one that begins with a reference does so, too. -/
theorem Ty.erase_ref {t u : Ty} {r : Region} {m : Mut} (h : (Ty.ref r m u).Like t) :
    ∃ r' u', t = .ref r' m u' ∧ u.erase = u'.erase := by
  replace h : (Ty.ref 0 m u.erase) = t.unfold.erase := h
  rcases Ty.unfold_cases t with h' | ⟨_, _, _, _, ⟨_, _, h'⟩ | ⟨_, _, h'⟩⟩ <;> rw [h'] at h
  · cases t <;> simp only [Ty.erase, reduceCtorEq, Ty.ref.injEq, true_and] at h
    exact ⟨_, _, by rw [h.1], h.2⟩
  · cases h
  · cases h

theorem Ty.Like.proj {s t u : Ty} {σ : Proj} (h : s.Like t) (hu : s.proj σ = some u) :
    ∃ v, t.proj σ = some v ∧ u.erase = v.erase := by
  rcases Ty.proj_cases hu with ⟨rfl, rfl | ⟨r, m, rfl⟩⟩ | ⟨rfl, _, h'⟩ | ⟨rfl, _, h'⟩ | ⟨rfl, _, h'⟩ | ⟨rfl, _, h'⟩
  · replace h : (Ty.box u.erase) = t.unfold.erase := h
    rcases Ty.unfold_cases t with h' | ⟨_, _, _, _, ⟨_, _, h'⟩ | ⟨_, _, h'⟩⟩ <;> rw [h'] at h
    · cases t <;> simp only [Ty.erase, reduceCtorEq, Ty.box.injEq] at h
      exact ⟨_, rfl, h⟩
    · cases h
    · cases h
  · obtain ⟨r', u', rfl, he⟩ := Ty.erase_ref h; exact ⟨u', rfl, he⟩
  all_goals
    simp only [Ty.Like, h', Ty.erase] at h
    simp only [Ty.proj]
    cases ht : t.unfold <;> simp only [ht, Ty.erase, reduceCtorEq, Ty.pair.injEq, Ty.sum.injEq] at h
    first | exact ⟨_, rfl, h.1⟩ | exact ⟨_, rfl, h.2⟩

theorem Ty.erase_at_some {t t' u : Ty} (h : t.Like t') {π : List Proj} (hu : t.at π = some u) :
    ∃ u', t'.at π = some u' ∧ u.Like u' ∧ (π ≠ [] → u.erase = u'.erase) := by
  induction π generalizing u with
  | nil => simp only [Ty.at, Option.some.injEq] at hu; subst hu; exact ⟨t', rfl, h, fun h => (h rfl).elim⟩
  | cons σ π ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at hu
    obtain ⟨v, hv, hu⟩ := hu
    obtain ⟨v', hv', h', _⟩ := ih hv
    obtain ⟨u', hu', he⟩ := h'.proj hu
    exact ⟨u', by simp [Ty.at, hv', hu'], .of_eq he, fun _ => he⟩

theorem Ty.erase_at_none {t t' : Ty} (h : t.Like t') {π : List Proj} (hu : t.at π = none) : t'.at π = none := by
  cases h' : t'.at π with
  | none => rfl
  | some u => obtain ⟨_, h, _⟩ := Ty.erase_at_some h.symm h'; rw [hu] at h; cases h

theorem Ty.erase_mutable {t t' : Ty} (h : t.Like t') (π : List Proj) : t.mutable π = t'.mutable π := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.mutable, ih]
    congr 1
    cases hu : t.at π with
    | none => rw [Ty.erase_at_none h hu]
    | some u =>
      obtain ⟨u', hu', he, _⟩ := Ty.erase_at_some h hu
      rw [hu']
      split
      · next h' => cases h'; obtain ⟨_, _, rfl, _⟩ := Ty.erase_ref he; rfl
      · next h' =>
        split
        · next h'' => cases h''; obtain ⟨_, _, rfl, _⟩ := Ty.erase_ref he.symm; exact (h' _ _ rfl).elim
        · rfl

theorem Ty.erase_viaMut {t t' : Ty} (h : t.Like t') (π : List Proj) : t.viaMut π = t'.viaMut π := by
  induction π with
  | nil => rfl
  | cons σ π ih =>
    simp only [Ty.viaMut, ih]
    congr 1
    cases hu : t.at π with
    | none => rw [Ty.erase_at_none h hu]
    | some u =>
      obtain ⟨u', hu', he, _⟩ := Ty.erase_at_some h hu
      rw [hu']
      split
      · next h' => cases h'; obtain ⟨_, _, rfl, _⟩ := Ty.erase_ref he; rfl
      · next h' =>
        split
        · next h'' => cases h''; obtain ⟨_, _, rfl, _⟩ := Ty.erase_ref he.symm; exact (h' _ _ rfl).elim
        · rfl

/-! ## Lifetimes in types -/

/-- The lifetime of the reference at the end of the path. -/
def Ty.reg (t : Ty) (π : List Proj) : Option Region :=
  match t.at π with
  | some (.ref r _ _) => some r
  | _ => none

theorem Ty.reg_append {t u : Ty} {π : List Proj} (ρ : List Proj) (h : t.at π = some u) :
    t.reg (ρ ++ π) = u.reg ρ := by
  simp only [Ty.reg, Ty.at_append ρ h]

theorem Ty.reg_at {t : Ty} {π : List Proj} {r : Region} (h : t.reg π = some r) : ∃ m u, t.at π = some (.ref r m u) := by
  unfold Ty.reg at h
  split at h
  · next he => simp only [Option.some.injEq] at h; subst h; exact ⟨_, _, he⟩
  · cases h

theorem Ty.regions_proj {t u : Ty} {σ : Proj} (h : t.proj σ = some u) {r : Region} (hr : r ∈ u.regions) :
    r ∈ t.regions := by
  rcases Ty.proj_cases h with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact hr
  · exact .tail _ hr
  all_goals exact Ty.regions_unfold (by simp [h, Ty.regions, hr])

theorem Ty.regions_at {t u : Ty} {π : List Proj} (h : t.at π = some u) {r : Region} (hr : r ∈ u.regions) :
    r ∈ t.regions := by
  induction π generalizing u with
  | nil => simp only [Ty.at, Option.some.injEq] at h; rwa [h]
  | cons σ π ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    exact ih hv (Ty.regions_proj h hr)

theorem Ty.reg_mem {t : Ty} {π : List Proj} {r : Region} (h : t.reg π = some r) : r ∈ t.regions := by
  obtain ⟨m, u, h⟩ := Ty.reg_at h
  exact Ty.regions_at h (by simp [Ty.regions])

theorem Ty.mutRegions_proj {t u : Ty} {σ : Proj} (h : t.proj σ = some u) {r : Region} (hr : r ∈ u.mutRegions) :
    r ∈ t.mutRegions := by
  rcases Ty.proj_cases h with ⟨_, rfl | ⟨a, m, rfl⟩⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact hr
  · cases m with
    | shr => exact hr
    | «mut» => exact Ty.mutRegions_regions hr
  all_goals exact Ty.mutRegions_unfold (by simp [h, Ty.mutRegions, hr])

/-- The lifetime is behind a `&mut`. -/
theorem Ty.reg_viaMut {t : Ty} {π : List Proj} {r : Region} (h : t.reg π = some r) (hv : t.viaMut π = true) :
    r ∈ t.mutRegions := by
  obtain ⟨m, u, h⟩ := Ty.reg_at h
  have key : ∀ {π u}, t.at π = some u → t.viaMut π = true → ∀ r ∈ u.regions, r ∈ t.mutRegions := by
    intro π
    induction π with
    | nil => intro u _ h; simp [Ty.viaMut] at h
    | cons σ π ih =>
      intro u hu hv r hr
      simp only [Ty.at, Option.bind_eq_some_iff] at hu
      obtain ⟨v, hv', hu⟩ := hu
      by_cases hv₀ : t.viaMut π = true
      · exact ih hv' hv₀ r (Ty.regions_proj hu hr)
      · simp only [Ty.viaMut, hv₀, hv', Bool.false_or] at hv
        split at hv
        · next a w he =>
          simp only [Option.some.injEq] at he
          subst he
          have : r ∈ (Ty.ref a .mut w).mutRegions := by
            rcases Ty.proj_cases hu with ⟨_, h | ⟨_, _, h⟩⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
              simp only [Ty.unfold, reduceCtorEq, Ty.ref.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h; exact hr
          clear hu hr ih hv hv₀
          have down : ∀ {π u}, t.at π = some u → r ∈ u.mutRegions → r ∈ t.mutRegions := by
            intro π
            induction π with
            | nil => intro u h; simp only [Ty.at, Option.some.injEq] at h; rw [h]; exact id
            | cons σ π ih =>
              intro u h hr
              simp only [Ty.at, Option.bind_eq_some_iff] at h
              obtain ⟨v, hv, h⟩ := h
              exact ih hv (Ty.mutRegions_proj h hr)
          exact down hv' this
        · cases hv
  exact key h hv r (by simp [Ty.regions])

/-- `s <: t` if lifetimes are compared with `R`: `R a b` for each pair of lifetimes at the same place, and
also `R b a` for a pair behind `&mut`. If not `full`, then only the pairs behind `&mut` are compared. -/
def TyLe (R : Region → Region → Prop) (full : Bool) (s t : Ty) : Prop :=
  s.Like t ∧ ∀ π a b, s.reg π = some a → t.reg π = some b →
    (full = true ∨ s.viaMut π = true → R a b) ∧ (s.viaMut π = true → R b a)

theorem Ty.erase_reg {t t' : Ty} (h : t.Like t') {π : List Proj} {a : Region}
    (ha : t.reg π = some a) : ∃ b, t'.reg π = some b := by
  obtain ⟨m, u, ha⟩ := Ty.reg_at ha
  obtain ⟨v, hv, he, _⟩ := Ty.erase_at_some h ha
  obtain ⟨r, w, rfl, _⟩ := Ty.erase_ref he
  exact ⟨r, by simp [Ty.reg, hv]⟩

theorem TyLe.refl {R : Region → Region → Prop} {full : Bool} (hR : ∀ a, R a a) (t : Ty) : TyLe R full t t :=
  ⟨rfl, fun i a b ha hb => by cases ha.symm.trans hb; exact ⟨fun _ => hR a, fun _ => hR a⟩⟩

theorem TyLe.weaken {R : Region → Region → Prop} {full : Bool} {s t : Ty} (h : TyLe R true s t) :
    TyLe R full s t :=
  ⟨h.1, fun i a b ha hb => ⟨fun _ => (h.2 i a b ha hb).1 (.inl rfl), (h.2 i a b ha hb).2⟩⟩

theorem TyLe.trans {R : Region → Region → Prop} {full : Bool} (hR : ∀ {a b c}, R a b → R b c → R a c)
    {s t u : Ty} (h₁ : TyLe R full s t) (h₂ : TyLe R full t u) : TyLe R full s u := by
  refine ⟨h₁.1.trans h₂.1, fun i a c ha hc => ?_⟩
  have ⟨b, hb⟩ := Ty.erase_reg h₁.1 ha
  have x := h₁.2 i a b ha hb
  have y := h₂.2 i b c hb hc
  rw [← Ty.erase_viaMut h₁.1] at y
  exact ⟨fun h => hR (x.1 h) (y.1 h), fun h => hR (y.2 h) (x.2 h)⟩

/-- The relation passes on to the ends of paths, and behind `&mut` it is full and holds both ways. -/
theorem TyLe.at {R : Region → Region → Prop} {full : Bool} {s t s' t' : Ty} (h : TyLe R full s t) {π : List Proj}
    (hs : s.at π = some s') (ht : t.at π = some t') :
    TyLe R (full || s.viaMut π) s' t' ∧ (s.viaMut π = true → TyLe R true t' s') := by
  have he : s'.Like t' := by
    obtain ⟨_, h', he, _⟩ := Ty.erase_at_some h.1 hs
    cases ht.symm.trans h'; exact he
  have key := fun ρ a b (ha : s'.reg ρ = some a) (hb : t'.reg ρ = some b) =>
    h.2 (ρ ++ π) a b (by rwa [Ty.reg_append _ hs]) (by rwa [Ty.reg_append _ ht])
  simp only [Ty.viaMut_append _ hs, Bool.or_eq_true] at key
  refine ⟨⟨he, fun i a b ha hb => ⟨fun hv => (key i a b ha hb).1 ?_, fun hv => (key i a b ha hb).2 (.inr hv)⟩⟩,
    fun hk => ⟨he.symm, fun i a b ha hb =>
      ⟨fun _ => (key i b a hb ha).2 (.inl hk), fun _ => (key i b a hb ha).1 (.inr (.inl hk))⟩⟩⟩
  rwa [Bool.or_eq_true, or_assoc] at hv

/-- Only the pairs that are compared matter. -/
theorem TyLe.mono {R R' : Region → Region → Prop} {full : Bool} {s t : Ty} (h : TyLe R full s t)
    (h' : ∀ i a b, s.reg i = some a → t.reg i = some b →
      (full = true ∨ s.viaMut i = true → R a b → R' a b) ∧ (s.viaMut i = true → R b a → R' b a)) :
    TyLe R' full s t :=
  ⟨h.1, fun i a b ha hb =>
    have x := h.2 i a b ha hb
    have y := h' i a b ha hb
    ⟨fun hf => y.1 hf (x.1 hf), fun hv => y.2 hv (x.2 hv)⟩⟩

/-! ## The right-hand side of an assignment -/

section
variable {P : Program}

/-- `e` moves the value out of `p` as a whole, and `p` is behind a reference. -/
def Rvalue.Takes (P : Program) (e : Rvalue) (p : Place) : Prop := e = .make (.op (.move p)) ∧ p.owned P = false

theorem Rvalue.taken_iff {e : Rvalue} {p : Place} : e.taken P = some p ↔ e.Takes P p := by
  unfold Rvalue.taken Rvalue.Takes
  split
  · next q =>
    split
    · next h => simp only [reduceCtorEq, false_iff, not_and]; rintro ⟨⟩; simp [h]
    · next h =>
      simp only [Option.some.injEq, Rvalue.make.injEq, Expr.op.injEq, Operand.move.injEq]
      exact ⟨by rintro rfl; exact ⟨rfl, by simpa using h⟩, And.left⟩
  · next h => simp only [reduceCtorEq, false_iff, not_and]; exact fun he => absurd he (h p)

/-- All parts of a new value come from variables, or the whole value comes from behind a `&mut`. -/
theorem Rvalue.make_ty {a : Expr} {T : Ty} (h : (Rvalue.make a).ty P = some T) : a.ty P = some T ∨
    ∃ p, a = .op (.move p) ∧ p.owned P = false ∧ (P.ty p.var).mutable p.path = true ∧ (P.ty p.var).at p.path = some T := by
  unfold Rvalue.ty at h
  split at h
  · next p he =>
    cases he
    split at h
    · next hm =>
      cases ho : p.owned P with
      | true => exact .inl (by simp [Expr.ty, Operand.ty, ho, h])
      | false => exact .inr ⟨p, rfl, ho, hm, h⟩
    · cases h
  · next he => cases he; exact .inl h
  all_goals next he => cases he

theorem Rvalue.ty_make {a : Expr} {T : Ty} (h : a.ty P = some T) : (Rvalue.make a).ty P = some T := by
  unfold Rvalue.ty
  split
  · next p he =>
    cases he
    simp only [Expr.ty, Operand.ty] at h
    split at h
    · next own => rw [Place.mutable, Ty.owned_mutable own]; exact h
    · cases h
  · next he => cases he; exact h
  all_goals next he => cases he

theorem Rvalue.not_takes {a : Expr} {T : Ty} (h : a.ty P = some T) (p : Place) : ¬ (Rvalue.make a).Takes P p := by
  rintro ⟨h', own⟩
  cases h'
  simp [Expr.ty, Operand.ty, own] at h

theorem Rvalue.taken_make {a : Expr} {T : Ty} (h : a.ty P = some T) : (Rvalue.make a).taken P = none :=
  Option.eq_none_iff_forall_ne_some.2 fun p hp => Rvalue.not_takes h p (Rvalue.taken_iff.1 hp)

end
end Safety
