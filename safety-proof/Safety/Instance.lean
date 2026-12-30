/-
# Checked once, safe for every instance

If a function with black boxes has no error, then no instance of it has one (`Filling.accepted` at the end). The definitions
are in `Safety/Generic.lean`.

The lifetimes of an instance are those of the function, and *new* ones that come with the types in the black boxes. For the
loans, a new lifetime is like `'static`: nothing flows into it (`Covers`). For undeclared relations there is more to do: a
relation between a new lifetime and one of the function comes from a `T: 'a` (`Fills`).
-/
import Safety.Covers
import Safety.Variants

namespace Safety
open VP VP.Spec

/-! ## Undeclared relations -/

/-- What the relations in the facts `S` of an instance have to do with those in the facts `M` of the function. `rep` gives
the lifetime of the function for one of the instance, and 0 for a new one. `part g x`: the new lifetime `x` is in the type
for the type parameter with the lifetime `g`. -/
structure Fills (M S : VP.Facts) (new : Region → Prop) (rep : Region → Region) (part : Region → Region → Prop) : Prop where
  row : ∀ {a b p}, SubsetBase S a b p → a = b ∨ ¬ new a ∧ ¬ new b ∨ (∃ g, part g a ∧ SubsetBase M g (rep b) p) ∨ a = 0 ∨
    new b ∧ S.known_placeholder_subset.Has a b
  zero : ¬ new 0 ∧ rep 0 = 0
  injective : ∀ {a b}, ¬ new a → ¬ new b → rep a = rep b → a = b
  fresh : ∀ {a}, new a → rep a = 0
  static : ∀ {b}, new b → S.known_placeholder_subset.Has 0 b
  parameter : ∀ {g a}, part g a → M.universal_region.Has g ∧ ∀ x, rep x ≠ g
  /-- What the function declares, the instance declares, too. -/
  declared : ∀ {u v x}, M.known_placeholder_subset.Has u v → ¬ new x ∧ rep x = u ∨ part u x →
    ∃ y, ¬ new y ∧ rep y = v ∧ S.known_placeholder_subset.Has x y

theorem known_trans {f : VP.Facts} {a b c : Nat} (h : KnownPlaceholderSubset f a b) (h' : KnownPlaceholderSubset f b c) :
    KnownPlaceholderSubset f a c := by
  induction h' with
  | base h' => exact .step h h'
  | step _ h' ih => exact .step ih h'

namespace Fills
variable {M S : VP.Facts} {dM dS : VP.Directions} {loan : Nat → Nat} {new : Region → Prop} {rep : Region → Region}
  {part : Region → Region → Prop} (I : Fills M S new rep part) (C : Covers M S dM dS loan rep)
  (noDrops : ∀ x a, ¬ S.drop_of_var_derefs_origin.Has x a)

/-- From the new lifetime `a` there is a way through some `T: 'c` to the lifetime `c` of the function. -/
def Way (M S : VP.Facts) (part : Region → Region → Prop) (a c : Region) (p : Nat) : Prop :=
  ∃ g y, part g y ∧ (a = y ∨ KnownPlaceholderSubset S a y) ∧ Subset M g c p

include I in
theorem known {u v x : Nat} (h : KnownPlaceholderSubset M u v) (hx : ¬ new x ∧ rep x = u ∨ part u x) :
    ∃ y, ¬ new y ∧ rep y = v ∧ KnownPlaceholderSubset S x y := by
  induction h with
  | base h =>
    obtain ⟨y, hy, hr, h⟩ := I.declared h hx
    exact ⟨y, hy, hr, .base h⟩
  | step _ h ih =>
    obtain ⟨y, hy, hr, h₁⟩ := ih
    obtain ⟨z, hz, hr, h₂⟩ := I.declared h (.inl ⟨hy, hr⟩)
    exact ⟨z, hz, hr, .step h₁ h₂⟩

include I C noDrops in
theorem way {a b p : Nat} (h : Subset S a b p) (ha : new a) :
    a = b ∨ new b ∧ KnownPlaceholderSubset S a b ∨ Way M S part a (rep b) p := by
  induction h with
  | base h =>
    rcases I.row h with rfl | ⟨h, _⟩ | ⟨g, hg, h⟩ | rfl | ⟨hb, h⟩
    · exact .inl rfl
    · exact (h ha).elim
    · exact .inr (.inr ⟨g, _, hg, .inl rfl, .base h⟩)
    · exact (I.zero.1 ha).elim
    · exact .inr (.inl ⟨hb, .base h⟩)
  | trans _ h₂ ih₁ ih₂ =>
    rcases ih₁ ha with rfl | ⟨hb, h₁⟩ | ⟨g, y, hg, hy, h₁⟩
    · exact ih₂ ha
    · rcases ih₂ hb with rfl | ⟨hc, h₂⟩ | ⟨g, y, hg, hy, h₂⟩
      · exact .inr (.inl ⟨hb, h₁⟩)
      · exact .inr (.inl ⟨hc, known_trans h₁ h₂⟩)
      · exact .inr (.inr ⟨g, y, hg, .inr (hy.elim (fun e => e ▸ h₁) (known_trans h₁)), h₂⟩)
    · refine .inr (.inr ⟨g, y, hg, hy, ?_⟩)
      rcases C.subset_step noDrops h₂ with e | h₂
      · exact e ▸ h₁
      · exact .trans h₁ h₂
  | step _ he _ lb ih =>
    refine (ih ha).imp_right (Or.imp_right fun ⟨g, y, hg, hy, h⟩ => ⟨g, y, hg, hy, ?_⟩)
    have hp : CfgNode S _ := ⟨_, .inr he⟩
    exact .step h (C.edge he) (.inr (.inr ⟨(I.parameter hg).1, C.node hp⟩)) (C.live noDrops hp lb)

include I C noDrops in
/-- If every relation is declared in the function, then also in the instance. -/
theorem undeclared (accepted : ∀ a b p, ¬ SubsetError M a b p) (a b p : Nat) : ¬ SubsetError S a b p := by
  rintro ⟨hs, ha, hb, hk, ne⟩
  -- a relation that the function declares is declared in the instance
  have lift : ∀ {u x}, KnownPlaceholderSubset M u (rep b) → ¬ new x ∧ rep x = u ∨ part u x → KnownPlaceholderSubset S x b := by
    intro u x h hx
    obtain ⟨z, hz, hr, h⟩ := I.known h hx
    by_cases hb' : new b
    · have : z = 0 := I.injective hz I.zero.1 (by rw [hr, I.fresh hb', I.zero.2])
      exact .step (this ▸ h) (I.static hb')
    · exact I.injective hz hb' hr ▸ h
  by_cases ha' : new a
  · rcases I.way C noDrops hs ha' with h | ⟨_, h⟩ | ⟨g, y, hg, hy, h⟩
    · exact ne h
    · exact hk h
    · obtain ⟨hu, hn⟩ := I.parameter hg
      have : KnownPlaceholderSubset M g (rep b) := Classical.byContradiction fun hk =>
        accepted _ _ _ ⟨h, hu, C.signature.1 hb, hk, fun e => hn b e.symm⟩
      have := lift this (.inr hg)
      exact hk (hy.elim (fun e => e ▸ this) (known_trans · this))
  · by_cases e : rep a = rep b
    · by_cases hb' : new b
      · have : a = 0 := I.injective ha' I.zero.1 (by rw [e, I.fresh hb', I.zero.2])
        exact hk (this ▸ .base (I.static hb'))
      · exact ne (I.injective ha' hb' e)
    · have h := (C.subset_step noDrops hs).resolve_left e
      have : KnownPlaceholderSubset M (rep a) (rep b) := Classical.byContradiction fun hk =>
        accepted _ _ _ ⟨h, C.signature.1 ha, C.signature.1 hb, hk, e⟩
      exact hk (lift this (.inl ⟨ha', rfl⟩))

end Fills

/-! ## Types -/

theorem Ty.sub_regions {inv : Bool} {s t : Ty} {a b : Region} (h : (a, b) ∈ s.sub inv t) :
    (a ∈ s.regions ∨ a ∈ t.regions) ∧ (b ∈ s.regions ∨ b ∈ t.regions) := by
  have h : (a, b) ∈ (s.map id).sub inv (t.map id) := by rwa [Ty.map_id, Ty.map_id]
  obtain ⟨c, d, hc, hd, ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩ := Ty.sub_maps (h := id) (h' := id) id h
  · exact ⟨.inl hc, .inr hd⟩
  · exact ⟨.inr hd, .inl hc⟩

/-- Two versions of the same type, which differ in the lifetimes: `f` and `g` give them for each place in the type. -/
theorem Ty.sub_places {f g : Region → Region} {inv : Bool} {t : Ty} {x y : Region} (h : (x, y) ∈ (t.map f).sub inv (t.map g)) :
    ∃ i ∈ t.regions, x = f i ∧ y = g i ∨ (inv = true ∨ i ∈ t.mutRegions) ∧ x = g i ∧ y = f i := by
  induction t generalizing inv with
  | int => cases h
  | box t ih => exact ih h
  | ref r m t ih =>
    simp only [Ty.map, Ty.sub, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨r, .head _, .inl ⟨rfl, rfl⟩⟩
    · cases inv
      · cases h
      · simp only [if_true, List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨r, .head _, .inr ⟨.inl rfl, h⟩⟩
    · obtain ⟨i, hi, h⟩ := ih h
      refine ⟨i, .tail _ hi, h.imp_right fun ⟨h, e⟩ => ⟨?_, e⟩⟩
      cases m with
      | shr => simpa [Ty.mutRegions] using h
      | «mut» => exact .inr hi
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.map, Ty.sub, List.mem_append] at h
    simp only [Ty.regions, Ty.mutRegions, List.mem_append]
    rcases h with h | h
    · obtain ⟨i, hi, h⟩ := iht h
      exact ⟨i, .inl hi, h.imp_right fun ⟨h, e⟩ => ⟨h.imp_right .inl, e⟩⟩
    · obtain ⟨i, hi, h⟩ := ihu h
      exact ⟨i, .inr hi, h.imp_right fun ⟨h, e⟩ => ⟨h.imp_right .inr, e⟩⟩
  | named n co both =>
    have zip : ∀ {l : List Region} {x y}, (x, y) ∈ (l.map f).zip (l.map g) → ∃ i ∈ l, x = f i ∧ y = g i := by
      intro l x y h
      rw [List.zip_map'] at h
      obtain ⟨i, hi, h⟩ := List.mem_map.1 h
      cases h; exact ⟨i, hi, rfl, rfl⟩
    simp only [Ty.map, Ty.sub, List.mem_append, mem_relate] at h
    simp only [Ty.regions, Ty.mutRegions, List.mem_append]
    rcases h with (h | ⟨hi, h⟩) | h | ⟨_, h⟩ <;> obtain ⟨i, hm, h₁, h₂⟩ := zip h
    · exact ⟨i, .inl hm, .inl ⟨h₁, h₂⟩⟩
    · exact ⟨i, .inl hm, .inr ⟨.inl hi, h₂, h₁⟩⟩
    · exact ⟨i, .inr hm, .inl ⟨h₁, h₂⟩⟩
    · exact ⟨i, .inr hm, .inr ⟨.inr hm, h₂, h₁⟩⟩
  | recur d _ ih =>
    simp only [Ty.map, Ty.sub, Ty.map_varViaMut] at h
    obtain ⟨i, hi, h⟩ := ih h
    refine ⟨i, hi, h.imp_right fun ⟨h, e⟩ => ⟨?_, e⟩⟩
    simp only [Bool.or_eq_true] at h
    simp only [Ty.mutRegions]
    split
    · exact .inr hi
    · next hv => exact h.imp_left fun h => h.resolve_right hv
  | var => cases h

theorem Ty.erase_length {n n' : Nat} {co inv co' inv' : List Region}
    (h : (Ty.named n co inv).erase = (Ty.named n' co' inv').erase) :
    n = n' ∧ co.length = co'.length ∧ inv.length = inv'.length := by
  simp only [Ty.erase, Ty.named.injEq] at h
  exact ⟨h.1, by simpa using congrArg List.length h.2.1, by simpa using congrArg List.length h.2.2⟩

/-! ### Types without a loose `.var` -/

theorem Ty.close_closed {t : Ty} (h : t.closed = true) (d : Ty) : t.close d = t := by
  induction t with
  | var => cases h
  | box t ih | ref _ _ t ih => simp only [Ty.close, ih h]
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.closed, Bool.and_eq_true] at h
    simp only [Ty.close, iht h.1, ihu h.2]
  | _ => rfl

theorem Ty.map_closed (f : Region → Region) (t : Ty) : (t.map f).closed = t.closed := by
  induction t <;> simp_all [Ty.map, Ty.closed]

theorem Ty.varViaMut_closed {t : Ty} (h : t.closed = true) (m : Bool) : t.varViaMut m = false := by
  induction t generalizing m with
  | var => cases h
  | box t ih => exact ih h m
  | ref _ _ t ih => exact ih h _
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.closed, Bool.and_eq_true] at h
    simp only [Ty.varViaMut, iht h.1, ihu h.2, Bool.or_false]
  | _ => rfl

section fill
variable {type : Nat → Ty} {σ : Region → Region} {new : List Region}

theorem Ty.fits_nth {d : Ty} (h : d.fits type = true) (i : Nat) : (d.nth i).fits type = true := by
  induction d generalizing i with
  | pair t u _ ih =>
    simp only [Ty.fits, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i
  | _ => simp [Ty.nth, Ty.fits]

theorem Ty.fits_close {t d : Ty} (ht : t.fits type = true) (hd : d.fits type = true) : (t.close d).fits type = true := by
  induction t with
  | var => exact hd
  | box t ih | ref _ _ t ih => exact ih ht
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.fits, Ty.close, Bool.and_eq_true] at ht ⊢; exact ⟨iht ht.1, ihu ht.2⟩
  | _ => exact ht

theorem Ty.fits_unfold {t : Ty} (h : t.fits type = true) : t.unfold.fits type = true := by
  rcases Ty.unfold_cases t with h' | ⟨d, i, rfl, h', _⟩ <;> rw [h']
  · exact h
  · exact Ty.fits_close (Ty.fits_nth (d := d) h i) h

theorem Ty.fits_proj {t u : Ty} {τ : Proj} (ht : t.fits type = true) (h : t.proj τ = some u) : u.fits type = true := by
  rcases Ty.proj_cases h with ⟨_, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact ht
  · exact ht
  all_goals
    have := Ty.fits_unfold ht
    rw [h] at this
    simp only [Ty.fits, Bool.and_eq_true] at this
    first | exact this.1 | exact this.2

theorem Ty.fits_at {t u : Ty} {π : List Proj} (ht : t.fits type = true) (h : t.at π = some u) : u.fits type = true := by
  induction π generalizing u with
  | nil => cases h; exact ht
  | cons τ π ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    exact Ty.fits_proj (ih hv) h

theorem Ty.fill_varViaMut {t : Ty} (hf : t.fits type = true) (m : Bool) :
    (t.fill type σ new).varViaMut m = t.varViaMut m := by
  induction t generalizing m with
  | box t ih => exact ih hf m
  | ref _ _ t ih => exact ih hf _
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.fits, Bool.and_eq_true] at hf
    simp only [Ty.fill, Ty.varViaMut, iht hf.1, ihu hf.2]
  | named n co inv =>
    simp only [Ty.fits, Bool.and_eq_true] at hf
    exact Ty.varViaMut_closed ((Ty.map_closed ..).trans hf.1) m
  | _ => rfl

theorem Ty.fill_nth {d : Ty} {i : Nat} (h : d.nth i ≠ .int) :
    (d.fill type σ new).nth i = (d.nth i).fill type σ new := by
  induction d generalizing i with
  | pair t u _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih h
  | _ => exact absurd (by simp [Ty.nth]) h

theorem Ty.fill_close {t : Ty} (hf : t.fits type = true) (d : Ty) :
    (t.close d).fill type σ new = (t.fill type σ new).close (d.fill type σ new) := by
  induction t with
  | box t ih | ref _ _ t ih => simp only [Ty.close, Ty.fill, ih hf]
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.fits, Bool.and_eq_true] at hf
    simp only [Ty.close, Ty.fill, iht hf.1, ihu hf.2]
  | named n co inv =>
    simp only [Ty.fits, Bool.and_eq_true] at hf
    exact (Ty.close_closed ((Ty.map_closed ..).trans hf.1) _).symm
  | _ => rfl

/-- The definition of a struct or an enum stays that. (Where there is a black box, its place can be taken by one that has a
definition.) -/
theorem Ty.fill_unfold {t : Ty} (hf : t.fits type = true)
    (h : (∃ a b, t.unfold = .pair a b) ∨ ∃ a b, t.unfold = .sum a b) :
    (t.fill type σ new).unfold = t.unfold.fill type σ new := by
  cases t with
  | recur d i =>
    rcases Ty.unfold_cases (.recur d i) with h' | ⟨_, _, e, h', _⟩
    · rw [h'] at h; rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    cases e
    have hd : d.nth i ≠ .int := by
      intro e
      rw [h', e] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have e := Ty.fill_close (σ := σ) (new := new) (Ty.fits_nth (d := d) hf i) d
    rw [← Ty.fill_nth hd, ← h'] at e
    rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩ <;> rw [h] at e ⊢ <;> simp only [Ty.fill] at e ⊢ <;> simp only [Ty.unfold, ← e]
  | named => rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | _ => rfl

/-- A place in the type for a black box: a lifetime of the black box, a new one, or `'static`. -/
theorem inst_fill (co inv : List Region) (i : Nat) :
    (∃ h : i < co.length, inst ((co ++ inv).map σ ++ new) i = σ co[i]) ∨
      (co.length ≤ i ∧ ∃ h : i - co.length < inv.length, inst ((co ++ inv).map σ ++ new) i = σ inv[i - co.length]) ∨
      co.length + inv.length ≤ i ∧ inst ((co ++ inv).map σ ++ new) i = inst new (i - (co.length + inv.length)) := by
  simp only [inst]
  by_cases h : i < co.length
  · refine .inl ⟨h, ?_⟩
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_append_left h, List.getElem?_eq_getElem h]
    rfl
  by_cases h' : i - co.length < inv.length
  · refine .inr (.inl ⟨by omega, h', ?_⟩)
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_append_right (by omega),
      List.getElem?_eq_getElem h']
    rfl
  · refine .inr (.inr ⟨by omega, ?_⟩)
    rw [List.getElem?_append_right (by simp; omega)]
    simp

theorem inst_new (i : Nat) : inst new i ∈ new ∨ inst new i = 0 := by
  simp only [inst]
  cases h : new[i]? with
  | none => exact .inr rfl
  | some r => exact .inl (List.mem_of_getElem? h)

theorem Ty.fill_regions {t : Ty} {x : Region} (h : x ∈ (t.fill type σ new).regions) :
    (∃ r ∈ t.regions, x = σ r) ∨ x ∈ new ∨ x = 0 := by
  induction t with
  | int => cases h
  | box t ih => exact ih h
  | ref r m t ih =>
    simp only [Ty.fill, Ty.regions, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl ⟨r, .head _, rfl⟩
    · exact (ih h).imp_left fun ⟨r, hr, e⟩ => ⟨r, .tail _ hr, e⟩
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.fill, Ty.regions, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (iht h).imp_left fun ⟨r, hr, e⟩ => ⟨r, .inl hr, e⟩
    · exact (ihu h).imp_left fun ⟨r, hr, e⟩ => ⟨r, .inr hr, e⟩
  | named n co inv =>
    simp only [Ty.fill, Ty.map_regions, List.mem_map] at h
    obtain ⟨i, _, rfl⟩ := h
    simp only [Ty.regions, List.mem_append]
    rcases inst_fill (σ := σ) (new := new) co inv i with ⟨h, e⟩ | ⟨_, h, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact .inl ⟨_, .inl (List.getElem_mem h), rfl⟩
    · exact .inl ⟨_, .inr (List.getElem_mem h), rfl⟩
    · exact .inr (inst_new _)
  | recur d i ih => exact ih h
  | var => cases h

theorem Ty.fill_mutRegions {t : Ty} (hf : t.fits type = true) {x : Region} (h : x ∈ (t.fill type σ new).mutRegions) :
    (∃ r ∈ t.mutRegions, x = σ r) ∨ x ∈ new ∨ x = 0 := by
  induction t with
  | int => cases h
  | box t ih => exact ih hf h
  | ref r m t ih =>
    cases m with
    | shr => exact ih hf h
    | «mut» => exact Ty.fill_regions h
  | pair t u iht ihu | sum t u iht ihu =>
    simp only [Ty.fits, Bool.and_eq_true] at hf
    simp only [Ty.fill, Ty.mutRegions, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (iht hf.1 h).imp_left fun ⟨r, hr, e⟩ => ⟨r, .inl hr, e⟩
    · exact (ihu hf.2 h).imp_left fun ⟨r, hr, e⟩ => ⟨r, .inr hr, e⟩
  | recur d i ih =>
    simp only [Ty.fill, Ty.mutRegions, Ty.fill_varViaMut (t := d) hf] at h ⊢
    by_cases hv : d.varViaMut false = true
    · rw [if_pos hv] at h ⊢; exact Ty.fill_regions h
    · rw [if_neg hv] at h ⊢; exact ih hf h
  | var => cases h
  | named n co inv =>
    simp only [Ty.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
    simp only [Ty.fill, Ty.map_mutRegions, List.mem_map] at h
    obtain ⟨i, hi, rfl⟩ := h
    have := hf.2 i hi
    simp only [Ty.mutRegions]
    rcases inst_fill (σ := σ) (new := new) co inv i with ⟨h, e⟩ | ⟨_, h, e⟩ | ⟨_, e⟩ <;> rw [e]
    · omega
    · exact .inl ⟨_, List.getElem_mem h, rfl⟩
    · exact .inr (inst_new _)

theorem Ty.fill_proj {t u : Ty} {τ : Proj} (hf : t.fits type = true) (h : t.proj τ = some u) :
    (t.fill type σ new).proj τ = some (u.fill type σ new) := by
  rcases Ty.proj_cases h with ⟨rfl, rfl | ⟨_, _, rfl⟩⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
  · rfl
  · rfl
  all_goals simp only [Ty.proj, Ty.fill_unfold hf (by simp [h]), h, Ty.fill]

theorem Ty.fill_at {t u : Ty} {π : List Proj} (hf : t.fits type = true) (h : t.at π = some u) :
    (t.fill type σ new).at π = some (u.fill type σ new) := by
  induction π generalizing u with
  | nil => cases h; rfl
  | cons τ π ih =>
    simp only [Ty.at, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, h⟩ := h
    exact ⟨_, ih hv, Ty.fill_proj (Ty.fits_at hf hv) h⟩

theorem Ty.at_cons {t u : Ty} {τ : Proj} {π : List Proj} (h : t.at (τ :: π) = some u) :
    ∃ v, t.at π = some v ∧ v.proj τ = some u := by
  simpa only [Ty.at, Option.bind_eq_some_iff] using h

theorem Ty.fill_owned {t u : Ty} {π : List Proj} (hf : t.fits type = true) (h : t.at π = some u) :
    (t.fill type σ new).owned π = t.owned π := by
  induction π generalizing u with
  | nil => rfl
  | cons τ π ih =>
    obtain ⟨v, hv, h⟩ := Ty.at_cons h
    simp only [Ty.owned, ih hv, hv, Ty.fill_at hf hv]
    cases v with
    | named n co inv => cases τ <;> cases h
    | _ => rfl

theorem Ty.fill_mutable {t u : Ty} {π : List Proj} (hf : t.fits type = true) (h : t.at π = some u) :
    (t.fill type σ new).mutable π = t.mutable π := by
  induction π generalizing u with
  | nil => rfl
  | cons τ π ih =>
    obtain ⟨v, hv, h⟩ := Ty.at_cons h
    simp only [Ty.mutable, ih hv, hv, Ty.fill_at hf hv]
    cases v with
    | named n co inv => cases τ <;> cases h
    | ref r m v => cases m <;> rfl
    | _ => rfl

theorem Ty.fill_reborrow {t u : Ty} {π : List Proj} (hf : t.fits type = true) (r : Region) (h : t.at π = some u) :
    (t.fill type σ new).reborrow (σ r) π = (t.reborrow r π).map fun (a, b) => (σ a, σ b) := by
  induction π generalizing u with
  | nil => rfl
  | cons τ π ih =>
    obtain ⟨v, hv, h⟩ := Ty.at_cons h
    simp only [Ty.reborrow, hv, Ty.fill_at hf hv]
    cases v with
    | named n co inv => cases τ <;> cases h
    | ref a m v => cases m <;> simp [Ty.fill, ih hv]
    | _ => exact ih hv

theorem Ty.reborrow_regions {t : Ty} {r a b : Region} {π : List Proj} (h : (a, b) ∈ t.reborrow r π) :
    a ∈ t.regions ∧ b = r := by
  induction π with
  | nil => cases h
  | cons τ π ih =>
    simp only [Ty.reborrow] at h
    split at h
    · next hv =>
      cases List.mem_singleton.1 h
      exact ⟨Ty.regions_at hv (.head _), rfl⟩
    · next hv =>
      rcases List.mem_cons.1 h with h | h
      · cases h; exact ⟨Ty.regions_at hv (.head _), rfl⟩
      · exact ih h
    · exact ih h

theorem Ty.fits_erase {s t : Ty} (h : s.erase = t.erase) (hs : s.fits type = true) : t.fits type = true := by
  induction s generalizing t with
  | int => cases t <;> first | rfl | cases h
  | box s ih =>
    cases t with
    | box t => exact ih (t := t) (by simpa [Ty.erase] using h) hs
    | _ => cases h
  | ref r m s ih =>
    cases t with
    | ref r' m' t => simp only [Ty.erase, Ty.ref.injEq] at h; exact ih (t := t) h.2.2 hs
    | _ => cases h
  | pair s s' ih ih' =>
    cases t with
    | pair t t' =>
      simp only [Ty.fits, Bool.and_eq_true] at hs ⊢
      simp only [Ty.erase, Ty.pair.injEq] at h
      exact ⟨ih h.1 hs.1, ih' h.2 hs.2⟩
    | _ => cases h
  | sum s s' ih ih' =>
    cases t with
    | sum t t' =>
      simp only [Ty.fits, Bool.and_eq_true] at hs ⊢
      simp only [Ty.erase, Ty.sum.injEq] at h
      exact ⟨ih h.1 hs.1, ih' h.2 hs.2⟩
    | _ => cases h
  | named n co inv =>
    cases t with
    | named n' co' inv' =>
      obtain ⟨rfl, h, _⟩ := Ty.erase_length h
      simpa only [Ty.fits, h] using hs
    | _ => cases h
  | recur d i ih =>
    cases t with
    | recur d' i' => simp only [Ty.erase, Ty.recur.injEq] at h; exact ih (t := d') h.1 hs
    | _ => cases h
  | var => cases t <;> first | rfl | cases h

/-- What two types of the same shape require of the lifetimes, if other types are in place of their black boxes. -/
theorem Ty.fill_sub {s t : Ty} (he : s.erase = t.erase) (hf : s.fits type = true) {inv : Bool} {x y : Region}
    (h : (x, y) ∈ (s.fill type σ new).sub inv (t.fill type σ new)) :
    x = y ∨ ∃ a b, (a, b) ∈ s.sub inv t ∧ x = σ a ∧ y = σ b := by
  induction s generalizing t inv with
  | int => cases t <;> first | cases h | cases he
  | box s ih => cases t <;> first | cases he | exact ih (by simpa [Ty.erase] using he) hf h
  | ref r m s ih =>
    cases t <;> first
      | cases he
      | skip
    next r' m' t =>
    simp only [Ty.erase, Ty.ref.injEq, true_and] at he
    simp only [Ty.fill, Ty.sub, List.mem_cons, List.mem_append, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact .inr ⟨r, r', .inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · cases inv
      · cases h
      · simp only [if_true, List.mem_singleton, Prod.mk.injEq] at h ⊢
        exact .inr ⟨r', r, .inr (.inl ⟨rfl, rfl⟩), h⟩
    · exact (ih he.2 hf h).imp_right fun ⟨a, b, h, e⟩ => ⟨a, b, .inr (.inr h), e⟩
  | pair s s' ih ih' | sum s s' ih ih' =>
    simp only [Ty.fits, Bool.and_eq_true] at hf
    cases t <;> first
      | cases he
      | skip
    all_goals
      simp only [Ty.erase, Ty.pair.injEq, Ty.sum.injEq] at he
      simp only [Ty.fill, Ty.sub, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (ih he.1 hf.1 h).imp_right fun ⟨a, b, h, e⟩ => ⟨a, b, .inl h, e⟩
      · exact (ih' he.2 hf.2 h).imp_right fun ⟨a, b, h, e⟩ => ⟨a, b, .inr h, e⟩
  | recur d i ih =>
    cases t <;> first
      | cases he
      | skip
    next d' i' =>
    simp only [Ty.erase, Ty.recur.injEq] at he
    simp only [Ty.fill, Ty.sub, Ty.fill_varViaMut (t := d) hf] at h ⊢
    exact ih he.1 hf h
  | var => cases t <;> first | cases h | cases he
  | named n co both =>
    cases t <;> first
      | cases he
      | skip
    next n' co' both' =>
    obtain ⟨rfl, hc, hb⟩ := Ty.erase_length he
    simp only [Ty.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
    have zip : ∀ {l l' : List Region} {j : Nat} (h : j < l.length) (h' : j < l'.length), (l[j], l'[j]) ∈ l.zip l' := by
      intro l l' j h h'
      rw [← List.getElem_zip (h := by simp; omega)]
      exact List.getElem_mem _
    obtain ⟨i, _, h⟩ := Ty.sub_places h
    simp only [Ty.sub, List.mem_append, mem_relate]
    rcases inst_fill (σ := σ) (new := new) co both i with ⟨h₁, e₁⟩ | ⟨h₀, h₁, e₁⟩ | ⟨h₁, e₁⟩ <;>
      rcases inst_fill (σ := σ) (new := new) co' both' i with ⟨h₂, e₂⟩ | ⟨h₀', h₂, e₂⟩ | ⟨h₂, e₂⟩ <;>
      first | omega | skip
    · rw [e₁, e₂] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
      · exact .inr ⟨_, _, .inl (.inl (zip h₁ h₂)), rfl, rfl⟩
      · refine .inr ⟨_, _, .inl (.inr ⟨hi.resolve_right fun hi => ?_, zip h₁ h₂⟩), rfl, rfl⟩
        have := hf.2 i hi
        omega
    · rw [e₁, e₂] at h
      have hz : (both[i - co.length], both'[i - co'.length]) ∈ both.zip both' := by
        have := zip h₁ (l' := both') (by omega)
        simpa only [hc] using this
      rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact .inr ⟨_, _, .inr (.inl hz), rfl, rfl⟩
      · exact .inr ⟨_, _, .inr (.inr ⟨trivial, hz⟩), rfl, rfl⟩
    · rw [e₁, e₂, hc, hb] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact .inl rfl

end fill

/-! ## Lifetimes -/

/-- Not the lifetime for a type parameter. -/
def Generic.Plain (G : Generic) (r : Region) : Prop := r < G.ordinary ∨ G.fn.sig.lifetimes ≤ r

namespace Filling

/-- A new lifetime. -/
def New (φ : Filling) (G : Generic) (x : Region) : Prop := G.ordinary ≤ x ∧ x < G.ordinary + φ.new

/-- Back from the lifetimes of the instance to those of the function. -/
def rep (φ : Filling) (G : Generic) (x : Region) : Region :=
  if x < G.ordinary then x else if x < G.ordinary + φ.new then 0 else x - φ.new + G.params

/-- The new lifetime `x` is in the type for the type parameter with the lifetime `g`. -/
def Part (φ : Filling) (G : Generic) (g x : Region) : Prop :=
  (G.ordinary ≤ g ∧ g < G.fn.sig.lifetimes) ∧ x ∈ φ.stands G g

section lifetimes
variable {φ : Filling} {G : Generic} (h₀ : 0 < G.ordinary)

theorem mem_news {x : Region} : x ∈ φ.news G ↔ φ.New G x := by
  simp only [news, List.mem_map, List.mem_range, New]
  exact ⟨fun ⟨a, h, e⟩ => by omega, fun h => ⟨x - G.ordinary, by omega, by omega⟩⟩

include h₀

theorem ordinary_add : G.ordinary + G.params = G.fn.sig.lifetimes := by
  simp only [Generic.ordinary] at *; omega

theorem rep_region {r : Region} (h : G.Plain r) : φ.rep G (φ.region G r) = r := by
  have := ordinary_add h₀
  simp only [rep, region, Generic.Plain] at *
  split
  · rfl
  · rw [if_neg (by omega), if_neg (by omega)]; omega

theorem region_old {r : Region} (h : G.Plain r) : ¬ φ.New G (φ.region G r) := by
  have := ordinary_add h₀
  simp only [New, region, Generic.Plain] at *
  split <;> omega

theorem region_rep {x : Region} (h : ¬ φ.New G x) : φ.region G (φ.rep G x) = x ∧ G.Plain (φ.rep G x) := by
  have := ordinary_add h₀
  simp only [New, rep, region, Generic.Plain] at *
  by_cases hx : x < G.ordinary
  · simp only [if_pos hx]; exact ⟨trivial, .inl hx⟩
  · simp only [if_neg hx, if_neg (show ¬ x < G.ordinary + φ.new by omega)]
    rw [if_neg (by omega)]; omega

omit h₀ in
theorem rep_new {x : Region} (h : φ.New G x) : φ.rep G x = 0 := by
  simp only [New, rep] at *
  rw [if_neg (by omega), if_pos h.2]

theorem region_zero : φ.region G 0 = 0 := by simp only [region, if_pos h₀]
theorem rep_zero : φ.rep G 0 = 0 := by simp only [rep, if_pos h₀]
omit h₀ in
theorem old_zero (h₀ : 0 < G.ordinary) : ¬ φ.New G 0 := fun h => by simp only [New] at h; omega

omit h₀ in
theorem part_new {g x : Region} (h : φ.Part G g x) : φ.New G x := by
  obtain ⟨hg, h⟩ := h
  simp only [stands, if_pos hg, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨i, ⟨_, hi⟩, rfl⟩ := h
  exact ⟨by omega, by omega⟩

omit h₀ in
theorem stands_plain {a : Region} (h : G.Plain a) : φ.stands G a = [φ.region G a] := by
  simp only [stands, Generic.Plain] at *
  rw [if_neg (by omega)]

omit h₀ in
theorem mem_relations {bounds : List (Region × Region)} {x y : Region} :
    (x, y) ∈ φ.relations G bounds ↔ ∃ a b, (a, b) ∈ bounds ∧ x ∈ φ.stands G a ∧ y = φ.region G b := by
  simp only [relations, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, h, _, hx, rfl, rfl⟩; exact ⟨a, b, h, hx, rfl⟩
  · rintro ⟨a, b, h, hx, rfl⟩; exact ⟨a, b, h, x, hx, rfl, rfl⟩

end lifetimes

/-! ## Relations -/

/-- Where a relation between lifetimes in the instance comes from. `rows` are the ones in the function. -/
def Row (φ : Filling) (G : Generic) (rows : List (Region × Region)) (x y : Region) : Prop :=
  x = y ∨ (∃ a b, (a, b) ∈ rows ∧ G.Plain a ∧ G.Plain b ∧ x = φ.region G a ∧ y = φ.region G b) ∨
    (∃ g b, φ.Part G g x ∧ (g, b) ∈ rows ∧ G.Plain b ∧ y = φ.region G b ∧ (b = 0 ∨ (0, b) ∈ rows)) ∨
    φ.New G y ∧ (x = 0 ∨ φ.New G x ∧ (x, y) ∈ (φ.sig G).bounds)

theorem Row.mono {φ : Filling} {G : Generic} {rows rows' : List (Region × Region)} {x y : Region} (h : φ.Row G rows x y)
    (sub : ∀ r ∈ rows, r ∈ rows') : φ.Row G rows' x y :=
  h.imp_right (Or.imp (fun ⟨a, b, h, h'⟩ => ⟨a, b, sub _ h, h'⟩) (Or.imp_left
    fun ⟨g, b, hg, h, hb, e, h'⟩ => ⟨g, b, hg, sub _ h, hb, e, h'.imp_right (sub _)⟩))

section program
variable {φ : Filling} {G : Generic} {K C : Crate}

local notation "P" => Fn.program C (Generic.fn G)
local notation "Q" => Fn.program K (Filling.fn φ G)
local notation "fill" => Filling.ty φ G
local notation "σ" => Filling.region φ G

theorem vars : (φ.fn G).vars = G.fn.vars.map fill := by simp [Fn.vars, fn, sig]

theorem ty_var (x : Var) : Program.ty Q x = fill (Program.ty P x) := by
  simp only [Fn.program, vars, List.getElem?_map]
  cases G.fn.vars[x]? <;> rfl

theorem code (n : Node) : (φ.fn G).code[n]? = G.fn.code[n]?.map (φ.instr G n) := by
  simp only [fn, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases G.fn.code[n]? <;> simp

section
variable (fits : ∀ x, ((G.fn.program C).ty x).fits φ.type = true)
include fits

theorem place_ty {p : Place} {t : Ty} (h : p.ty P = some t) : p.ty Q = some (fill t) := by
  simp only [Place.ty, ty_var (K := K) (C := C)] at *
  exact Ty.fill_at (fits _) h

theorem place_mutable {p : Place} {t : Ty} (h : p.ty P = some t) : p.mutable Q = p.mutable P := by
  simp only [Place.mutable, ty_var (K := K) (C := C)]
  exact Ty.fill_mutable (fits _) h

theorem operand_ty {o : Operand} {s s' : Ty} (h : o.ty P = some s) (h' : o.ty Q = some s') : s' = fill s := by
  cases o with
  | const n => cases h; cases h'; rfl
  | copy p =>
    simp only [Operand.ty, Option.filter_eq_some_iff] at h h'
    rw [place_ty fits h.1] at h'
    exact (Option.some.inj h'.1).symm
  | move p =>
    simp only [Operand.ty] at h h'
    split at h; rotate_left
    · cases h
    split at h'; rotate_left
    · cases h'
    rw [place_ty fits h] at h'
    exact (Option.some.inj h').symm

theorem expr_ty {e : Expr} {s s' : Ty} (h : e.ty P = some s) (h' : (φ.expr G e).ty Q = some s') : s' = fill s := by
  induction e generalizing s s' with
  | op o => exact operand_ty fits h h'
  | pair a b iha ihb =>
    simp only [expr, Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h h'
    obtain ⟨t, ht, u, hu, rfl⟩ := h
    obtain ⟨t', ht', u', hu', rfl⟩ := h'
    rw [iha ht ht', ihb hu hu']; rfl
  | left a u ih | right u a ih =>
    simp only [expr, Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h h'
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t', ht', rfl⟩ := h'
    rw [ih ht ht']; rfl

theorem rvalue_ty {e : Rvalue} {s s' : Ty} (h : e.ty P = some s) (h' : (φ.rvalue G e).ty Q = some s') : s' = fill s := by
  cases e with
  | make e =>
    cases e with
    | op o =>
      cases o with
      | move p =>
        simp only [rvalue, expr, Rvalue.ty] at h h'
        split at h; rotate_left
        · cases h
        split at h'; rotate_left
        · cases h'
        rw [place_ty fits h] at h'
        exact (Option.some.inj h').symm
      | const n => exact expr_ty fits (e := .op (.const n)) h h'
      | copy p => exact expr_ty fits (e := .op (.copy p)) h h'
    | pair a b => exact expr_ty fits (e := .pair a b) h h'
    | left a u => exact expr_ty fits (e := .left a u) h h'
    | right u a => exact expr_ty fits (e := .right u a) h h'
  | ref r m p =>
    cases m <;> simp only [rvalue, Rvalue.ty] at h h'
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [place_ty fits ht] at h'
      exact (Option.some.inj h').symm
    · split at h; rotate_left
      · cases h
      split at h'; rotate_left
      · cases h'
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [place_ty fits ht] at h'
      exact (Option.some.inj h').symm
  | box o =>
    simp only [rvalue, Rvalue.ty, Option.map_eq_some_iff] at h h'
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t', ht', rfl⟩ := h'
    rw [operand_ty fits ht ht']; rfl
  | compute e two =>
    simp only [rvalue, Rvalue.ty, Option.map_eq_some_iff] at h h'
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t', ht', rfl⟩ := h'
    cases two <;> rfl
  | tag p values =>
    simp only [rvalue, Rvalue.ty] at h h'
    split at h; rotate_left
    · cases h
    split at h'; rotate_left
    · cases h'
    cases h; cases h'; rfl
  | input => cases h; cases h'; rfl

end

/-- What a new struct or enum is compared with is one in the instance, too. -/
theorem goal_ty {e : Rvalue} {s t : Ty} (hf : t.fits φ.type = true) (hs : e.ty P = some s)
    (he : s.erase = (e.goal t).erase) : (φ.rvalue G e).goal (fill t) = fill (e.goal t) := by
  cases e with
  | make e =>
    cases e with
    | op o => rfl
    | pair a b =>
      simp only [Rvalue.ty, Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨_, _, _, _, rfl⟩ := hs
      refine Ty.fill_unfold hf (.inl ?_)
      replace he : Ty.pair _ _ = t.unfold.erase := he
      cases h : t.unfold <;> rw [h] at he <;> first | cases he; done | exact ⟨_, _, rfl⟩
    | left a u | right u a =>
      simp only [Rvalue.ty, Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨_, _, rfl⟩ := hs
      refine Ty.fill_unfold hf (.inr ?_)
      replace he : Ty.sum _ _ = t.unfold.erase := he
      cases h : t.unfold <;> rw [h] at he <;> first | cases he; done | exact ⟨_, _, rfl⟩
  | _ => rfl

/-! ### The lifetimes in the type of an expression -/

theorem place_regions {p : Place} {s : Ty} (h : p.ty P = some s) {r : Region} (hr : r ∈ s.regions) :
    ∃ t ∈ G.fn.vars, r ∈ t.regions := by
  have := Ty.regions_at h hr
  simp only [Fn.program] at this
  cases ht : G.fn.vars[p.var]? with
  | none => simp [ht, Ty.regions] at this
  | some t => exact ⟨t, List.mem_of_getElem? ht, by simpa [ht] using this⟩

theorem operand_regions {o : Operand} {s : Ty} (h : o.ty P = some s) {r : Region} (hr : r ∈ s.regions) :
    ∃ t ∈ G.fn.vars, r ∈ t.regions := by
  cases o with
  | const n => cases h; cases hr
  | copy p => exact place_regions (Option.filter_eq_some_iff.1 h).1 hr
  | move p =>
    simp only [Operand.ty] at h
    split at h
    · exact place_regions h hr
    · cases h

theorem expr_regions {e : Expr} {s : Ty} (h : e.ty P = some s) {r : Region} (hr : r ∈ s.regions) :
    (∃ t ∈ G.fn.vars, r ∈ t.regions) ∨ r ∈ e.regions := by
  induction e generalizing s with
  | op o => exact .inl (operand_regions h hr)
  | pair a b iha ihb =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, u, hu, rfl⟩ := h
    simp only [Ty.regions, Expr.regions, List.mem_append] at hr ⊢
    exact hr.elim (fun h => (iha ht h).imp_right .inl) fun h => (ihb hu h).imp_right .inr
  | left a u ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp only [Ty.regions, Expr.regions, List.mem_append] at hr ⊢
    exact hr.elim (fun h => (ih ht h).imp_right .inl) fun h => .inr (.inr h)
  | right u a ih =>
    simp only [Expr.ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp only [Ty.regions, Expr.regions, List.mem_append] at hr ⊢
    exact hr.elim (fun h => .inr (.inl h)) fun h => (ih ht h).imp_right .inr

theorem rvalue_regions {e : Rvalue} {s : Ty} (h : e.ty P = some s) {r : Region} (hr : r ∈ s.regions) :
    (∃ t ∈ G.fn.vars, r ∈ t.regions) ∨ r ∈ e.regions := by
  cases e with
  | make e =>
    rcases Rvalue.make_ty h with h | ⟨p, _, _, _, h⟩
    · exact expr_regions h hr
    · exact .inl (place_regions (p := p) h hr)
  | ref a m p =>
    have key : ∀ {t}, p.ty P = some t → r ∈ (Ty.ref a m t).regions →
        (∃ t ∈ G.fn.vars, r ∈ t.regions) ∨ r ∈ (Rvalue.ref a m p).regions := by
      intro t ht hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact .inr (by simp [Rvalue.regions])
      · have := Ty.regions_at ht hr
        simp only [Fn.program] at this
        cases ht : G.fn.vars[p.var]? with
        | none => simp [ht, Ty.regions] at this
        | some t => exact .inl ⟨t, List.mem_of_getElem? ht, by simpa [ht] using this⟩
    cases m <;> simp only [Rvalue.ty] at h
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      exact key ht hr
    · split at h; rotate_left
      · cases h
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      exact key ht hr
  | box o =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact .inl (operand_regions ht hr)
  | compute e two =>
    simp only [Rvalue.ty, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    cases two <;> cases hr
  | tag p values =>
    simp only [Rvalue.ty] at h
    split at h <;> cases h
    cases hr
  | input => cases h; cases hr

/-! ### What is assumed -/

/-- What the proof uses of a function that was checked, and of an instance of it. -/
structure Good (φ : Filling) (G : Generic) (K C : Crate) : Prop where
  pos : 0 < G.ordinary
  /-- The function, with the signatures of those that it calls. -/
  valid : G.fn.valid C = true
  /-- The instance in the program. -/
  valid' : (φ.fn G).valid K = true
  plain : ∀ t ∈ G.fn.vars, ∀ r ∈ t.regions, G.Plain r
  bounds : ∀ a b, (a, b) ∈ G.fn.sig.bounds → G.Plain b
  rvalue : ∀ {n : Node} {p : Place} {e : Rvalue} {m : Node}, G.fn.code[n]? = some (Instr.assign p e m) → ∀ r ∈ e.regions, G.Plain r
  call : ∀ {n d f : Nat} {ρ : List Region} {args : List Operand} {m : Node} {u : Option Node}, G.fn.code[n]? = some (Instr.call d f ρ args m u) → ∃ g F, (C[f]?.map Fn.sig) = some g ∧
    K[(φ.call n).1]? = some F ∧ φ.fitsSig G (g.at ρ) (F.sig.at (φ.call n).2) = true ∧
    (∀ t ∈ (g.at ρ).output :: (g.at ρ).inputs, ∀ r ∈ t.regions, G.Plain r) ∧
    ∀ a b, (a, b) ∈ (g.at ρ).bounds → G.Plain b ∧ (G.Plain a ∨ b = 0 ∨ (0, b) ∈ (g.at ρ).bounds)
  fits : ∀ t ∈ G.fn.vars, t.fits φ.type = true

theorem good (valid : G.fn.valid C = true) (valid' : (φ.fn G).valid K = true)
    (clean : G.clean (fun f => C[f]?.map Fn.sig) = true) (fits : φ.fits G K (fun f => C[f]?.map Fn.sig) = true) :
    Good φ G K C := by
  simp only [Generic.clean, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall] at clean
  obtain ⟨⟨⟨pos, plain⟩, bounds⟩, code⟩ := clean
  simp only [Filling.fits, Bool.and_eq_true, List.all_eq_true, Prod.forall] at fits
  refine ⟨pos, valid, valid', plain, bounds, fun {n p e m} h r hr => ?_, fun {n d f ρ args m u} h => ?_, fits.1⟩
  · have := code _ (List.mem_of_getElem? h)
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this r hr
  · have h₁ := code _ (List.mem_of_getElem? h)
    have h₂ := fits.2 _ n (List.mem_zipIdx_iff_getElem?.2 h)
    simp only at h₁ h₂
    cases hg : C[f]?.map Fn.sig with
    | none => rw [hg] at h₁; cases h₁
    | some g =>
      rw [hg] at h₁ h₂
      cases hF : K[(φ.call n).1]? with
      | none => rw [hF] at h₂; cases h₂
      | some F =>
        rw [hF] at h₂
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall, Bool.or_eq_true, beq_iff_eq,
          List.contains_iff_mem] at h₁
        exact ⟨g, F, rfl, rfl, h₂, h₁.1, fun a b h => ⟨(h₁.2 a b h).1, or_assoc.1 (h₁.2 a b h).2⟩⟩

variable (good : Good φ G K C)
include good

namespace Good

theorem fits_var (x : Var) : ((P).ty x).fits φ.type = true := by
  simp only [Fn.program]
  cases h : G.fn.vars[x]? with
  | none => rfl
  | some t => exact good.fits t (List.mem_of_getElem? h)

theorem plain_var {x : Var} {r : Region} (h : r ∈ (Program.ty P x).regions) : G.Plain r := by
  simp only [Fn.program] at h
  cases ht : G.fn.vars[x]? with
  | none => simp [ht, Ty.regions] at h
  | some t => exact good.plain t (List.mem_of_getElem? ht) r (by simpa [ht] using h)

theorem fits_operand {o : Operand} {s : Ty} (h : o.ty P = some s) : s.fits φ.type = true := by
  cases o with
  | const n => cases h; rfl
  | copy p => exact Ty.fits_at (good.fits_var _) (Option.filter_eq_some_iff.1 h).1
  | move p =>
    simp only [Operand.ty] at h
    split at h
    · exact Ty.fits_at (good.fits_var _) h
    · cases h

theorem typed {n : Node} {i : Instr} (h : G.fn.code[n]? = some i) : i.wellTyped P = true := by
  have := good.valid
  simp only [Fn.valid, Fn.wellTyped, Bool.and_eq_true, List.all_eq_true] at this
  exact (this.1.1 i (List.mem_of_getElem? h)).1

omit good in
/-- Relations between two types, each of which has only lifetimes that occur in types. -/
theorem sub_row {s t : Ty} (he : s.erase = t.erase) (hf : t.fits φ.type = true) (hs : ∀ r ∈ s.regions, G.Plain r)
    (ht : ∀ r ∈ t.regions, G.Plain r) {x y : Region} (h : (x, y) ∈ (fill s).sub false (fill t)) :
    φ.Row G (s.sub false t) x y := by
  refine (Ty.fill_sub he (Ty.fits_erase he.symm hf) h).imp_right fun ⟨a, b, h, e⟩ => .inl ⟨a, b, h, ?_, ?_, e⟩
  · exact (Ty.sub_regions h).1.elim (hs a) (ht a)
  · exact (Ty.sub_regions h).2.elim (hs b) (ht b)

/-- The place that is borrowed is one in the function. -/
theorem borrowed {n : Node} {p : Place} {r : Region} {w : Mut} {q : Place} {m : Node}
    (hc : G.fn.code[n]? = some (.assign p (.ref r w q) m)) : ∃ u, q.ty P = some u := by
  have wt := good.typed hc
  simp only [Instr.wellTyped, Bool.and_eq_true, beq_iff_eq] at wt
  obtain ⟨⟨⟨⟨_, hp⟩, _⟩, he⟩, _⟩ := wt
  obtain ⟨t, hp⟩ := Option.isSome_iff_exists.1 hp
  rw [hp] at he
  obtain ⟨s, hs, _⟩ := Option.map_eq_some_iff.1 he
  cases w <;> simp only [Rvalue.ty] at hs
  · obtain ⟨u, hu, _⟩ := Option.map_eq_some_iff.1 hs; exact ⟨u, hu⟩
  · split at hs
    · obtain ⟨u, hu, _⟩ := Option.map_eq_some_iff.1 hs; exact ⟨u, hu⟩
    · cases hs

theorem assign_row {n : Node} {p : Place} {e : Rvalue} {m : Node} (hi : G.fn.code[n]? = some (.assign p e m)) {x y : Region}
    (h : (x, y) ∈ (φ.instr G n (.assign p e m)).subsets Q) : φ.Row G ((Instr.assign p e m).subsets P) x y := by
  have wt := good.typed hi
  simp only [Instr.wellTyped, Bool.and_eq_true, beq_iff_eq] at wt
  obtain ⟨⟨⟨⟨_, hp⟩, _⟩, he⟩, _⟩ := wt
  obtain ⟨t, hp⟩ := Option.isSome_iff_exists.1 hp
  rw [hp] at he
  obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.1 he
  have ft := Ty.fits_at (good.fits_var _) hp
  -- a new list is made with the type of its definition
  have gf : (e.goal t).fits φ.type = true := by
    unfold Rvalue.goal; split <;> first | exact ft | exact Ty.fits_unfold ft
  have gr : ∀ {r}, r ∈ (e.goal t).regions → r ∈ t.regions := by
    unfold Rvalue.goal; split <;> first | exact id | exact Ty.regions_unfold
  simp only [instr, Instr.subsets, List.mem_append, place_ty good.fits_var hp] at h
  rcases h with h | h
  · cases hs' : (φ.rvalue G e).ty Q with
    | none => rw [hs'] at h; cases h
    | some s' =>
      rw [hs', rvalue_ty good.fits_var hs hs'] at h
      simp only [goal_ty ft hs he] at h
      refine (sub_row he gf (fun r hr => ?_) (fun r hr => ?_) h).mono fun r hr => ?_
      · exact (rvalue_regions hs hr).elim (fun ⟨t, ht, h⟩ => good.plain t ht r h) (good.rvalue hi r)
      · exact good.plain_var (Ty.regions_at hp (gr hr))
      · simp only [Instr.subsets, hs, hp, List.mem_append]; exact .inl hr
  · cases e with
    | ref r w q =>
      obtain ⟨u, hu⟩ := good.borrowed hi
      simp only [Filling.rvalue, ty_var (K := K) (C := C)] at h
      have h : (x, y) ∈ ((Program.ty P q.var).fill φ.type σ (φ.news G)).reborrow (σ r) q.path := h
      rw [Ty.fill_reborrow (good.fits_var _) r hu] at h
      obtain ⟨⟨a, b⟩, h', hab⟩ := List.mem_map.1 h
      cases hab
      obtain ⟨ha, rfl⟩ := Ty.reborrow_regions h'
      exact .inr (.inl ⟨a, b, by simp only [Instr.subsets, List.mem_append]; exact .inr h', good.plain_var ha,
        good.rvalue hi b (by simp [Rvalue.regions]), rfl, rfl⟩)
    | _ => cases h

theorem call_row {n : Node} {d f : Nat} {ρ : List Region} {args : List Operand} {m : Node}
    {u : Option Node} (hi : G.fn.code[n]? = some (.call d f ρ args m u)) {x y : Region}
    (h : (x, y) ∈ (φ.instr G n (.call d f ρ args m u)).subsets Q) : φ.Row G ((Instr.call d f ρ args m u).subsets P) x y := by
  obtain ⟨g, F, hg, hF, fit, plain, bounds⟩ := good.call hi
  have wt := good.typed hi
  have hs : (P).sigs f = some g := hg
  have hs' : (Q).sigs (φ.call n).1 = some F.sig := by simp only [Fn.program, hF, Option.map_some]
  simp only [Instr.wellTyped, hs, Bool.and_eq_true, beq_iff_eq] at wt
  obtain ⟨⟨_, ha⟩, ho⟩ := wt
  simp only [fitsSig, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Prod.forall, Bool.or_eq_true, List.contains_iff_mem]
    at fit
  obtain ⟨⟨fi, fo⟩, fb⟩ := fit
  simp only [instr, Instr.subsets, hs', Sig.subsets, List.mem_append] at h
  simp only [Instr.subsets, hs]
  rcases h with (h | h) | h
  · -- an argument
    obtain ⟨⟨o, t'⟩, hz, h⟩ := List.mem_flatMap.1 h
    obtain ⟨i, hz⟩ := List.mem_iff_getElem?.1 hz
    obtain ⟨hao, ht'⟩ := List.getElem?_zip_eq_some.1 hz
    have e₁ := congrArg (·[i]?) ha
    have e₂ := congrArg (·[i]?) fi
    simp only [Sig.at, List.getElem?_map, hao, ht', Option.map_some] at e₁ e₂
    cases ht : g.inputs[i]? with
    | none => rw [ht] at e₁; cases e₁
    | some t =>
      rw [ht] at e₁ e₂
      simp only [Option.map_some, Option.some.injEq] at e₁ e₂
      obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.1 e₁
      cases hs' : o.ty Q with
      | none => rw [hs'] at h; cases h
      | some s' =>
        have e := operand_ty good.fits_var hs hs'
        simp only [hs', e, e₂] at h
        have he : (t.map (inst ρ)).erase = s.erase := by rw [Ty.map_erase, he]
        have hm : t.map (inst ρ) ∈ (g.at ρ).inputs := List.mem_map_of_mem (List.mem_of_getElem? ht)
        refine (sub_row he.symm (Ty.fits_erase he.symm (good.fits_operand hs)) (fun r hr => ?_)
          (plain _ (.tail _ hm)) h).mono fun r hr => ?_
        · obtain ⟨t, ht, h⟩ := operand_regions hs hr
          exact good.plain t ht r h
        · simp only [Sig.subsets, List.mem_append]
          refine .inl (.inl (List.mem_flatMap.2 ⟨(o, t), List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hao, ht⟩), ?_⟩))
          simpa only [hs] using hr
  · -- the result
    simp only [Sig.at] at fo
    rw [fo, ty_var (K := K) (C := C)] at h
    refine (sub_row ((Ty.map_erase ..).trans ho) (good.fits_var d) (plain _ (.head _)) (fun r => good.plain_var) h).mono
      fun r hr => ?_
    simp only [Sig.subsets, List.mem_append]
    exact .inl (.inr hr)
  · -- what the function that is called declares
    rcases fb x y h with (e | h) | ⟨hy, h⟩
    · exact .inl e
    · obtain ⟨a, b, h', hx, rfl⟩ := mem_relations.1 h
      have mem : ∀ {r}, r ∈ (g.at ρ).bounds → r ∈ g.subsets P d ρ args := fun h => by
        simp only [Sig.subsets, List.mem_append]; exact .inr h
      obtain ⟨hb, ha⟩ := bounds a b h'
      by_cases hp : G.Plain a
      · rw [stands_plain hp, List.mem_singleton] at hx
        exact .inr (.inl ⟨a, b, mem h', hp, hb, hx, rfl⟩)
      · refine .inr (.inr (.inl ⟨a, b, ⟨?_, hx⟩, mem h', hb, rfl, (ha.resolve_left hp).imp_right mem⟩))
        simp only [Generic.Plain] at hp; omega
    · refine .inr (.inr (.inr ⟨mem_news.1 hy, h.imp_right fun h => ⟨mem_news.1 h.1, h.2⟩⟩))

theorem row {n : Node} {i : Instr} (hi : G.fn.code[n]? = some i) {x y : Region}
    (h : (x, y) ∈ (φ.instr G n i).subsets Q) : φ.Row G (i.subsets P) x y := by
  cases i with
  | assign p e m => exact good.assign_row hi h
  | call d f ρ args m u => exact good.call_row hi h
  | _ => cases h

/-! ### Loans -/

theorem loan {n : Node} {L' : Loan} (h : (Q).loan n = some L') :
    ∃ L u, (P).loan n = some L ∧ L' = L.map σ ∧ G.Plain L.region ∧ L.place.ty P = some u := by
  have code' : (Q).code n = ((P).code n).map (φ.instr G n) := code n
  unfold Program.loan at h
  rw [code'] at h
  cases hc : (P).code n with
  | none => rw [hc] at h; cases h
  | some i =>
    rw [hc] at h
    cases i with
    | assign p e m =>
      cases e with
      | ref r w q =>
        obtain ⟨u, hu⟩ := good.borrowed hc
        have e := place_mutable (K := K) good.fits_var hu
        simp only [Option.map_some, instr, Filling.rvalue, e] at h
        by_cases hm : q.mutable P = true
        · rw [if_pos hm] at h
          cases h
          exact ⟨⟨r, w, q⟩, u, by simp only [Program.loan, hc, if_pos hm], rfl,
            good.rvalue (n := n) hc r (by simp [Rvalue.regions]), hu⟩
        · rw [if_neg hm] at h; cases h
      | _ => cases h
    | _ => cases h

theorem conflicts {a : Access} {L : Loan} {u : Ty} (h : L.place.ty P = some u) :
    a.conflicts Q (L.map σ) = a.conflicts P L := by
  simp only [Access.conflicts, Loan.map]
  by_cases hv : a.place.var = L.place.var
  · by_cases hs : a.place.path.isSuffixOf L.place.path = true
    · obtain ⟨π, hπ⟩ := List.isSuffixOf_iff_suffix.1 hs
      have ht : (Program.ty P a.place.var).at (π ++ a.place.path) = some u := by rw [hπ, hv]; exact h
      obtain ⟨v, hv'⟩ := Ty.at_prefix ht
      rw [Ty.at_append _ hv'] at ht
      have hk : L.place.path.take (L.place.path.length - a.place.path.length) = π := by
        rw [← hπ]; simp
      have hv₁ : a.place.ty P = some v := hv'
      rw [hk, place_ty (K := K) good.fits_var hv₁, hv₁]
      have : a.depth.reaches (fill v) π = a.depth.reaches v π := by
        cases a.depth with
        | drop => exact Ty.fill_owned (Ty.fits_at (good.fits_var _) hv₁) ht
        | _ => rfl
      simp only [Option.getD_some, this]
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_and]
  · have : (a.place.var == L.place.var) = false := by simpa using hv
    simp only [this, Bool.false_and]

omit good in
theorem expr_places (e : Expr) : (φ.expr G e).places = e.places := by
  induction e <;> simp_all [expr, Expr.places]

omit good in
theorem expr_accesses (e : Expr) : (φ.expr G e).accesses = e.accesses := by
  induction e <;> simp_all [expr, Expr.accesses]

omit good in
theorem instr_places (n : Node) (i : Instr) : (φ.instr G n i).places = i.places := by
  cases i with
  | assign p e m => cases e <;> simp only [instr, Filling.rvalue, Instr.places, Rvalue.places, expr_places]
  | _ => rfl

/-- A plain place is so in every instance, too: the new lifetimes are in the signature. -/
theorem plain_place {p : Place} (h : p.plain P G.fn.sig.lifetimes = true) :
    p.plain Q (φ.fn G).sig.lifetimes = true := by
  have pos := good.pos
  simp only [Place.plain, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hp, own⟩, t, ht, small⟩ := h
  refine ⟨⟨hp, ?_⟩, fill t, place_ty (K := K) good.fits_var ht, fun x hx => ?_⟩
  · simp only [Place.owned, ty_var (K := K) (C := C)]
    exact (Ty.fill_owned (good.fits_var _) ht).trans own
  · show x < G.ordinary + φ.new
    rcases Ty.fill_regions hx with ⟨r, hr, rfl⟩ | h | rfl
    · have h₁ := small r hr
      have h₂ := good.plain_var (Ty.regions_at ht hr)
      simp only [Generic.Plain] at h₂
      simp only [region]; split <;> omega
    · obtain ⟨h₁, h₂⟩ := mem_news.1 h; omega
    · omega

theorem instr_needs {n : Node} {i : Instr} {x : Var} (h : x ∈ (φ.instr G n i).needs Q (φ.fn G).sig.lifetimes) :
    x ∈ i.needs P G.fn.sig.lifetimes := by
  simp only [Instr.needs, instr_places, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨p, ⟨hp, hn⟩, rfl⟩ := h
  refine ⟨p, ⟨hp, ?_⟩, rfl⟩
  cases h' : p.plain P G.fn.sig.lifetimes with
  | false => rfl
  | true => rw [good.plain_place h'] at hn; cases hn

omit good in
theorem instr_accesses (n : Node) (i : Instr) : (φ.instr G n i).accesses = i.accesses := by
  cases i with
  | assign p e m =>
    cases e <;> simp only [instr, Filling.rvalue, Instr.accesses, Rvalue.accesses, Rvalue.writeDepth, expr_accesses]
  | _ => rfl

omit good in
theorem instr_defs (n : Node) (i : Instr) : (φ.instr G n i).defs = i.defs := by cases i <;> rfl
omit good in
theorem instr_succs (n : Node) (i : Instr) : (φ.instr G n i).succs = i.succs := by cases i <;> rfl
omit good in
theorem instr_kills (n : Node) (i : Instr) : (φ.instr G n i).kills = i.kills := by cases i <;> rfl

theorem invalidates {n : Node} {i : Instr} {L : Loan} {u : Ty} (h : L.place.ty P = some u) :
    (φ.instr G n i).invalidates Q (L.map σ) = i.invalidates P L := by
  have : (φ.instr G n i).accesses.any (·.conflicts Q (L.map σ)) = i.accesses.any (·.conflicts P L) := by
    rw [instr_accesses]
    exact congrArg (List.any _) (funext fun a => good.conflicts h)
  cases i <;> exact congrArg (· || _) this

/-! ### The tables -/

open VP.Sanity

theorem ranges : Ranges C G.fn := by
  have := good.valid
  simp only [Fn.valid, Bool.and_eq_true] at this
  exact Fn.inRange.ranges this.1.2

theorem ranges' : Ranges K (φ.fn G) := by
  have := good.valid'
  simp only [Fn.valid, Bool.and_eq_true] at this
  exact Fn.inRange.ranges this.1.2

omit good in
theorem _root_.Safety.has_known {K : Crate} {F : Fn} (valid : F.valid K = true) {a b : Region} :
    (F.facts K).known_placeholder_subset.Has a b ↔ (a, b) ∈ F.sig.bounds := by
  simp only [Fn.valid, Bool.and_eq_true] at valid
  have H := Fn.inRange.ranges valid.1.2
  have closed := valid.2
  simp only [Sig.closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall] at closed
  exact tab2_has (by decide) fun (a, b) h => ⟨universal_lt H (closed.2 a b h).1, universal_lt H (closed.2 a b h).2⟩

/-- Each relation in the instance is one of the function, or about new lifetimes. -/
theorem base_row {x y p : Nat} (h : SubsetBase ((φ.fn G).facts K) x y p) :
    ∃ rows, (∀ a b, (a, b) ∈ rows → SubsetBase (G.fn.facts C) a b p) ∧ φ.Row G rows x y := by
  have h : (x, y, p) ∈ Rows.subsetBase K (φ.fn G) := by
    rcases h with h | ⟨h, _⟩
    · exact (has_subset good.ranges').1 h
    · simpa using (tab2_has (rows := []) (by decide) (by simp)).1 h
  simp only [Rows.subsetBase, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq, mem_nodes] at h
  obtain ⟨n, i', hi, a, b, h, rfl, rfl, rfl⟩ := h
  rw [code] at hi
  obtain ⟨i, hj, rfl⟩ := Option.map_eq_some_iff.1 hi
  refine ⟨i.subsets P, fun a b h => .inl ((has_subset good.ranges).2 ?_), good.row hj h⟩
  simp only [Rows.subsetBase, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq, mem_nodes]
  exact ⟨n, i, hj, a, b, h, rfl, rfl, rfl⟩

theorem universal {x : Region} : ((φ.fn G).facts K).universal_region.Has x ↔ x < G.ordinary + φ.new :=
  has_universal good.ranges'

theorem region_of_type {t : Ty} (ht : t ∈ G.fn.vars) {x : Region} (h : x ∈ (fill t).regions) :
    (∃ r ∈ t.regions, G.Plain r ∧ x = σ r) ∨ φ.New G x ∨ x = 0 :=
  (Ty.fill_regions h).imp (fun ⟨r, hr, e⟩ => ⟨r, hr, good.plain t ht r hr, e⟩) (Or.imp_left mem_news.1)

theorem covers : Covers (G.fn.facts C) ((φ.fn G).facts K) G.fn.directions (φ.fn G).directions id (φ.rep G) := by
  have H := good.ranges
  have H' := good.ranges'
  have pos := good.pos
  have total := ordinary_add pos
  have zero : (G.fn.facts C).universal_region.Has 0 := (has_universal H).2 (by omega)
  have node : ∀ {n i'}, (φ.fn G).code[n]? = some i' → ∃ i, G.fn.code[n]? = some i ∧ i' = φ.instr G n i := by
    intro n i' h
    rw [code] at h
    obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 h
    exact ⟨i, hi, e.symm⟩
  have node' : ∀ {n i}, G.fn.code[n]? = some i → (φ.fn G).code[n]? = some (φ.instr G n i) := by
    intro n i h; rw [code, h]; rfl
  constructor
  case edge =>
    intro p q h
    have h := (has_edge H').1 h
    refine (has_edge H).2 ?_
    simp only [Rows.cfgEdge, List.mem_flatMap, Prod.exists, mem_nodes] at h ⊢
    obtain ⟨n, i', hi, h⟩ := h
    obtain ⟨i, hj, rfl⟩ := node hi
    rw [instr_succs] at h
    exact ⟨n, i, hj, h⟩
  case issued =>
    intro a l p h
    have h := (has_issued H').1 h
    refine (has_issued H).2 ?_
    simp only [Rows.loanIssuedAt, List.mem_map, Prod.exists, Prod.mk.injEq, mem_loans] at h ⊢
    obtain ⟨n, L', hl, rfl, rfl, rfl⟩ := h
    obtain ⟨L, _, hL, rfl, plain, _⟩ := good.loan hl
    exact ⟨n, L, hL, (rep_region pos plain).symm, rfl, rfl⟩
  case killed =>
    intro a l p q hl h
    have hi := (has_issued H').1 hl
    have h := (has_killed H).1 h
    refine (has_killed H').2 ?_
    simp only [Rows.loanIssuedAt, List.mem_map, Prod.exists, Prod.mk.injEq, mem_loans] at hi
    obtain ⟨n, L', hl', rfl, rfl, rfl⟩ := hi
    obtain ⟨L, _, hL, rfl, _⟩ := good.loan hl'
    simp only [Rows.loanKilledAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists, Prod.mk.injEq, mem_loans,
      mem_nodes, id] at h ⊢
    obtain ⟨m, i, hi, k, L₁, ⟨hk, h⟩, rfl, rfl⟩ := h
    cases hL.symm.trans hk
    exact ⟨m, _, node' hi, k, L.map σ, ⟨hl', by rw [instr_kills]; exact h⟩, rfl, rfl⟩
  case invalidated =>
    intro p l h
    have h := (has_invalidated H').1 h
    refine (has_invalidated H).2 ?_
    simp only [Rows.loanInvalidatedAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists, Prod.mk.injEq,
      mem_loans, mem_nodes] at h ⊢
    obtain ⟨n, i', hi, k, L', ⟨hl, h⟩, rfl, rfl⟩ := h
    obtain ⟨i, hj, rfl⟩ := node hi
    obtain ⟨L, u, hL, rfl, _, hu⟩ := good.loan hl
    exact ⟨n, i, hj, k, L, ⟨hL, by rw [← good.invalidates hu]; exact h⟩, rfl, rfl⟩
  case subset =>
    intro x y p h
    obtain ⟨rows, hr, h⟩ := good.base_row h
    rcases h with rfl | ⟨a, b, h', ha, hb, rfl, rfl⟩ | ⟨g, b, hg, _, hb, rfl, h'⟩ | ⟨hy, h'⟩
    · exact .refl _
    · rw [rep_region pos ha, rep_region pos hb]
      exact .step (hr _ _ h') (.refl _)
    · rw [rep_new (part_new hg), rep_region pos hb]
      rcases h' with rfl | h'
      · exact .refl _
      · exact .step (hr _ _ h') (.refl _)
    · rw [rep_new hy]
      rcases h' with rfl | ⟨hx, _⟩
      · rw [rep_zero pos]; exact .refl _
      · rw [rep_new hx]; exact .refl _
  case used =>
    intro x p h
    obtain ⟨n, i', hi, hx, rfl⟩ := (has_var H' fun _ _ h => .inl (Instr.uses_of_needs h)).1 h
    obtain ⟨i, hj, rfl⟩ := node hi
    exact (has_var H fun _ _ h => .inl (Instr.uses_of_needs h)).2 ⟨n, i, hj, good.instr_needs hx, rfl⟩
  case defined =>
    intro x p h
    obtain ⟨n, i, hi, hx, rfl⟩ := (has_var H fun _ _ h => .inr (.inl h)).1 h
    exact (has_var H' fun _ _ h => .inr (.inl h)).2 ⟨n, _, node' hi, by rwa [instr_defs], rfl⟩
  case type =>
    intro x a h
    have h := (has_type H').1 h
    simp only [Rows.useOfVarDerefsOrigin, vars, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq,
      List.mem_zipIdx_iff_getElem?, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨_, y, ⟨t, ht, rfl⟩, r, hr, rfl, rfl⟩ := h
    rcases good.region_of_type (List.mem_of_getElem? ht) hr with ⟨a, ha, plain, rfl⟩ | hn | rfl
    · rw [rep_region pos plain]
      refine .inl ((has_type H).2 ?_)
      simp only [Rows.useOfVarDerefsOrigin, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq,
        List.mem_zipIdx_iff_getElem?]
      exact ⟨t, _, ht, a, ha, rfl, rfl⟩
    · rw [rep_new hn]; exact .inr zero
    · rw [rep_zero pos]; exact .inr zero
  case signature =>
    intro a
    rw [good.universal, has_universal H]
    simp only [rep]
    split
    · omega
    · split <;> omega
  case forward =>
    intro a x h hf
    have h := (has_type H').1 h
    simp only [Rows.useOfVarDerefsOrigin, vars, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq,
      List.mem_zipIdx_iff_getElem?, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨_, y, ⟨t, ht, rfl⟩, r, hr, rfl, rfl⟩ := h
    have ht := List.mem_of_getElem? ht
    by_cases hu : r < G.ordinary + φ.new
    · exact .inl (good.universal.2 hu)
    refine .inr ((has_forward H').2 ⟨?_, fun h => ?_⟩)
    · rw [vars]
      exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem ht, hr⟩
    · rw [vars] at h
      obtain ⟨_, hm, h⟩ := List.mem_flatMap.1 h
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hm
      rcases Ty.fill_mutRegions (good.fits t' ht') h with ⟨a, ha, rfl⟩ | hn | rfl
      · have plain := good.plain t' ht' a (Ty.mutRegions_regions ha)
        rw [rep_region pos plain] at hf
        exact ((has_forward H).1 hf).2 (List.mem_flatMap.2 ⟨t', ht', ha⟩)
      · exact hu (mem_news.1 hn).2
      · omega
  case backward => exact fun _ h => (no_backward h).elim

theorem fills : Fills (G.fn.facts C) ((φ.fn G).facts K) (φ.New G) (φ.rep G) (φ.Part G) := by
  have pos := good.pos
  have total := ordinary_add pos
  constructor
  case row =>
    intro x y p h
    obtain ⟨rows, hr, h⟩ := good.base_row h
    rcases h with rfl | ⟨a, b, _, ha, hb, rfl, rfl⟩ | ⟨g, b, hg, h', hb, rfl, _⟩ | ⟨hy, h'⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨region_old pos ha, region_old pos hb⟩)
    · refine .inr (.inr (.inl ⟨g, hg, ?_⟩))
      rw [rep_region pos hb]; exact hr _ _ h'
    · exact .inr (.inr (.inr (h'.imp_right fun h => ⟨hy, (has_known good.valid').2 h.2⟩)))
  case zero => exact ⟨old_zero pos, rep_zero pos⟩
  case injective =>
    intro a b ha hb h
    rw [← (region_rep pos ha).1, h, (region_rep pos hb).1]
  case fresh => exact rep_new
  case static =>
    intro b hb
    refine (has_known good.valid').2 ?_
    simp only [fn, sig, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨b, mem_news.2 hb, rfl⟩)
  case parameter =>
    intro g a h
    refine ⟨(has_universal good.ranges).2 h.1.2, fun x e => ?_⟩
    have := h.1
    simp only [rep] at e
    split at e
    · omega
    · split at e <;> omega
  case declared =>
    intro u v x h hx
    have h := (has_known good.valid).1 h
    have hv := good.bounds u v h
    refine ⟨σ v, region_old pos hv, rep_region pos hv, (has_known good.valid').2 ?_⟩
    simp only [fn, sig, List.mem_append]
    refine .inl (.inl (mem_relations.2 ⟨u, v, h, ?_, rfl⟩))
    rcases hx with ⟨hx, rfl⟩ | hx
    · obtain ⟨e, plain⟩ := region_rep pos hx
      rw [stands_plain plain, List.mem_singleton, e]
    · exact hx.2

end Good

end program

/-- What was checked once, with black boxes, holds for each instance. -/
theorem accepted {φ : Filling} {G : Generic} {K C : Crate} (valid : G.fn.valid C = true)
    (valid' : (φ.fn G).valid K = true) (clean : G.clean (fun f => C[f]?.map Fn.sig) = true)
    (fits : φ.fits G K (fun f => C[f]?.map Fn.sig) = true)
    (accepted : ∀ loan point, ¬ VP.Alpha.BothError (G.fn.facts C) G.fn.directions loan point)
    (declared : ∀ a b point, ¬ SubsetError (G.fn.facts C) a b point) :
    (∀ loan point, ¬ VP.Alpha.BothError ((φ.fn G).facts K) (φ.fn G).directions loan point) ∧
      ∀ a b point, ¬ SubsetError ((φ.fn G).facts K) a b point := by
  have good := good valid valid' clean fits
  have noDrops := fun x a => no_drops (K := K) (F := φ.fn G) (x := x) (r := a)
  refine ⟨fun l p h => accepted l p (good.covers.both noDrops (fun p l h => ?_) h),
    good.fills.undeclared good.covers noDrops declared⟩
  have h := (has_invalidated good.ranges').1 h
  simp only [Rows.loanInvalidatedAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨n, i, hi, _, _, _, rfl, rfl⟩ := h
  refine ⟨mid n, .inl ((has_edge good.ranges').2 ?_)⟩
  simp only [Rows.cfgEdge, List.mem_flatMap, Prod.exists]
  exact ⟨n, i, hi, List.mem_cons_self⟩

/-! ## Places without a value

The check in `Safety/Gaps.lean` does not look at types or lifetimes. So it says the same about an instance. -/

section
variable {φ : Filling} {G : Generic}

theorem gaps_expr {g : Gaps} {e : Expr} : g.expr (φ.expr G e) = g.expr e := by
  induction e generalizing g with
  | op => rfl
  | pair a b iha ihb => simp only [expr, Gaps.expr, iha, ihb]
  | left a t ih | right t a ih => exact ih

theorem gaps_after {g : Gaps} {n : Node} {i : Instr} : g.after (φ.instr G n i) = g.after i := by
  cases i with
  | assign p e m =>
    have : g.rvalue (φ.rvalue G e) = g.rvalue e := by cases e <;> first | rfl | exact gaps_expr
    simp only [instr, Gaps.after, this]
  | _ => rfl

theorem alwaysLive : (φ.fn G).alwaysLive = G.fn.alwaysLive := by
  have len : (φ.fn G).vars.length = G.fn.vars.length := by simp [Fn.vars, fn, sig]
  unfold Fn.alwaysLive
  rw [len]
  congr 1
  funext x
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h i hi
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
    have := h _ (List.mem_of_getElem? ((code n).trans (by rw [hn]; rfl)))
    cases i <;> exact this
  · intro h i' hi'
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi'
    rw [code] at hn
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hn
    have := h _ (List.mem_of_getElem? hi)
    cases i <;> exact this

theorem filled {g : Node → Option Gaps} (h : G.fn.fills g = true) : (φ.fn G).fills g = true := by
  have gaps : (φ.fn G).gaps = G.fn.gaps := by
    simp only [Fn.gaps, alwaysLive]
    simp only [fn, sig, List.length_map]
  simp only [Fn.fills, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨by rw [gaps]; exact h.1, fun ⟨i', n⟩ hi' => ?_⟩
  have hi := List.mk_mem_zipIdx_iff_getElem?.1 hi'
  rw [code] at hi
  obtain ⟨i, hc, rfl⟩ := Option.map_eq_some_iff.1 hi
  have := h.2 (i, n) (List.mk_mem_zipIdx_iff_getElem?.2 hc)
  simpa only [gaps_after] using this

/-! ## The variants of enums

The check in `Safety/Variants.lean` does not look at types or lifetimes, either. -/

theorem found_allows {k : Found} {n : Node} {i : Instr} : k.allows (φ.instr G n i) = k.allows i := by
  cases i with
  | assign d e m => cases e <;> simp only [instr, rvalue, Found.allows, Rvalue.places, Good.expr_places]
  | _ => rfl

theorem found_branches {k : Found} {n : Node} {i : Instr} : k.branches (φ.instr G n i) = k.branches i := by
  cases i <;> rfl

theorem found_leads {k : Found} {n m : Node} {i : Instr} {b : Option Found.Branches} :
    k.leads (φ.instr G n i) b m = k.leads i b m := by
  funext h
  cases i with
  | assign d e m =>
    obtain ⟨t, π⟩ := d
    cases e with
    | ref r w p => cases w <;> cases π <;> rfl
    | _ => cases π <;> rfl
  | _ => rfl

theorem tested {g : Node → Option Found} (h : G.fn.tests g = true) : (φ.fn G).tests g = true := by
  simp only [Fn.tests, Bool.and_eq_true] at h ⊢
  refine ⟨⟨by simpa [fn] using h.1.1, by rw [alwaysLive]; exact h.1.2⟩, List.all_eq_true.2 fun ⟨i', n⟩ hi' => ?_⟩
  have hi := List.mk_mem_zipIdx_iff_getElem?.1 hi'
  rw [code] at hi
  obtain ⟨i, hc, rfl⟩ := Option.map_eq_some_iff.1 hi
  have := List.all_eq_true.1 h.2 (i, n) (List.mk_mem_zipIdx_iff_getElem?.2 hc)
  simpa only [found_allows, found_branches, found_leads, Good.instr_succs] using this

end

end Filling

end Safety
