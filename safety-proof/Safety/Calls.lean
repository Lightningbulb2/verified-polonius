/-
# Running functions as systems

`levels` makes one program without calls out of all functions that are running, each with its own names, and gives it
the relations of `Safety/Levels.lean`. The rest of this file shows that all steps of a program obey the laws of
`Safety/System.lean`:

* steps inside of the function on top (`inner_laws`);
* a call: the caller begins to wait (`goto_laws`), the variables of the function that is called get their storage
  (`still_laws`), and each parameter gets its argument (`arg_laws`);
* the end of a function: its result is moved to the variable of the caller, or after a panic this variable loses its
  value (`end_laws`), and its storage is freed (`still_laws`).
-/
import Safety.Levels

namespace Safety

/-- There is no function on this level. -/
def Fn.none : Fn := { sig := ⟨0, [], [], .int⟩, locals := [], code := [] }

/-- The functions `fn i` of all levels. Node 0 has the instruction `now`, and there is none at node 1. The borrow
checker says `snap p` at point `p`. -/
def levels (K : Crate) (fn : Nat → Fn) (now : Option Instr) (snap : Nat → Snap) : System where
  ty v := (((fn (dec v).1).program K).ty (dec v).2).map (enc (dec v).1)
  code v := if v = 0 then now else if v = enc (dec v).1 (dec v).2 then
    ((fn (dec v).1).code[(dec v).2]?).map (Instr.ren (dec v).1) else none
  sigs _ := none
  live v p := (snap p).Live v
  lv r p := (snap p).Lv r
  always r p := (snap p).Always (fun i => (fn i).sig.lifetimes) r
  always_lv := fun ⟨i, a, e, h, _⟩ => ⟨i, a, e, h⟩
  both r := (fn (dec r).1).Both (dec r).2
  le p := (snap p).Le
  mem p := (snap p).In
  le_refl := Snap.Le.refl
  le_trans := Snap.Le.trans
  mem_le := Snap.In.le
  sure p := (snap p).sure

section levels
variable {K : Crate} {fn : Nat → Fn} {now : Option Instr} {snap : Nat → Snap}

theorem levels_contains (i : Nat) : Contains (levels K fn now snap) ((fn i).program K) i := by
  refine ⟨fun x => ?_, fun n => ?_⟩
  · simp [levels]
  · have := enc_big i n
    simp only [levels, dec_enc]
    rw [if_neg (by omega), if_pos trivial]
    rfl

/-- Loans have the names of the level of their variable. -/
theorem levels_loan (h₀ : (levels K fn now snap).loan 0 = none) {l : Node} {L : Loan}
    (h : (levels K fn now snap).loan l = some L) :
    ∃ i n L', l = enc i n ∧ ((fn i).program K).loan n = some L' ∧ L = L'.ren i := by
  by_cases h₁ : l = 0
  · subst h₁; rw [h₀] at h; cases h
  by_cases h₂ : l = enc (dec l).1 (dec l).2
  · rw [h₂, loan_ren (levels_contains _), Option.map_eq_some_iff] at h
    obtain ⟨L', h, rfl⟩ := h
    exact ⟨_, _, L', h₂, h, rfl⟩
  · simp only [Program.loan, levels, if_neg h₁, if_neg h₂] at h
    cases h

/-- Every level has a function that the borrow checker accepts, or none. -/
def Checked (K : Crate) (fn : Nat → Fn) : Prop := ∀ i, (fn i).Accepted K ∨ fn i = Fn.none

theorem none_regions (x : Var) : (((Fn.none).program K).ty x).regions = [] := by
  rcases x with _ | x <;> simp [Fn.program, Fn.none, Fn.vars, Ty.regions]

theorem levels_both (hf : Checked K fn) {x : Var} {r : Region}
    (h : r ∈ ((levels K fn now snap).ty x).mutRegions) : Both (levels K fn now snap) r := by
  rcases hf (dec x).1 with H | hn
  · simp only [levels, Ty.map_mutRegions, List.mem_map] at h
    obtain ⟨r', h, rfl⟩ := h
    simpa [Both, levels] using H.both_of_mut h
  · have h := Ty.mutRegions_regions h
    simp only [levels, hn, Ty.map_regions, none_regions] at h
    cases h

/-- The lifetimes in the type of a live variable are live, if that is so on every level. -/
theorem levels_lv {p : Nat} (hs : ∀ i {x r}, ((snap p).view i).live x → r ∈ (((fn i).program K).ty x).regions →
    ((snap p).view i).lv r) {x : Var} {r : Region} (hx : Live (levels K fn now snap) x p)
    (hr : r ∈ ((levels K fn now snap).ty x).regions) : Lv (levels K fn now snap) r p := by
  obtain ⟨i, y, rfl, hx⟩ := hx
  simp only [levels, dec_enc, Ty.map_regions, List.mem_map] at hr
  obtain ⟨r', hr, rfl⟩ := hr
  exact ⟨i, r', rfl, hs i hx hr⟩

/-- A part that is plain in a function is so while this function runs. -/
theorem levels_plain {i p : Nat} {q : Place} (h : q.plain ((fn i).program K) (fn i).sig.lifetimes = true)
    (hs : ∀ a < (fn i).sig.lifetimes, ((snap p).view i).lv a) : Plain (levels K fn now snap) (q.ren i) p := by
  simp only [Place.plain, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, own⟩, t, ht, small⟩ := h
  have con := levels_contains (K := K) (fn := fn) (now := now) (snap := snap) i
  refine ⟨by rw [Place.owned_ren con]; exact own, fun u hu r hr => ?_⟩
  have e := Place.ty_ren con q
  rw [ht, Option.map_some] at e
  cases hu.symm.trans e
  rw [Ty.map_regions, List.mem_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  exact ⟨i, a, rfl, hs a (small a ha), small a ha⟩

/-- An instruction of one level does not access what is borrowed on another one. -/
theorem other_level {i j : Nat} (hij : i ≠ j) {a : Access} (ha : ∃ x, a.place.var = enc i x) {L : Loan} (P : Program) :
    a.conflicts P (L.ren j) = false := by
  obtain ⟨x, hx⟩ := ha
  have : (a.place.var == (L.ren j).place.var) = false := by
    rw [hx]; exact beq_eq_false_iff_ne.2 fun h => hij (enc_inj.1 h).1
  simp only [Access.conflicts, this, Bool.false_and]

end levels

/-! ## Steps inside of a function -/

/-- The point of a function that belongs to a point of the system. -/
def point (p : Nat) : Nat := 2 * (dec (p / 2)).2 + p % 2

@[simp] theorem point_start (k n : Nat) : point (start (enc k n)) = start n := by
  have h : 2 * enc k n / 2 = enc k n := by omega
  simp only [point, start, h, dec_enc]; omega

@[simp] theorem point_mid (k n : Nat) : point (mid (enc k n)) = mid n := by
  have h : (2 * enc k n + 1) / 2 = enc k n := by omega
  simp only [point, mid, h, dec_enc]; omega

/-- The function on level `k` runs, and those below wait. -/
noncomputable def running (K : Crate) (fn : Nat → Fn) (k : Nat) (T : Snap) (L : Region → Region → Prop) : System :=
  levels K fn none fun p => T.push k ((fn k).view K (point p)) L

section running
variable {K : Crate} {fn : Nat → Fn} {k : Nat} {T : Snap} {L : Region → Region → Prop}

theorem running_contains (i : Nat) : Contains (running K fn k T L) ((fn i).program K) i := levels_contains i

theorem Fn.Accepted.step_mid {F : Fn} (H : F.Accepted K) (hL : ∀ {a u}, L a u → u < F.sig.lifetimes) {n : Node}
    {c : Instr} (hc : F.code[n]? = some c) : (F.view K (start n)).Step (F.view K (mid n)) F.Both L :=
  ⟨fun h => ⟨H.universal_mid hc (hL h), .inr (hL h)⟩, fun h ha hb both => H.le_mid hc h ha hb both⟩

theorem Fn.Accepted.step_succ {F : Fn} (H : F.Accepted K) (hL : ∀ {a u}, L a u → u < F.sig.lifetimes) {n m : Node}
    {c : Instr} (hc : F.code[n]? = some c) (hm : m ∈ c.succs) :
    (F.view K (mid n)).Step (F.view K (start m)) F.Both L :=
  ⟨fun h => ⟨H.universal_succ hc hm (hL h), .inr (hL h)⟩, fun h ha hb both => H.le_succ hc hm h ha hb both⟩

theorem push_lv {F : Fn} (H : F.Accepted K) (hF : fn k = F) (hT : Waiting T k) (p i : Nat) {x r}
    (hx : ((T.push k (F.view K p) L).view i).live x) (hr : r ∈ (((fn i).program K).ty x).regions) :
    ((T.push k (F.view K p) L).view i).lv r := by
  by_cases hi : i = k
  · subst hi; subst hF
    rw [Snap.push_view_same] at hx ⊢
    exact H.lv_of_live hx hr
  · rw [Snap.push_view hi]; exact hT.lv i r

theorem inner_laws (H : (fn k).Accepted K) (hf : Checked K fn) (hT : Waiting T k)
    (hL : ∀ {a u}, L a u → u < (fn k).sig.lifetimes) {n : Node} {c : Instr} (hc : (fn k).code[n]? = some c)
    (hin : c.inner = true) : Laws (running K fn k T L) (enc k n) := by
  have con : Contains (running K fn k T L) ((fn k).program K) k := running_contains k
  have code : (running K fn k T L).code (enc k n) = some (c.ren k) := by rw [con.code]; simp [Fn.program, hc]
  have succs : ∀ {m}, m ∈ (c.ren k).succs → ∃ m', m = enc k m' ∧ m' ∈ c.succs := fun h => by
    rw [Instr.succs_ren hin, List.mem_map] at h
    obtain ⟨m', h, rfl⟩ := h; exact ⟨m', rfl, h⟩
  have loan : ∀ {l L'}, (running K fn k T L).loan l = some L' →
      ∃ i n L'', l = enc i n ∧ ((fn i).program K).loan n = some L'' ∧ L' = L''.ren i := levels_loan rfl
  constructor
  · intro i hi
    cases code.symm.trans hi
    exact c.wellTyped_ren con (by
      have := List.all_eq_true.1 H.typed c (List.mem_of_getElem? hc)
      exact (Bool.and_eq_true_iff.1 this).1)
  · intro i p hi hp
    cases code.symm.trans hi
    rw [Instr.places_ren hin, List.mem_map] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    refine (H.used hc hp).imp (fun h => ⟨k, p.var, rfl, ?_⟩) fun h => levels_plain h fun a ha => ?_ <;>
      rw [Snap.push_view_same, point_mid]
    · exact h
    · exact H.universal_mid hc ha
  · rintro i _ hi ⟨j, x, rfl, hx⟩
    refine ⟨j, x, rfl, ?_⟩
    simp only [point_mid] at hx
    simp only [point_start]
    by_cases hj : j = k
    · subst hj
      rw [Snap.push_view_same] at hx ⊢
      exact H.live_start hc hx
    · rwa [Snap.push_view hj] at hx ⊢
  · rintro i _ m hi hm ⟨j, x, rfl, hx⟩ hd
    cases code.symm.trans hi
    obtain ⟨m, rfl, hm'⟩ := succs hm
    refine ⟨j, x, rfl, ?_⟩
    simp only [point_start] at hx
    simp only [point_mid]
    by_cases hj : j = k
    · subst hj
      rw [Snap.push_view_same] at hx ⊢
      refine H.live_succ hc hm' hx fun h => hd ?_
      rw [Instr.defs_ren hin]; exact List.mem_map_of_mem h
    · rwa [Snap.push_view hj] at hx ⊢
  · rintro i _ _ ⟨j, a, rfl, _, ha⟩
    refine ⟨j, a, rfl, ?_, ha⟩
    by_cases hj : j = k
    · subst hj; rw [Snap.push_view_same, point_start]; exact H.universal_start hc ha
    · rw [Snap.push_view hj]; exact hT.lv j a
  · rintro i _ m _ _ ⟨j, a, rfl, _, ha⟩
    refine ⟨j, a, rfl, ?_, ha⟩
    by_cases hj : j = k
    · subst hj; rw [Snap.push_view_same, point_mid]; exact H.universal_mid hc ha
    · rw [Snap.push_view hj]; exact hT.lv j a
  · intro x r p
    exact levels_lv (snap := fun p => T.push k ((fn k).view K (point p)) L) fun i => push_lv H rfl hT _ i
  · exact levels_both hf
  · intro i a b _ h ha hb both
    simp only [Le, Lv, running, levels, point_start, point_mid] at h ha hb ⊢
    exact h.push hT (H.step_mid hL hc) ha hb fun ha => by simpa only [Both, running, levels, ha] using both
  · intro i m a b hi hm h ha hb both
    cases code.symm.trans hi
    obtain ⟨m, rfl, hm'⟩ := succs hm
    simp only [Le, Lv, running, levels, point_start, point_mid] at h ha hb ⊢
    exact h.push hT (H.step_succ hL hc hm') ha hb fun ha => by simpa only [Both, running, levels, ha] using both
  · intro i a b hi hab
    cases code.symm.trans hi
    rw [Instr.subsets_ren con hin, List.mem_map] at hab
    obtain ⟨⟨a, b⟩, hab, h⟩ := hab
    cases h
    simp only [Le, running, levels, point_mid, Snap.Le, dec_enc]
    refine .here ⟨rfl, ?_⟩
    rw [Snap.push_view_same]
    exact H.le_base hc hab
  · intro i r l _ h hr
    simp only [In, Lv, running, levels, point_start, point_mid] at h hr ⊢
    exact h.push hT (H.step_mid hL hc) hr fun _ _ h hb => H.in_mid hc h hb
  · intro i m r l L' hi hm h hr hl hk
    cases code.symm.trans hi
    obtain ⟨m, rfl, hm'⟩ := succs hm
    simp only [In, Lv, running, levels, point_start, point_mid] at h hr ⊢
    refine h.push hT (H.step_succ hL hc hm') hr fun hlk b h hb => ?_
    obtain ⟨i, n', L'', rfl, hl', rfl⟩ := loan hl
    simp only [dec_enc] at hlk h ⊢
    subst hlk
    exact H.in_succ hc hm' h hb hl' (by rwa [Instr.kills_ren hin] at hk)
  · intro L' hl
    rw [loan_ren con, Option.map_eq_some_iff] at hl
    obtain ⟨L', hl, rfl⟩ := hl
    simp only [In, running, levels, point_mid, Snap.In, Loan.ren, dec_enc]
    refine .here (.inr ⟨by rw [dec_enc], ?_⟩)
    rw [Snap.push_view_same, dec_enc]
    exact H.in_issued hl
  · intro i r l L' hi h hr hl
    cases code.symm.trans hi
    obtain ⟨i, n', L'', rfl, hl', rfl⟩ := loan hl
    simp only [In, Lv, running, levels, point_start] at h hr
    by_cases hik : i = k
    · subst hik
      obtain ⟨b, h, hb⟩ := h.inside hT (fun h => H.universal_start hc (hL h)) hr (by simp)
      rw [dec_enc] at h
      rw [Instr.invalidates_ren con hin]
      exact H.not_invalidated hc h hb hl'
    · have acc : (c.ren k).accesses.any (·.conflicts (running K fn k T L) (L''.ren i)) = false := by
        rw [Instr.accesses_ren hin, List.any_eq_false]
        intro a ha
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 ha
        rw [other_level (Ne.symm hik) ⟨a.place.var, rfl⟩]; simp
      cases c with
      | call | ret | resume => cases hin
      | _ => simp only [Instr.invalidates, Bool.or_eq_false_iff]; exact ⟨acc, rfl⟩
  · intro i m hi hm hn
    cases code.symm.trans hi
    obtain ⟨m, rfl, hm'⟩ := succs hm
    simp only [running, levels, point_start] at hn ⊢
    refine Snap.leads (T := T.push k ((fn k).view K (start n)) L) (T' := T.push k ((fn k).view K (start m)) L) con hin
      (fun hi => by rw [Snap.push_view hi, Snap.push_view hi]) (fun hi => by rw [Snap.push_view hi]; exact hT.tagged) (fun hl => ?_) hn ?_
    · obtain ⟨i, n, L'', rfl, hl', rfl⟩ := loan hl
      exact ⟨i, n, L'', rfl, fun e => e ▸ hl'⟩
    · rw [Snap.push_view_same, Snap.push_view_same, Fn.view_sure, Fn.view_sure]
      exact Fn.sure_leads _ hc hm' fun h => hn ⟨k, by rw [Snap.push_view_same, Fn.view_sure]; exact h⟩

end running

/-! ## Single instructions for calls and returns -/

/-- The instruction `c` at node 0, which goes on to node 1. The borrow checker says `A` before it, `B` at its middle
point and `C` after it. -/
def one (K : Crate) (fn : Nat → Fn) (c : Instr) (A B C : Snap) : System :=
  levels K fn (some c) fun
    | 0 => A
    | 1 => B
    | _ => C

/-- The lifetimes of live variables are live. -/
def Snap.Ok (T : Snap) (K : Crate) (fn : Nat → Fn) : Prop :=
  ∀ i {x r}, (T.view i).live x → r ∈ (((fn i).program K).ty x).regions → (T.view i).lv r

section one
variable {K : Crate} {fn : Nat → Fn} {c : Instr} {A B C S : Snap}

theorem one_contains (i : Nat) : Contains (one K fn c A B C) ((fn i).program K) i := levels_contains i

theorem one_lv (hA : A.Ok K fn) (hB : B.Ok K fn) (hC : C.Ok K fn) {x : Var} {r : Region} {p : Nat}
    (hx : Live (one K fn c A B C) x p) (hr : r ∈ ((one K fn c A B C).ty x).regions) :
    Lv (one K fn c A B C) r p := by
  refine levels_lv (fun i => ?_) hx hr
  rcases p with _ | _ | p
  · exact hA i
  · exact hB i
  · exact hC i

/-- An instruction for which nothing changes, except for values. -/
theorem still_laws (hf : Checked K fn) (hs : c.succs = [1]) (hS : S.Ok K fn)
    (h₀ : (one K fn c S S S).loan 0 = none) (typed : c.wellTyped (one K fn c S S S) = true)
    (used : ∀ p ∈ c.places, S.Live p.var ∨ Plain (one K fn c S S S) p (mid 0)) (base : ∀ a b, (a, b) ∈ c.subsets (one K fn c S S S) → S.Le a b)
    (safe : ∀ {r i n L}, S.In r (enc i n) → ((fn i).program K).loan n = some L →
      c.invalidates (one K fn c S S S) (L.ren i) = false)
    (sure : ¬ S.sure.never → S.sure.Leads (one K fn c S S S) c 1 S.sure) : Laws (one K fn c S S S) 0 := by
  have code : ∀ {i}, (one K fn c S S S).code 0 = some i → i = c := fun h => (Option.some.inj h).symm
  constructor
  · intro i hi; cases code hi; exact typed
  · intro i p hi hp; cases code hi; exact used p hp
  · intro i x _ hx; exact hx
  · intro i x m hi hm hx _
    cases code hi
    rw [hs, List.mem_singleton] at hm
    subst hm; exact hx
  · intro i r _ hr; exact hr
  · intro i r m hi hm hr
    cases code hi
    rw [hs, List.mem_singleton] at hm
    subst hm; exact hr
  · intro x r p hx hr; exact one_lv hS hS hS hx hr
  · exact levels_both hf
  · intro i a b _ h _ _ _; exact h
  · intro i m a b hi hm h _ _ _
    cases code hi
    rw [hs, List.mem_singleton] at hm
    subst hm; exact h
  · intro i a b hi h; cases code hi; exact base a b h
  · intro i r l _ h _; exact h
  · intro i m r l L hi hm h _ _ _
    cases code hi
    rw [hs, List.mem_singleton] at hm
    subst hm; exact h
  · intro L hl; rw [h₀] at hl; cases hl
  · intro i r l L hi h _ hl
    cases code hi
    obtain ⟨i, n, L', rfl, hl', rfl⟩ := levels_loan h₀ hl
    exact safe h hl'
  · intro i m hi hm hn
    cases code hi
    rw [hs, List.mem_singleton] at hm
    subst hm
    exact .inr (sure hn)

/-- Nothing gets known by an instruction that only changes the storage of a variable, or gives a value to one of which nothing is
known. -/
theorem Sure.Sub.leads {P : Program} {k k' : Sure} {c : Instr} {m : Node} (sub : k'.Sub k) (never : ¬ k.never)
    (tagged : ∀ {t p vs}, ¬ k'.tagged t p vs)
    (live : ∀ {x m}, c = .storageLive x m → ¬ k'.free x) (borrow : ∀ {d r p m}, c ≠ .assign d (.ref r .mut p) m)
    (assign : ∀ {d e m π}, c = .assign d e m → ¬ k'.fixed d.var π)
    (call : ∀ {d f ρ args next unwind}, c ≠ .call d f ρ args next unwind) : k.Leads P c m k' where
  known h := .inl (sub.known h)
  tagged h := (tagged h).elim
  free hx := .inl ⟨sub.free hx, fun _ e => live e hx⟩
  never h := never (sub.never h)
  fixed h := .inl (h.less sub.toLess)
  borrowed e := (borrow e).elim
  assigned e h := (assign e h).elim
  returned e := (call e).elim

end one

theorem Snap.Le.mono {T T' : Snap} (le : ∀ {i a b}, (T.view i).le a b → (T'.view i).le a b)
    (link : ∀ {i a u}, T.link i a u → T'.link i a u) {a b : Region} (h : T.Le a b) : T'.Le a b :=
  Flow.mono (fun ⟨hi, h⟩ => ⟨hi, le h⟩) le link h

theorem Snap.In.mono {T T' : Snap} {l : Node} (le : ∀ {i a b}, (T.view i).le a b → (T'.view i).le a b)
    (link : ∀ {i a u}, T.link i a u → T'.link i a u) (src : ∀ {i b}, T.src l i b → T'.src l i b) {r : Region}
    (h : T.In r l) : T'.In r l :=
  Flow.mono src le link h

section push
variable {T : Snap} {k : Nat} {V V' : View} {L : Region → Region → Prop}

theorem push_le (le : ∀ {a b}, V.le a b → V'.le a b) {i : Nat} {a b : Region}
    (h : ((T.push k V L).view i).le a b) : ((T.push k V' L).view i).le a b := by
  by_cases hi : i = k
  · subst hi; rw [Snap.push_view_same] at h ⊢; exact le h
  · rwa [Snap.push_view hi] at h ⊢

theorem push_src (mem : ∀ {l b}, V.mem l b → V'.mem l b) {l : Node} {i : Nat} {b : Region}
    (h : (T.push k V L).src l i b) : (T.push k V' L).src l i b := by
  refine h.imp_right fun ⟨hi, h⟩ => ⟨hi, ?_⟩
  by_cases hk : i = k
  · subst hk; rw [Snap.push_view_same] at h ⊢; exact mem h
  · rwa [Snap.push_view hk] at h ⊢

theorem push_ok {K : Crate} {fn : Nat → Fn} (hT : Waiting T k)
    (hV : ∀ {x r}, V.live x → r ∈ (((fn k).program K).ty x).regions → V.lv r) : (T.push k V L).Ok K fn := by
  intro i x r hx hr
  by_cases hi : i = k
  · subst hi; rw [Snap.push_view_same] at hx ⊢; exact hV hx hr
  · rw [Snap.push_view hi]; exact hT.lv i r

end push

/-! ## A call -/

/-- For each lifetime parameter `u` of `G`, a call with the lifetimes `ρ` says which one of the caller it is. -/
def link (G : Fn) (ρ : List Region) (a u : Region) : Prop := u < G.sig.lifetimes ∧ a = inst ρ u

/-- The function on level `k` calls the one on level `k + 1`. -/
structure Calling (K : Crate) (fn : Nat → Fn) (k : Nat) (T : Snap) (L : Region → Region → Prop) (n : Node)
    (d : Var) (f : Nat) (ρ : List Region) (args : List Operand) (next : Node) (unwind : Option Node) : Prop where
  caller : (fn k).Accepted K
  callee : (fn (k + 1)).Accepted K
  checked : Checked K fn
  waiting : Waiting T k
  univ : ∀ {a u}, L a u → u < (fn k).sig.lifetimes
  code : (fn k).code[n]? = some (.call d f ρ args next unwind)
  called : K[f]? = some (fn (k + 1))

section calling
variable {K : Crate} {fn : Nat → Fn} {k : Nat} {T : Snap} {L : Region → Region → Prop} {n : Node}
  {d : Var} {f : Nat} {ρ : List Region} {args : List Operand} {next : Node} {unwind : Option Node}

/-- All that wait during the call. -/
noncomputable def below (K : Crate) (fn : Nat → Fn) (k : Nat) (T : Snap) (L : Region → Region → Prop) (n : Node) : Snap :=
  T.push k ((fn k).waiting K n) L

/-- The function that is called gets its storage and its arguments. -/
noncomputable def entry (K : Crate) (fn : Nat → Fn) (k : Nat) (T : Snap) (L : Region → Region → Prop) (n : Node)
    (ρ : List Region) : Snap :=
  (below K fn k T L n).push (k + 1) ((fn (k + 1)).entering K) (link (fn (k + 1)) ρ)

variable (H : Calling K fn k T L n d f ρ args next unwind)
include H

theorem Calling.sigs : ((fn k).program K).sigs f = some (fn (k + 1)).sig := by simp [Fn.program, H.called]

theorem Calling.typed : ρ.length = (fn (k + 1)).sig.lifetimes ∧
    args.map (fun o => (o.ty ((fn k).program K)).map Ty.erase) = (fn (k + 1)).sig.inputs.map (some ·.erase) ∧
    (fn (k + 1)).sig.output.erase = (((fn k).program K).ty d).erase := by
  have := List.all_eq_true.1 H.caller.typed _ (List.mem_of_getElem? H.code)
  have := (Bool.and_eq_true_iff.1 this).1
  simpa only [Instr.wellTyped, H.sigs, Bool.and_eq_true, beq_iff_eq, and_assoc] using this

theorem Calling.wait : Waiting (below K fn k T L n) (k + 1) := H.waiting.push (fun _ => trivial) id

/-- What the call requires holds as long as the caller waits. -/
theorem Calling.base {a b : Region} (h : (a, b) ∈ (fn (k + 1)).sig.subsets ((fn k).program K) d ρ args) :
    (fn k).Le K (mid n) a b :=
  H.caller.le_base H.code (by simpa only [Instr.subsets, H.sigs] using h)

/-- The call does not invalidate a loan of the caller that is still in some lifetime. -/
theorem Calling.quiet {r : Region} {l : Node} {L' : Loan} (h : (fn k).In K (mid n) r l)
    (hl : ((fn k).program K).loan l = some L') :
    (Instr.call d f ρ args next unwind).invalidates ((fn k).program K) L' = false :=
  H.caller.not_invalidated_mid H.code (by simp [Program.loan, Fn.program, H.code]) h hl

omit H in
/-- A relation of the caller becomes one between the levels. -/
theorem cross {V : View} {a u : Region} {i j : Nat} {x y : Region} (hu : u < (fn (k + 1)).sig.lifetimes)
    (hx : x = enc i a ∧ y = enc j u ∧ i = k ∧ j = k + 1 ∧ (fn k).Le K (mid n) a (inst ρ u) ∨
      x = enc j u ∧ y = enc i a ∧ i = k ∧ j = k + 1 ∧ (fn k).Le K (mid n) (inst ρ u) a) :
    ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).Le x y := by
  have hk : ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).view k = (fn k).waiting K n := by
    rw [Snap.push_view (by omega), below, Snap.push_view_same]
  have hl : ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).link k (inst ρ u) u := by
    rw [Snap.push_link, if_pos rfl]; exact ⟨hu, rfl⟩
  rcases hx with ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩
  · simp only [Snap.Le, dec_enc]
    exact .down (.here ⟨rfl, by rw [hk]; exact h⟩) hl (View.refl _ _)
  · simp only [Snap.Le, dec_enc]
    exact .up (.here ⟨rfl, View.refl _ _⟩) hl (by rw [hk]; exact h)

/-- The caller begins to wait. -/
theorem goto_laws : Laws (one K fn (.goto 1) (T.push k ((fn k).view K (start n)) L)
    (T.push k ((fn k).view K (mid n)) L) (below K fn k T L n)) 0 := by
  have hT := H.waiting
  have step := H.caller.step_mid (L := L) H.univ H.code
  have ok : ∀ p, (T.push k ((fn k).view K p) L).Ok K fn := fun p => push_ok hT H.caller.lv_of_live
  constructor
  · intro i hi; cases hi; rfl
  · intro i x hi hx; cases hi; cases hx
  · rintro i _ _ ⟨j, x, rfl, hx⟩
    refine ⟨j, x, rfl, ?_⟩
    replace hx : ((T.push k ((fn k).view K (mid n)) L).view j).live x := hx
    show ((T.push k ((fn k).view K (start n)) L).view j).live x
    by_cases hj : j = k
    · subst hj; rw [Snap.push_view_same] at hx ⊢; exact H.caller.live_start H.code hx
    · rwa [Snap.push_view hj] at hx ⊢
  · rintro i _ m hi hm ⟨j, x, rfl, hx⟩ _
    cases hi; obtain rfl := List.mem_singleton.1 hm
    refine ⟨j, x, rfl, ?_⟩
    replace hx : ((T.push k ((fn k).waiting K n) L).view j).live x := hx
    show ((T.push k ((fn k).view K (mid n)) L).view j).live x
    by_cases hj : j = k
    · subst hj; rw [Snap.push_view_same] at hx ⊢; exact hx
    · rwa [Snap.push_view hj] at hx ⊢
  · rintro i _ _ ⟨j, a, rfl, _, ha⟩
    refine ⟨j, a, rfl, ?_, ha⟩
    show ((T.push k ((fn k).view K (start n)) L).view j).lv a
    by_cases hj : j = k
    · subst hj; rw [Snap.push_view_same]; exact H.caller.universal_start H.code ha
    · rw [Snap.push_view hj]; exact hT.lv j a
  · rintro i _ m _ _ ⟨j, a, rfl, _, ha⟩
    refine ⟨j, a, rfl, ?_, ha⟩
    show ((T.push k ((fn k).view K (mid n)) L).view j).lv a
    by_cases hj : j = k
    · subst hj; rw [Snap.push_view_same]; exact H.caller.universal_mid H.code ha
    · rw [Snap.push_view hj]; exact hT.lv j a
  · intro x r p hx hr; exact one_lv (ok _) (ok _) (push_ok hT fun _ _ => trivial) hx hr
  · exact levels_both H.checked
  · intro i a b _ h ha hb both
    exact Snap.Le.push hT step h ha hb fun ha => by simpa only [Both, one, levels, ha] using both
  · intro i m a b hi hm h _ _ _
    cases hi; obtain rfl := List.mem_singleton.1 hm
    exact Snap.Le.mono (T := T.push k ((fn k).view K (mid n)) L) (T' := below K fn k T L n)
      (push_le (V := (fn k).view K (mid n)) (V' := (fn k).waiting K n) fun h => h) id h
  · intro i a b hi h; cases hi; cases h
  · intro i r l _ h hr
    exact Snap.In.push hT step h hr fun _ _ h hb => H.caller.in_mid H.code h hb
  · intro i m r l L' hi hm h _ _ _
    cases hi; obtain rfl := List.mem_singleton.1 hm
    exact Snap.In.mono (T := T.push k ((fn k).view K (mid n)) L) (T' := below K fn k T L n)
      (push_le (V := (fn k).view K (mid n)) (V' := (fn k).waiting K n) fun h => h) id
      (push_src (V := (fn k).view K (mid n)) (V' := (fn k).waiting K n) fun h => h) h
  · intro L' hl; cases hl
  · intro i r l L' hi _ _ _; cases hi; rfl
  · intro i m hi hm hn
    cases hi; obtain rfl := List.mem_singleton.1 hm
    have sub : (below K fn k T L n).sure.Sub (T.push k ((fn k).view K (start n)) L).sure := Snap.sure_sub fun i => by
      by_cases hi : i = k
      · subst hi
        rw [below, Snap.push_view_same, Snap.push_view_same, Fn.view_sure]
        exact ⟨⟨id, False.elim⟩, id, id⟩
      · rw [below, Snap.push_view hi, Snap.push_view hi]
        exact .refl _
    exact .inr (sub.leads hn (fun ⟨_, _, _, _, _, h⟩ => H.wait.tagged h) (fun e => by cases e) (fun e => by cases e)
      (fun e => by cases e) (fun e => by cases e))

theorem entry_ok : (entry K fn k T L n ρ).Ok K fn := push_ok H.wait fun _ _ => trivial

theorem entry_tagged {t : Var} {p : Place} {vs : List Int} : ¬ (entry K fn k T L n ρ).sure.tagged t p vs := by
  rintro ⟨i, t, p, rfl, rfl, h⟩
  by_cases hi : i = k + 1
  · subst hi; rw [entry, Snap.push_view_same] at h; exact h
  · rw [entry, Snap.push_view hi] at h; exact H.wait.tagged h

omit H in
/-- Nothing is known about the variables of the function that is called. -/
theorem entry_sure : ((entry K fn k T L n ρ).view (k + 1)).sure = .nothing := by rw [entry, Snap.push_view_same]; rfl

omit H in
theorem nothing_fixed {x : Var} {π : List Proj} : ¬ Sure.nothing.fixed x π := by
  rintro (⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> exact h

omit H in
theorem entry_free {x : Var} : ¬ (entry K fn k T L n ρ).sure.free (enc (k + 1) x) := fun ⟨i, y, e, h⟩ => by
  obtain ⟨rfl, rfl⟩ := enc_inj.1 e
  rw [entry_sure] at h; exact h

omit H in
theorem entry_fixed {x : Var} {π : List Proj} : ¬ (entry K fn k T L n ρ).sure.fixed (enc (k + 1) x) π := fun h => by
  have h := Snap.sure_fixed_enc.1 h
  rw [entry_sure] at h; exact nothing_fixed h

/-- The next variable of the function that is called gets its storage. -/
theorem live_laws (x : Var) : Laws (one K fn (.storageLive (enc (k + 1) x) 1) (entry K fn k T L n ρ) (entry K fn k T L n ρ)
    (entry K fn k T L n ρ)) 0 :=
  still_laws H.checked rfl (entry_ok H) rfl rfl (by simp [Instr.places]) (by simp [Instr.subsets])
    (fun _ _ => rfl) fun hn => (Sure.Sub.refl _).leads hn (entry_tagged H) (fun e => by cases e; exact entry_free)
      (fun e => by cases e) (fun e => by cases e) (fun e => by cases e)

omit H in
/-- The relations that hold if a value goes from a variable of one of the two functions to one of the other. -/
theorem sub_cross {V : View} {s t : Ty} (ht : ∀ u ∈ t.regions, u < (fn (k + 1)).sig.lifetimes)
    (h : ∀ {a b}, (a, b) ∈ s.sub false (t.map (inst ρ)) → (fn k).Le K (mid n) a b) {x y : Region}
    (hxy : (x, y) ∈ (s.map (enc k)).sub false (t.map (enc (k + 1)))) :
    ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).Le x y := by
  obtain ⟨a, u, _, hu, ⟨rfl, rfl, hau⟩ | ⟨rfl, rfl, hau⟩⟩ := Ty.sub_maps _ (h := id) (h' := inst ρ) hxy <;>
    rw [Ty.map_id] at hau
  · exact cross (ht u hu) (.inl ⟨rfl, rfl, rfl, rfl, h hau⟩)
  · exact cross (ht u hu) (.inr ⟨rfl, rfl, rfl, rfl, h hau⟩)

omit H in
theorem sub_cross' {V : View} {s t : Ty} (hs : ∀ u ∈ s.regions, u < (fn (k + 1)).sig.lifetimes)
    (h : ∀ {a b}, (a, b) ∈ (s.map (inst ρ)).sub false t → (fn k).Le K (mid n) a b) {x y : Region}
    (hxy : (x, y) ∈ (s.map (enc (k + 1))).sub false (t.map (enc k))) :
    ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).Le x y := by
  obtain ⟨u, a, hu, _, ⟨rfl, rfl, hau⟩ | ⟨rfl, rfl, hau⟩⟩ := Ty.sub_maps _ (h := inst ρ) (h' := id) hxy <;>
    rw [Ty.map_id] at hau
  · exact cross (hs u hu) (.inr ⟨rfl, rfl, rfl, rfl, h hau⟩)
  · exact cross (hs u hu) (.inl ⟨rfl, rfl, rfl, rfl, h hau⟩)

/-- A loan on the level of the caller, while it waits. -/
theorem Calling.quiet_loan {V : View} {r : Region} {l : Node} {L' : Loan}
    (h : ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).In r (enc k l))
    (hl : ((fn k).program K).loan l = some L') {a : Access}
    (ha : a ∈ args.flatMap Operand.accesses ++ [⟨⟨d, []⟩, .deep, true⟩]) :
    a.conflicts ((fn k).program K) L' = false := by
  obtain ⟨b, h⟩ := h.source (H.waiting.left _)
  rw [dec_enc, Snap.push_view (by omega), below, Snap.push_view_same] at h
  have := H.quiet h hl
  simp only [Instr.invalidates, Bool.or_false, List.any_eq_false, Bool.not_eq_true] at this
  exact this a ha

/-- The types of an argument and of its parameter. -/
theorem arg_ty {j : Nat} {o : Operand} (ho : args[j]? = some o) : ∃ t, (fn (k + 1)).sig.inputs[j]? = some t ∧
    ∃ s, o.ty ((fn k).program K) = some s ∧ s.erase = t.erase := by
  obtain ⟨_, hargs, _⟩ := H.typed
  have := congrArg (·[j]?) hargs
  simp only [List.getElem?_map, ho, Option.map_some] at this
  cases ht : (fn (k + 1)).sig.inputs[j]? with
  | none => rw [ht] at this; cases this
  | some t =>
    rw [ht, Option.map_some, Option.some.injEq, Option.map_eq_some_iff] at this
    exact ⟨t, rfl, this⟩

/-- The parameter `j + 1` gets its argument. -/
theorem arg_laws {j : Nat} {o : Operand} (ho : args[j]? = some o) :
    Laws (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1) (entry K fn k T L n ρ)
      (entry K fn k T L n ρ) (entry K fn k T L n ρ)) 0 := by
  have con := one_contains (K := K) (fn := fn) (c := .assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1)
    (A := entry K fn k T L n ρ) (B := entry K fn k T L n ρ) (C := entry K fn k T L n ρ)
  obtain ⟨t, ht, s, hs, hst⟩ := arg_ty H ho
  have param : ((fn (k + 1)).program K).ty (j + 1) = t := by
    have := (List.getElem?_eq_some_iff.1 ht).1
    simp only [Fn.program, Fn.vars, List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left this, ht]; rfl
  have small : ∀ u ∈ t.regions, u < (fn (k + 1)).sig.lifetimes := fun u hu => by
    have := H.callee.closed
    simp only [Sig.closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_cons] at this
    exact this.1 t (.inr (List.mem_of_getElem? ht)) u hu
  have mem : o ∈ args := List.mem_of_getElem? ho
  refine still_laws H.checked rfl (entry_ok H) rfl ?_ ?_ ?_ ?_ fun hn => (Sure.Sub.refl _).leads hn (entry_tagged H)
    (fun e => by cases e) (fun e => by cases o <;> cases e) (fun e => by cases e; exact entry_fixed) (fun e => by cases e)
  · have h₁ := Operand.ty_ren (con k) o
    have h₂ := (con (k + 1)).ty (j + 1)
    rw [hs, Option.map_some] at h₁
    rw [param] at h₂
    have h₁ : (Expr.op (o.ren k)).ty (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1)
        (entry K fn k T L n ρ) (entry K fn k T L n ρ) (entry K fn k T L n ρ)).toProgram = _ := h₁
    simp only [Instr.wellTyped, Rvalue.ty_make h₁, Rvalue.taken_make h₁, Rvalue.around, Rvalue.goal, Function.comp,
      Place.ty, Place.mutable, Ty.at, Ty.mutable, Bool.true_and, Bool.and_true, Bool.not_false, Option.isSome_some,
      Option.map_some, Option.all_none, beq_iff_eq, Option.some.injEq]
    refine Eq.trans ?_ (congrArg Ty.erase h₂).symm
    simp only [Ty.map_erase, hst]
  · intro p hp
    simp only [Instr.places, Rvalue.places, Expr.places, Operand.places_ren, if_true, List.append_nil, List.mem_map] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    have hk : (entry K fn k T L n ρ).view k = (fn k).waiting K n := by
      rw [entry, Snap.push_view (by omega), below, Snap.push_view_same]
    refine (H.caller.used H.code (List.mem_flatMap.2 ⟨o, mem, hp⟩)).imp (fun h => ⟨k, p.var, rfl, ?_⟩) fun h =>
      levels_plain h fun a _ => ?_
    · rw [hk]; exact h
    · show ((entry K fn k T L n ρ).view k).lv a
      rw [hk]; trivial
  · intro a b hab
    have h₁ := Operand.ty_ren (con k) o
    have h₂ := (con (k + 1)).ty (j + 1)
    rw [hs, Option.map_some] at h₁
    rw [param] at h₂
    have hab : (a, b) ∈ (s.map (enc k)).sub false (t.map (enc (k + 1))) := by
      have e₁ : (Rvalue.make (.op (o.ren k))).ty (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1)
          (entry K fn k T L n ρ) (entry K fn k T L n ρ) (entry K fn k T L n ρ)).toProgram = _ := Rvalue.ty_make h₁
      simp only [Instr.subsets, e₁, Place.ty, Ty.at, List.append_nil] at hab
      have e₂ : (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1)
          (entry K fn k T L n ρ) (entry K fn k T L n ρ) (entry K fn k T L n ρ)).toProgram.ty
            (enc (k + 1) (j + 1)) = _ := h₂
      rw [e₂] at hab
      exact hab
    refine sub_cross small (fun {a b} h => H.base ?_) hab
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(o, t), ?_, ?_⟩))
    · refine List.mem_of_getElem? (i := j) ?_
      simp [List.getElem?_zip_eq_some, ho, ht]
    · simpa only [hs] using h
  · intro r i l L' h hl
    have no : ∀ a ∈ (o.ren k).accesses ++ [⟨⟨enc (k + 1) (j + 1), []⟩, .shallow, true⟩],
        a.conflicts (one K fn (.assign ⟨enc (k + 1) (j + 1), []⟩ (.make (.op (o.ren k))) 1)
          (entry K fn k T L n ρ) (entry K fn k T L n ρ) (entry K fn k T L n ρ)).toProgram (L'.ren i) = false := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · rw [Operand.accesses_ren] at ha
        obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
        by_cases hi : i = k
        · subst hi
          refine (a.conflicts_ren (con i) L').trans ?_
          exact H.quiet_loan h hl (List.mem_append_left _ (List.mem_flatMap.2 ⟨o, mem, ha'⟩))
        · exact other_level (Ne.symm hi) ⟨a.place.var, rfl⟩ _
      · obtain rfl := List.mem_singleton.1 ha
        by_cases hi : i = k + 1
        · subst hi
          obtain ⟨b, h⟩ := h.source (H.waiting.left _)
          rw [dec_enc, entry, Snap.push_view_same] at h
          exact h.elim
        · exact other_level (Ne.symm hi) ⟨j + 1, rfl⟩ _
    simp only [Instr.invalidates, Instr.accesses, Rvalue.accesses, Expr.accesses, Rvalue.writeDepth, Bool.or_false,
      List.any_eq_false, Bool.not_eq_true]
    exact no

/-! ## The end of a function -/

variable {to : Node}

omit H in
/-- The caller has its result, or there was a panic, and it goes on at `to`. The function that has ended still has its storage. Of its loans
those are left that are behind a pointer: they may be in the result. -/
noncomputable def after (K : Crate) (fn : Nat → Fn) (k : Nat) (T : Snap) (L : Region → Region → Prop) (to : Node) : Snap where
  view := put (T.push k ((fn k).view K (start to)) L).view (k + 1) (.empty False)
  link := (T.push k ((fn k).view K (start to)) L).link
  left l := ∃ m L', l = enc (k + 1) m ∧ ((fn (k + 1)).program K).loan m = some L' ∧ .deref ∈ L'.place.path

omit H in
theorem after_view {i : Nat} (h : i ≠ k + 1) :
    (after K fn k T L to).view i = (T.push k ((fn k).view K (start to)) L).view i := by
  simp only [after, put_other _ _ h]

omit H in
theorem after_top : (after K fn k T L to).view (k + 1) = .empty False := by simp only [after, put_same]

theorem after_ok : (after K fn k T L to).Ok K fn := by
  intro i x r hx hr
  by_cases hi : i = k + 1
  · subst hi; rw [after_top] at hx; exact hx.elim
  · rw [after_view hi] at hx ⊢
    exact push_ok (L := L) H.waiting H.caller.lv_of_live i hx hr

theorem after_le {a b : Region} (h : (T.push k ((fn k).view K (start to)) L).Le a b) :
    (after K fn k T L to).Le a b := by
  refine Snap.Le.mono (T := T.push k ((fn k).view K (start to)) L) (T' := after K fn k T L to)
    (fun {i a b} h => ?_) (fun h => h) h
  by_cases hi : i = k + 1
  · subst hi
    rw [Snap.push_view (by omega), H.waiting.free (by omega)] at h
    rw [after_top]; exact h
  · rwa [after_view hi]

theorem after_in {r : Region} {l : Node} (h : (T.push k ((fn k).view K (start to)) L).In r l) :
    (after K fn k T L to).In r l := by
  refine Snap.In.mono (T := T.push k ((fn k).view K (start to)) L) (T' := after K fn k T L to)
    (fun {i a b} h => ?_) (fun h => h) (fun {i b} h => ?_) h
  · by_cases hi : i = k + 1
    · subst hi
      rw [Snap.push_view (by omega), H.waiting.free (by omega)] at h
      rw [after_top]; exact h
    · rwa [after_view hi]
  · rcases h with h | ⟨hi, h⟩
    · exact (H.waiting.left _ h).elim
    refine .inr ⟨hi, ?_⟩
    by_cases hi : i = k + 1
    · subst hi
      rw [Snap.push_view (by omega), H.waiting.free (by omega)] at h
      exact h.elim
    · rwa [after_view hi]

/-- What the function that ends knows about the lifetimes of its signature is declared, so the caller knows it. -/
theorem Calling.short {p : Nat} {a u b v : Region} (ha : link (fn (k + 1)) ρ a u) (hb : link (fn (k + 1)) ρ b v)
    (h : (fn (k + 1)).Le K p u v) : ((fn k).waiting K n).le a b := by
  obtain ⟨hu, rfl⟩ := ha
  obtain ⟨hv, rfl⟩ := hb
  exact H.callee.known (R := fun x y => (fn k).Le K (mid n) (inst ρ x) (inst ρ y)) h hu hv (fun _ => Fn.Le.refl _)
    Fn.Le.trans fun h => H.base (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩))

theorem Calling.step_next (hto : to ∈ next :: unwind.toList) :
    ((fn k).waiting K n).Step ((fn k).view K (start to)) (fn k).Both L :=
  have h := H.caller.step_succ (L := L) (m := to) H.univ H.code hto
  ⟨h.link, h.le⟩

omit H in
/-- The last instruction of a function: does it end with a result, or after a panic? -/
def final (result : Bool) : Instr := if result then .ret else .resume

omit H in
/-- What happens to the variable `d` of the caller. It gets the result, which level `k + 1` has in variable 0. After a
panic it loses its value, but keeps its storage. For this the laws of `storageDead` are enough (`forget`). -/
def finish (k : Nat) (d : Var) (result : Bool) : Instr :=
  if result then .assign ⟨enc k d, []⟩ (.make (.op (.move ⟨enc (k + 1) 0, []⟩))) 1 else .storageDead (enc k d) 1

omit H in
theorem finish_succs {b : Bool} : (finish k d b).succs = [1] := by cases b <;> rfl
omit H in
theorem finish_defs {b : Bool} : (finish k d b).defs = [enc k d] := by cases b <;> rfl
omit H in
theorem finish_kills {b : Bool} : (finish k d b).kills = some ⟨enc k d, []⟩ := by cases b <;> rfl
omit H in
theorem finish_loan {b : Bool} {A B C : Snap} : (one K fn (finish k d b) A B C).loan 0 = none := by cases b <;> rfl
omit H in
theorem final_loan {i : Nat} {r : Node} {b : Bool} (hr : (fn i).code[r]? = some (final b)) :
    ((fn i).program K).loan r = none := by
  cases b <;> simp [Program.loan, Fn.program, hr, final]

/-- What the caller is sure of after the call. -/
theorem Calling.leads (hto : to ∈ next :: unwind.toList) (never : ¬ ((fn k).sure n).never) :
    ((fn k).sure n).Leads ((fn k).program K) (.call d f ρ args next unwind) to ((fn k).sure to) :=
  (Fn.sure_leads _ H.code hto never).resolve_left fun ⟨_, _, _, _, _, _, h, _⟩ => by cases h

theorem Calling.tagged (hto : to ∈ next :: unwind.toList) (never : ¬ ((fn k).sure n).never) {t : Var} {p : Place} {vs : List Int} :
    ¬ ((fn k).sure to).tagged t p vs := fun h => by
  rcases (H.leads hto never).tagged h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

omit H in
theorem never_below {V : View} (h : ¬ ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).sure.never) :
    ¬ ((fn k).sure n).never := fun h' => h ⟨k, by
  rw [Snap.push_view (by omega), below, Snap.push_view_same]; exact h'⟩

theorem Calling.after_tagged (hto : to ∈ next :: unwind.toList) (never : ¬ ((fn k).sure n).never) {t : Var} {p : Place}
    {vs : List Int} : ¬ (after K fn k T L to).sure.tagged t p vs := by
  rintro ⟨i, t, p, rfl, rfl, h⟩
  by_cases hi : i = k + 1
  · subst hi; rw [after_top] at h; exact h
  rw [after_view hi] at h
  by_cases hi : i = k
  · subst hi; rw [Snap.push_view_same, Fn.view_sure] at h; exact H.tagged hto never h
  · rw [Snap.push_view hi] at h; exact H.waiting.tagged h

/-- After a call, nothing is sure that was not sure while the caller waited. -/
theorem Calling.after_sub {V : View} (hto : to ∈ next :: unwind.toList) (never : ¬ ((fn k).sure n).never) :
    (after K fn k T L to).sure.Sub ((below K fn k T L n).push (k + 1) V (link (fn (k + 1)) ρ)).sure := by
  have lead := H.leads hto never
  refine Snap.sure_sub fun i => ?_
  by_cases hi : i = k + 1
  · subst hi; rw [after_top]; exact Sure.nothing_sub _
  rw [after_view hi, Snap.push_view hi]
  by_cases hi : i = k
  · subst hi
    rw [below, Snap.push_view_same, Snap.push_view_same, Fn.view_sure]
    refine ⟨⟨fun h => ?_, fun h => (H.tagged hto never h).elim⟩, fun h => ?_, fun h => (lead.never h).elim⟩
    · exact (lead.known h).resolve_right (by rintro (⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩) <;> cases h)
    · rcases lead.free h with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · cases h
  · rw [below, Snap.push_view hi, Snap.push_view hi]
    exact .refl _

/-- The function on level `k + 1` ends at its node `r`, and its caller goes on at `to`. -/
theorem end_laws (result : Bool) {r : Node} (hr : (fn (k + 1)).code[r]? = some (final result))
    (hto : to ∈ next :: unwind.toList) :
    Laws (one K fn (finish k d result)
      ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
      ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
      (after K fn k T L to)) 0 := by
  have con := one_contains (K := K) (fn := fn)
    (c := finish k d result)
    (A := (below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
    (B := (below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
    (C := after K fn k T L next)
  obtain ⟨_, _, hout⟩ := H.typed
  have hT := H.wait
  have step := H.callee.step_mid (L := link (fn (k + 1)) ρ) (fun h => h.1) hr
  have ok : ∀ p, ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K p) (link (fn (k + 1)) ρ)).Ok K fn :=
    fun p => push_ok hT H.callee.lv_of_live
  have out : ((fn (k + 1)).program K).ty 0 = (fn (k + 1)).sig.output := rfl
  have t₀ := (con (k + 1)).ty 0
  have t₁ := (con k).ty d
  rw [out] at t₀
  -- lifetimes that are live afterwards are not of the function that ends
  have lv_after : ∀ {a}, (after K fn k T L to).Lv a → (dec a).1 ≠ k + 1 ∧
      (T.push k ((fn k).view K (start to)) L).Lv a := by
    rintro _ ⟨i, a, rfl, h⟩
    by_cases hi : i = k + 1
    · subst hi; rw [after_top] at h; exact h.elim
    · rw [after_view hi] at h
      exact ⟨by simpa using hi, i, a, rfl, h⟩
  have loan : ∀ {l L'}, (one K fn (finish k d result)
      ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
      ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
      (after K fn k T L to)).loan l = some L' →
      ∃ i n L'', l = enc i n ∧ ((fn i).program K).loan n = some L'' ∧ L' = L''.ren i := levels_loan finish_loan
  constructor
  · intro i hi; cases hi
    cases result with
    | false => rfl
    | true =>
    simp only [finish, if_true, Instr.wellTyped, Rvalue.ty, Rvalue.taken, Rvalue.around, Rvalue.goal, Function.comp, Place.ty,
      Place.owned, Place.mutable, Ty.at, Ty.owned, Ty.mutable, Bool.true_and, Bool.and_true, Bool.not_false, Option.isSome_some,
      Option.map_some, Option.all_none, if_true, beq_iff_eq, Option.some.injEq]
    refine (congrArg Ty.erase t₀).trans (Eq.trans ?_ (congrArg Ty.erase t₁).symm)
    simp only [Ty.map_erase, hout]
  · intro i p hi hp; cases hi
    cases result with
    | false => cases hp
    | true =>
    simp only [finish, Instr.places, Rvalue.places, Expr.places, Operand.places, if_true, List.append_nil,
      List.mem_singleton] at hp
    subst hp
    refine .inl ⟨k + 1, 0, rfl, ?_⟩
    show (((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ)).view (k + 1)).live 0
    rw [Snap.push_view_same]
    exact (H.callee.used (p := ⟨0, []⟩) hr (by simp [final, Instr.places])).resolve_right (by simp [Place.plain])
  · rintro i _ _ ⟨j, x, rfl, hx⟩
    refine ⟨j, x, rfl, ?_⟩
    replace hx : (((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r))
      (link (fn (k + 1)) ρ)).view j).live x := hx
    show (((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ)).view j).live x
    by_cases hj : j = k + 1
    · subst hj; rw [Snap.push_view_same] at hx ⊢; exact H.callee.live_start hr hx
    · rwa [Snap.push_view hj] at hx ⊢
  · rintro i _ m hi hm ⟨j, x, rfl, hx⟩ hd
    cases hi; obtain rfl := List.mem_singleton.1 (finish_succs ▸ hm)
    refine ⟨j, x, rfl, ?_⟩
    replace hx : ((after K fn k T L to).view j).live x := hx
    show (((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ)).view j).live x
    by_cases hj : j = k + 1
    · subst hj; rw [after_top] at hx; exact hx.elim
    rw [after_view hj] at hx
    rw [Snap.push_view hj, below]
    by_cases hj : j = k
    · subst hj; rw [Snap.push_view_same] at hx ⊢
      refine H.caller.live_succ H.code hto hx fun h => hd ?_
      simp only [Instr.defs, List.mem_singleton] at h
      simp [finish_defs, h]
    · rwa [Snap.push_view hj] at hx ⊢
  · rintro i _ _ ⟨j, a, rfl, _, ha⟩
    refine ⟨j, a, rfl, ?_, ha⟩
    show (((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ)).view j).lv a
    by_cases hj : j = k + 1
    · subst hj; rw [Snap.push_view_same]; exact H.callee.universal_start hr ha
    · rw [Snap.push_view hj]; exact hT.lv j a
  · rintro i _ m hi hm ⟨j, a, rfl, h, ha⟩
    cases hi; obtain rfl := List.mem_singleton.1 (finish_succs ▸ hm)
    refine ⟨j, a, rfl, ?_, ha⟩
    replace h : ((after K fn k T L to).view j).lv a := h
    show (((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ)).view j).lv a
    by_cases hj : j = k + 1
    · subst hj; rw [after_top] at h; exact h.elim
    · rw [Snap.push_view hj]; exact hT.lv j a
  · intro x r p hx hr; exact one_lv (ok _) (ok _) (after_ok H) hx hr
  · exact levels_both H.checked
  · intro i a b _ h ha hb both
    exact Snap.Le.push hT step h ha hb fun ha => by simpa only [Both, one, levels, ha] using both
  · intro i m a b hi hm h ha hb both
    cases hi; obtain rfl := List.mem_singleton.1 (finish_succs ▸ hm)
    have ⟨ha₁, ha⟩ := lv_after ha
    have ⟨hb₁, hb⟩ := lv_after hb
    refine after_le H (Snap.Le.push H.waiting (H.step_next hto) ?_ ha hb fun ha => by
      simpa only [Both, one, levels, ha] using both)
    exact Snap.Le.cut H.waiting H.short ha₁ hb₁ h
  · intro i a b hi hab
    cases hi
    cases result with
    | false => cases hab
    | true =>
    simp only [finish, Instr.subsets, Rvalue.ty, Place.ty, Place.mutable, Ty.at, Ty.mutable, if_true, List.append_nil] at hab
    have hab : (a, b) ∈ ((fn (k + 1)).sig.output.map (enc (k + 1))).sub false
        ((((fn k).program K).ty d).map (enc k)) := by
      rw [← t₀, ← t₁]; exact hab
    refine sub_cross' (fun u hu => ?_) (fun {a b} h => H.base ?_) hab
    · have := H.callee.closed
      simp only [Sig.closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_cons] at this
      exact this.1 _ (.inl rfl) u hu
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  · intro i a l _ h ha
    exact Snap.In.push hT step h ha fun _ _ h hb => H.callee.in_mid hr h hb
  · intro i m a l L' hi hm h ha hl hk
    cases hi; obtain rfl := List.mem_singleton.1 (finish_succs ▸ hm)
    obtain ⟨i, l, L'', rfl, hl', rfl⟩ := loan hl
    clear hl
    replace h : ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r))
      (link (fn (k + 1)) ρ)).In a (enc i l) := h
    by_cases hi : i = k + 1
    · -- what the function has borrowed is behind a pointer
      subst hi
      obtain ⟨b, hb⟩ := h.source (H.waiting.left _)
      rw [dec_enc, Snap.push_view_same] at hb
      have := H.callee.not_invalidated_mid hr (final_loan hr) hb hl'
      have deref : .deref ∈ L''.place.path := by
        cases result <;> simp only [final, if_true, Bool.false_eq_true, if_false, Instr.invalidates, Bool.or_eq_false_iff,
          decide_eq_false_iff_not, Classical.not_not] at this <;> exact this.2
      exact .here (.inl ⟨l, L'', rfl, hl', deref⟩)
    · have ⟨ha₁, ha⟩ := lv_after ha
      refine after_in H (Snap.In.push H.waiting (H.step_next hto) (Snap.In.cut H.waiting H.short (by simpa using hi) ha₁ h) ha
        fun hi b h hb => ?_)
      simp only [dec_enc] at hi h ⊢
      subst hi
      refine H.caller.in_succ H.code hto h hb hl' ?_
      have := Place.overlaps_ren (i := i) ⟨d, []⟩ L''.place
      rw [finish_kills, Option.any_some] at hk
      simp only [Instr.kills, Option.any_some]
      rw [← this]; exact hk
  · intro L' hl; rw [finish_loan] at hl; cases hl
  · intro i a l L' hi h _ hl
    cases hi
    obtain ⟨i, l, L'', rfl, hl', rfl⟩ := loan hl
    clear hl
    have no : ∀ a ∈ ([⟨⟨enc (k + 1) 0, []⟩, .deep, true⟩, ⟨⟨enc k d, []⟩, .shallow, true⟩] : List Access),
        a.conflicts (one K fn (finish k d result)
          ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ))
          ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (mid r)) (link (fn (k + 1)) ρ))
          (after K fn k T L to)).toProgram (L''.ren i) = false := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · by_cases hi : i = k + 1
        · -- the variable for the result is never borrowed
          subst hi
          have h₀ : L''.place.var ≠ 0 := by
            obtain ⟨c, hc⟩ := loan_node hl'
            have := List.all_eq_true.1 H.callee.typed c (List.mem_of_getElem? hc)
            have := (Bool.and_eq_true_iff.1 this).2
            simp only [Program.loan, Fn.program, hc] at hl'
            split at hl'
            · next hc' =>
              cases hc'
              split at hl'
              · cases hl'; simpa [Instr.regular] using this
              · cases hl'
            · cases hl'
          have : (enc (k + 1) 0 == enc (k + 1) L''.place.var) = false := by
            rw [enc_beq]; exact beq_eq_false_iff_ne.2 (Ne.symm h₀)
          simp only [Access.conflicts, Loan.ren, Place.ren, this, Bool.false_and]
        · exact other_level (Ne.symm hi) ⟨0, rfl⟩ _
      · by_cases hi : i = k
        · subst hi
          have := H.quiet_loan h hl' (List.mem_append_right _ (List.mem_singleton.2 rfl))
          refine (Access.conflicts_ren (con i) ⟨⟨d, []⟩, .shallow, true⟩ L'').trans ?_
          simp only [Access.conflicts, Depth.reaches, Bool.and_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at this ⊢
          exact this.imp id fun h => ⟨h.1, .inl h.2⟩
        · exact other_level (Ne.symm hi) ⟨d, rfl⟩ _
    cases result <;> simp only [finish, if_true, Bool.false_eq_true, if_false, Instr.invalidates, Instr.accesses, Rvalue.accesses,
      Expr.accesses, Operand.accesses, Rvalue.writeDepth, Bool.or_false, List.any_eq_false, Bool.not_eq_true]
    · exact fun a ha => no a (List.mem_cons_of_mem _ ha)
    · exact no
  · intro i m hi hm hn
    cases hi; obtain rfl := List.mem_singleton.1 (finish_succs ▸ hm)
    refine .inr ?_
    show Sure.Leads _ _ _ ((below K fn k T L n).push (k + 1) ((fn (k + 1)).view K (start r)) (link (fn (k + 1)) ρ)).sure
      (after K fn k T L to).sure
    have never := never_below hn
    refine (H.after_sub hto never).leads hn (H.after_tagged hto never) ?_ ?_ ?_ ?_
    · cases result <;> (intro x m h; cases h)
    · cases result <;> (intro d r p m h; cases h)
    · intro d' e m π h hf
      cases result with
      | false => cases h
      | true =>
        cases h
        have hf := Snap.sure_fixed_enc.1 hf
        rw [after_view (by omega), Snap.push_view_same, Fn.view_sure] at hf
        exact (H.leads hto never).returned rfl hf
    · cases result <;> (intro d f ρ args next unwind h; cases h)

/-- The storage of a variable is freed after the function has ended. -/
theorem dead_laws (x : Var) (tagged : ∀ {t p vs}, ¬ (after K fn k T L to).sure.tagged t p vs) :
    Laws (one K fn (.storageDead (enc (k + 1) x) 1) (after K fn k T L to) (after K fn k T L to) (after K fn k T L to)) 0 := by
  refine still_laws H.checked rfl (after_ok H) rfl rfl (by simp [Instr.places]) (by simp [Instr.subsets]) ?_
    fun hn => (Sure.Sub.refl _).leads hn tagged (fun e => by cases e)
      (fun e => by cases e) (fun e => by cases e) (fun e => by cases e)
  intro a i l L' h hl
  simp only [Instr.invalidates, Instr.accesses, List.any_cons, List.any_nil, Bool.or_false]
  by_cases hi : i = k + 1
  · subst hi
    have deref : .deref ∈ L'.place.path := by
      obtain ⟨j, b, h⟩ := Flow.source h
      rcases h with ⟨m, L'', hm, hl', h⟩ | ⟨rfl, h⟩
      · obtain ⟨_, rfl⟩ := enc_inj.1 hm
        cases hl.symm.trans hl'; exact h
      · rw [dec_enc, after_top] at h; exact h.elim
    have : L'.place.path.isSuffixOf [] = false := by
      rw [Bool.eq_false_iff]; intro h
      have := List.isSuffixOf_iff_suffix.1 h
      rw [List.suffix_nil.1 this] at deref; cases deref
    simp [Access.conflicts, Loan.ren, Place.ren, Depth.reaches, deref, this]
  · exact other_level (Ne.symm hi) ⟨x, rfl⟩ _

end calling
end Safety
