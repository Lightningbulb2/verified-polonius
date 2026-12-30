/-
# The rules of Polonius, for one function

`VP/Spec.lean` and `VP/Alpha.lean` define from tables of bytes what is live, which loans are in a lifetime, and what
an error is. Here this becomes rules about the instructions of a function: what holds at `start n` holds at `mid n`,
and what holds there holds at the start of every successor, as long as the lifetimes are live and the loan is not
killed. `Fn.In` and `Fn.Le` stand for what *both* rule sets say, so whoever breaks them makes an error for both. The
proof of safety uses the rules only through this file.
-/
import Safety.Types

namespace Safety
open VP.Sanity VP.Spec
open VP.Alpha (BothError)

variable {K : Crate} {F : Fn}

/-! ## The tables hold the rows written into them -/

theorem mem_nodes {n : Node} {i : Instr} : (n, i) ∈ F.nodes ↔ F.code[n]? = some i := by
  simp only [Fn.nodes, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨i', n', h, rfl, rfl⟩; exact List.mem_zipIdx_iff_getElem?.1 h
  · intro h; exact ⟨i, n, List.mem_zipIdx_iff_getElem?.2 h, rfl, rfl⟩

theorem loan_node {n : Node} {l : Loan} (h : (F.program K).loan n = some l) : ∃ i, F.code[n]? = some i := by
  unfold Program.loan at h
  split at h
  · next hc => exact ⟨_, hc⟩
  · cases h

theorem mem_loans {n : Node} {l : Loan} : (n, l) ∈ F.loans K ↔ (F.program K).loan n = some l := by
  simp only [Fn.loans, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨_, _, _, _, h, rfl, rfl⟩; exact h
  · intro h
    have ⟨i, hi⟩ := loan_node h
    exact ⟨n, i, mem_nodes.2 hi, l, h, rfl, rfl⟩

theorem lt_bound {l : List Nat} {a : Nat} (h : a ∈ l) : a < bound l := by
  have key : ∀ (l : List Nat) (m : Nat), m ≤ l.foldl (fun m n => max m (n + 1)) m ∧
      ∀ a ∈ l, a < l.foldl (fun m n => max m (n + 1)) m := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons b l ih =>
      intro m
      have ⟨h₁, h₂⟩ := ih (max m (b + 1))
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, by omega, h₂⟩
  exact (key l 0).2 a h

/-- What `inRange` says, in the form in which it is used. -/
structure Ranges (K : Crate) (F : Fn) : Prop where
  points : 2 * F.code.length < 2 ^ 32
  vars : F.vars.length < 2 ^ 32
  region : ∀ r ∈ F.regions K, r < 2 ^ 32
  succ : ∀ {n : Node} {i : Instr} {m : Node}, F.code[n]? = some i → m ∈ i.succs → m < F.code.length
  var : ∀ {n : Node} {i : Instr} {x : Var}, F.code[n]? = some i → x ∈ i.uses ∨ x ∈ i.defs ∨ x ∈ i.drops →
    x < F.vars.length

theorem Instr.uses_of_needs {P : Program} {u : Nat} {i : Instr} {x : Var} (h : x ∈ i.needs P u) : x ∈ i.uses := by
  simp only [Instr.needs, Instr.uses, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := h; exact ⟨p, hp, rfl⟩

theorem Fn.inRange.ranges (h : F.inRange K = true) : Ranges K F := by
  simp only [Fn.inRange, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.mem_append] at h
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := h
  exact ⟨h₁, h₂, fun r hr => Nat.lt_of_lt_of_le (lt_bound hr) h₃,
    fun hi hm => (h₄ _ _ (mem_nodes.2 hi)).1 _ hm,
    fun hi hx => (h₄ _ _ (mem_nodes.2 hi)).2 _ (by rcases hx with h | h | h <;> simp [h])⟩

theorem node_lt {n : Node} {i : Instr} (h : F.code[n]? = some i) : n < F.code.length :=
  (List.getElem?_eq_some_iff.1 h).1

section tables
variable (H : Ranges K F)
include H

theorem points_lt {n : Node} {i : Instr} (h : F.code[n]? = some i) :
    n < 2 ^ 32 ∧ start n < 2 ^ 32 ∧ mid n < 2 ^ 32 := by
  have := node_lt h
  have := H.points
  simp only [start, mid]; omega

theorem universal_lt {u : Region} (h : u < F.sig.lifetimes) : u < 2 ^ 32 := by
  refine H.region _ ?_
  simp only [Fn.regions, List.mem_append, List.mem_range]
  exact .inl (.inl (.inl h))

theorem has_universal {u : Region} : (F.facts K).universal_region.Has u ↔ u < F.sig.lifetimes :=
  (tab1_has (by decide) fun _ h => universal_lt H (List.mem_range.1 h)).trans List.mem_range

theorem has_issued {r l p : Nat} : (F.facts K).loan_issued_at.Has r l p ↔ (r, l, p) ∈ Rows.loanIssuedAt K F := by
  refine tab3_has (by decide) ?_
  simp only [Rows.loanIssuedAt, List.mem_map, Prod.exists, forall_exists_index, and_imp, Prod.forall,
    Prod.mk.injEq]
  rintro _ _ _ n l hl rfl rfl rfl
  have ⟨i, hi⟩ := loan_node (mem_loans.1 hl)
  have := points_lt H hi
  refine ⟨H.region _ ?_, this.1, this.2.2⟩
  simp only [Fn.regions, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨_, hl, rfl⟩)

theorem has_edge {p q : Nat} : (F.facts K).cfg_edge.Has p q ↔ (p, q) ∈ Rows.cfgEdge F := by
  refine tab2_has (by decide) ?_
  simp only [Rows.cfgEdge, List.mem_flatMap, Prod.exists, forall_exists_index, and_imp, Prod.forall]
  intro _ _ n i hi h
  have hi := mem_nodes.1 hi
  have hn := points_lt H hi
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_map] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩
  · exact hn.2
  · have := H.succ hi hm
    have := H.points
    exact ⟨hn.2.2, by simp only [start]; omega⟩

theorem has_killed {l p : Nat} : (F.facts K).loan_killed_at.Has l p ↔ (l, p) ∈ Rows.loanKilledAt K F := by
  refine tab2_has (by decide) ?_
  simp only [Rows.loanKilledAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
    forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq]
  rintro _ _ n i hi k l hl _ rfl rfl
  have ⟨j, hj⟩ := loan_node (mem_loans.1 hl)
  exact ⟨(points_lt H hj).1, (points_lt H (mem_nodes.1 hi)).2.2⟩

theorem has_subset {a b p : Nat} : (F.facts K).subset_base.Has a b p ↔ (a, b, p) ∈ Rows.subsetBase K F := by
  refine tab3_has (by decide) ?_
  simp only [Rows.subsetBase, List.mem_flatMap, List.mem_map, Prod.exists, forall_exists_index, and_imp,
    Prod.forall, Prod.mk.injEq]
  rintro _ _ _ n i hi a b hab rfl rfl rfl
  have hr : ∀ c, c = a ∨ c = b → c ∈ F.regions K := fun c hc => by
    simp only [Fn.regions, List.mem_append, List.mem_flatMap, Prod.exists]
    exact .inr ⟨n, i, hi, a, b, hab, by simpa using hc⟩
  exact ⟨H.region _ (hr _ (.inl rfl)), H.region _ (hr _ (.inr rfl)), (points_lt H (mem_nodes.1 hi)).2.2⟩

theorem has_invalidated {p l : Nat} :
    (F.facts K).loan_invalidated_at.Has p l ↔ (p, l) ∈ Rows.loanInvalidatedAt K F := by
  refine tab2_has (by decide) ?_
  simp only [Rows.loanInvalidatedAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
    forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq]
  rintro _ _ n i hi k l hl _ rfl rfl
  have ⟨j, hj⟩ := loan_node (mem_loans.1 hl)
  exact ⟨(points_lt H (mem_nodes.1 hi)).2.1, (points_lt H hj).1⟩

theorem has_var {f : Instr → List Var} (hf : ∀ i x, x ∈ f i → x ∈ i.uses ∨ x ∈ i.defs ∨ x ∈ i.drops)
    {x p : Nat} : (tab2 (Rows.varAt F f)).Has x p ↔ ∃ n i, F.code[n]? = some i ∧ x ∈ f i ∧ p = mid n := by
  refine (tab2_has (by decide) ?_).trans ?_
  · simp only [Rows.varAt, List.mem_flatMap, List.mem_map, Prod.exists, forall_exists_index, and_imp,
      Prod.forall, Prod.mk.injEq]
    rintro _ _ n i hi x hx rfl rfl
    have hi := mem_nodes.1 hi
    exact ⟨Nat.lt_trans (H.var hi (hf _ _ hx)) H.vars, (points_lt H hi).2.2⟩
  · simp only [Rows.varAt, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq, mem_nodes]
    constructor
    · rintro ⟨n, i, hi, _, hx, rfl, rfl⟩; exact ⟨n, i, hi, hx, rfl⟩
    · rintro ⟨n, i, hi, hx, rfl⟩; exact ⟨n, i, hi, x, hx, rfl, rfl⟩

theorem has_regions {x r : Nat} (h : r ∈ ((F.program K).ty x).regions) :
    (F.facts K).use_of_var_derefs_origin.Has x r := by
  refine (tab2_has (by decide) ?_).2 ?_
  · simp only [Rows.useOfVarDerefsOrigin, List.mem_flatMap, List.mem_map, Prod.exists,
      forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq]
    rintro _ _ t x ht r hr rfl rfl
    have ht := List.mem_zipIdx_iff_getElem?.1 ht
    have hx := (List.getElem?_eq_some_iff.1 ht).1
    refine ⟨Nat.lt_trans hx H.vars, H.region _ ?_⟩
    simp only [Fn.regions, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inr ⟨t, List.mem_of_getElem? ht, hr⟩))
  · simp only [Rows.useOfVarDerefsOrigin, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq]
    cases ht : F.vars[x]? with
    | none => simp [Fn.program, ht, Ty.regions] at h
    | some t =>
      simp only [Fn.program, ht, Option.getD_some] at h
      exact ⟨t, x, List.mem_zipIdx_iff_getElem?.2 ht, r, h, rfl, rfl⟩

omit H in
theorem no_drops {x r : Nat} : ¬ (F.facts K).drop_of_var_derefs_origin.Has x r := fun h => by
  simpa using (tab2_has (rows := []) (by decide) (by simp)).1 h

omit H in
theorem no_backward {r : Region} : ¬ F.directions.backward_only.Has r := fun h => by
  simpa using (tab1_has (rows := []) (by decide) (by simp)).1 h

end tables

/-! ## The relations of the rules -/

namespace Fn
variable (K F)

/-- The variable may still be used, before it gets another value. -/
def Live (x : Var) (p : Nat) : Prop := VarLiveOnEntry (F.facts K) x p
/-- The lifetime matters at this point. -/
def Lv (r : Region) (p : Nat) : Prop := OriginLiveOnEntry (F.facts K) r p
/-- Loans move both ways along with this lifetime, in the rules of `VP/Alpha.lean`. For a lifetime of the signature
they never move back, but `Gets` makes up for it. -/
def Both (r : Region) : Prop := ¬ F.directions.forward_only.Has r ∨ r < F.sig.lifetimes
/-- For `VP/Alpha.lean`: the loan is in the lifetime at this point, or in one of the signature. In the second case it
remains in scope until it is killed. -/
def Gets (p : Nat) (r : Region) (l : Node) : Prop :=
  ∃ r', (r' = r ∨ r' < F.sig.lifetimes) ∧ VP.Alpha.Reaches (F.facts K) F.directions l r' p
/-- For both rule sets: at this point every loan in `a` is in `b`, too. -/
def Le (p : Nat) (a b : Region) : Prop :=
  (a = b ∨ Subset (F.facts K) a b p) ∧ ∀ l, F.Gets K p a l → F.Gets K p b l
/-- For `VP/Alpha.lean`: the loan is in scope at this point, or issued there. -/
def Scope (p : Nat) (l : Node) : Prop :=
  VP.Alpha.InScope (F.facts K) F.directions l p ∨ ∃ r, (F.facts K).loan_issued_at.Has r l p
/-- For both rule sets: at this point the loan is in the lifetime. -/
def In (p : Nat) (r : Region) (l : Node) : Prop :=
  OriginContainsLoanOnEntry (F.facts K) r l p ∧ F.Gets K p r l ∧ F.Scope K p l

/-- The function is valid, and the borrow checker accepts it: no illegal access that both rule sets see, and no
relation between lifetimes of the signature that is not declared. -/
structure Accepted : Prop where
  typed : F.wellTyped K = true
  ranges : Ranges K F
  closed : F.sig.closed = true
  legal : ∀ l p, ¬ BothError (F.facts K) F.directions l p
  declared : ∀ a b p, ¬ SubsetError (F.facts K) a b p

end Fn

theorem Fn.Le.refl {p : Nat} (a : Region) : F.Le K p a a := ⟨.inl rfl, fun _ => id⟩

theorem Fn.Le.trans {p : Nat} {a b c : Region} (h₁ : F.Le K p a b) (h₂ : F.Le K p b c) : F.Le K p a c := by
  refine ⟨?_, fun l h => h₂.2 l (h₁.2 l h)⟩
  rcases h₁.1 with rfl | h₁
  · exact h₂.1
  · rcases h₂.1 with rfl | h₂
    · exact .inr h₁
    · exact .inr (.trans h₁ h₂)

theorem Fn.In.le {p : Nat} {a b : Region} {l : Node} (h : F.In K p a l) (hab : F.Le K p a b) : F.In K p b l := by
  refine ⟨?_, hab.2 l h.2.1, h.2.2⟩
  rcases hab.1 with rfl | hab
  · exact h.1
  · exact .subset h.1 hab

/-! ## Steps along the control flow -/

section edges
variable (H : Ranges K F)
include H

/-- The lifetimes of the signature are live everywhere. -/
theorem universal_edge {p q : Nat} (he : (F.facts K).cfg_edge.Has p q) {u : Region} (hu : u < F.sig.lifetimes) :
    F.Lv K u p ∧ F.Lv K u q :=
  ⟨.inr (.inr ⟨(has_universal H).2 hu, q, .inl he⟩), .inr (.inr ⟨(has_universal H).2 hu, p, .inr he⟩)⟩

theorem gets_step {p q : Nat} {r : Region} {l : Node} (h : F.Gets K p r l) (he : (F.facts K).cfg_edge.Has p q)
    (hr : F.Lv K r q) : F.Gets K q r l := by
  obtain ⟨r', h', h⟩ := h
  refine ⟨r', h', .forward h he ?_ fun h => (no_backward h).elim⟩
  rcases h' with rfl | h'
  · exact hr
  · exact (universal_edge H he h').2

theorem scope_step {p q : Nat} {r : Region} {l : Node} (h : F.Gets K p r l) (hs : F.Scope K p l)
    (hk : ¬ (F.facts K).loan_killed_at.Has l p) (he : (F.facts K).cfg_edge.Has p q) (hr : F.Lv K r q) :
    F.Scope K q l := by
  have live : VP.Alpha.Live (F.facts K) F.directions l q := by
    obtain ⟨r', h', h⟩ := gets_step H h he hr
    refine ⟨r', h, ?_⟩
    rcases h' with rfl | h'
    · exact hr
    · exact (universal_edge H he h').2
  exact .inl (hs.elim (.step · hk he live) fun ⟨_, hi⟩ => .issue hi hk he live)

/-- Relations are only kept for lifetimes along which loans move both ways: `VP/Alpha.lean` asks where the loans
of `a` were before the step. -/
theorem le_step {p q : Nat} {a b : Region} (h : F.Le K p a b) (he : (F.facts K).cfg_edge.Has p q) (ha : F.Lv K a q)
    (hb : F.Lv K b q) (both : F.Both a) : F.Le K q a b := by
  refine ⟨h.1.imp_right fun h => .step h he ha hb, fun l ⟨r, hr, hl⟩ => ?_⟩
  by_cases hu : r < F.sig.lifetimes
  · exact ⟨r, .inr hu, hl⟩
  obtain rfl := hr.resolve_right hu
  exact gets_step H (h.2 l ⟨r, .inl rfl, .backward hl he ha (both.resolve_right hu)
    fun h => hu ((has_universal H).1 h)⟩) he hb

theorem edge_into {p : Nat} {n : Node} (he : (F.facts K).cfg_edge.Has p (mid n)) : p = start n := by
  have he := (has_edge H).1 he
  simp only [Rows.cfgEdge, List.mem_flatMap, List.mem_cons, List.mem_map, Prod.exists, Prod.mk.injEq] at he
  obtain ⟨n', i, _, ⟨rfl, h⟩ | ⟨m, _, _, h⟩⟩ := he <;> simp only [start, mid] at h ⊢ <;> omega

theorem issued_mid {r : Region} {l : Node} {p : Nat} (h : (F.facts K).loan_issued_at.Has r l p) :
    p = mid l ∧ ∃ L, (F.program K).loan l = some L := by
  have h := (has_issued H).1 h
  simp only [Rows.loanIssuedAt, List.mem_map, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨n, L, hL, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, L, mem_loans.1 hL⟩

theorem killed_mid {l : Node} {p : Nat} (h : (F.facts K).loan_killed_at.Has l p) :
    ∃ n i L, p = mid n ∧ F.code[n]? = some i ∧ (F.program K).loan l = some L ∧
      i.kills.any (·.overlaps L.place) = true := by
  have h := (has_killed H).1 h
  simp only [Rows.loanKilledAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨n, i, hi, _, L, ⟨hL, hk⟩, rfl, rfl⟩ := h
  exact ⟨n, i, L, rfl, mem_nodes.1 hi, mem_loans.1 hL, hk⟩

end edges

/-! ## The laws -/

namespace Fn.Accepted
variable (H : F.Accepted K)
include H

theorem lv_of_live {x : Var} {r : Region} {p : Nat} (hx : F.Live K x p) (hr : r ∈ ((F.program K).ty x).regions) :
    F.Lv K r p :=
  .inr (.inl ⟨x, hx, has_regions H.ranges hr⟩)

/-- Loans move both ways along with a lifetime that is behind `&mut` in the type of a variable. -/
theorem both_of_mut {x : Var} {r : Region} (h : r ∈ ((F.program K).ty x).mutRegions) : F.Both r := by
  refine .inl fun hr => ?_
  have hr := (tab1_has (by decide) fun r hr => ?_).1 hr
  · simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_flatMap, not_exists, not_and] at hr
    cases ht : F.vars[x]? with
    | none => simp [Fn.program, ht, Ty.mutRegions] at h
    | some t =>
      simp only [Fn.program, ht, Option.getD_some] at h
      exact hr.2 t (List.mem_of_getElem? ht) h
  · refine H.ranges.region _ ?_
    simp only [Fn.regions, List.mem_append]
    exact .inl (.inl (.inr (List.mem_filter.1 hr).1))

/-- A relation between lifetimes of the signature follows from those that are declared. -/
theorem known {p : Nat} {u v : Region} (h : F.Le K p u v) (hu : u < F.sig.lifetimes) (hv : v < F.sig.lifetimes)
    {R : Region → Region → Prop} (refl : ∀ a, R a a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (base : ∀ {a b}, (a, b) ∈ F.sig.bounds → R a b) : R u v := by
  rcases h.1 with rfl | hs
  · exact refl _
  by_cases huv : u = v
  · subst huv; exact refl _
  have known : KnownPlaceholderSubset (F.facts K) u v := Classical.byContradiction fun hn =>
    H.declared u v p ⟨hs, (has_universal H.ranges).2 hu, (has_universal H.ranges).2 hv, hn, huv⟩
  have has : ∀ {a b}, (F.facts K).known_placeholder_subset.Has a b → R a b := fun h => by
    refine base ((tab2_has (by decide) fun ⟨a, b⟩ hab => ?_).1 h)
    have := H.closed
    simp only [Sig.closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall] at this
    have := this.2 a b hab
    exact ⟨universal_lt H.ranges this.1, universal_lt H.ranges this.2⟩
  clear h hs huv hv
  induction known with
  | base h => exact has h
  | step _ h ih => exact trans ih (has h)

variable {n : Node} {i : Instr} (hi : F.code[n]? = some i)
include hi

theorem edge_mid : (F.facts K).cfg_edge.Has (start n) (mid n) := by
  rw [has_edge H.ranges]
  simp only [Rows.cfgEdge, List.mem_flatMap, Prod.exists]
  exact ⟨n, i, mem_nodes.2 hi, .head _⟩

theorem edge_succ {m : Node} (hm : m ∈ i.succs) : (F.facts K).cfg_edge.Has (mid n) (start m) := by
  rw [has_edge H.ranges]
  simp only [Rows.cfgEdge, List.mem_flatMap, Prod.exists]
  exact ⟨n, i, mem_nodes.2 hi, .tail _ (List.mem_map.2 ⟨m, hm, rfl⟩)⟩

theorem universal_mid {u : Region} (hu : u < F.sig.lifetimes) : F.Lv K u (mid n) :=
  (universal_edge H.ranges (H.edge_mid hi) hu).2

theorem universal_start {u : Region} (hu : u < F.sig.lifetimes) : F.Lv K u (start n) :=
  (universal_edge H.ranges (H.edge_mid hi) hu).1

theorem universal_succ {m : Node} (hm : m ∈ i.succs) {u : Region} (hu : u < F.sig.lifetimes) :
    F.Lv K u (start m) :=
  (universal_edge H.ranges (H.edge_succ hi hm) hu).2

/-- The variable of a place that is used is live, unless this place is plain. -/
theorem used {p : Place} (hp : p ∈ i.places) :
    F.Live K p.var (mid n) ∨ p.plain (F.program K) F.sig.lifetimes = true := by
  cases h : p.plain (F.program K) F.sig.lifetimes with
  | true => exact .inr rfl
  | false =>
    exact .inl (.base ((has_var H.ranges fun _ _ h => .inl (Instr.uses_of_needs h)).2
      ⟨n, i, hi, List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [h]⟩, rfl⟩, rfl⟩))

theorem live_start {x : Var} (hx : F.Live K x (mid n)) : F.Live K x (start n) := by
  refine .step hx (H.edge_mid hi) fun h => ?_
  have ⟨_, _, _, _, h⟩ := (has_var H.ranges fun _ _ h => .inr (.inl h)).1 h
  simp only [start, mid] at h; omega

theorem live_succ {x : Var} {m : Node} (hm : m ∈ i.succs) (hx : F.Live K x (start m)) (hd : x ∉ i.defs) :
    F.Live K x (mid n) := by
  refine .step hx (H.edge_succ hi hm) fun h => ?_
  have ⟨n', i', hi', hx', h⟩ := (has_var H.ranges fun _ _ h => .inr (.inl h)).1 h
  obtain rfl : n = n' := by simp only [mid] at h; omega
  cases hi.symm.trans hi'
  exact hd hx'

theorem le_mid {a b : Region} (h : F.Le K (start n) a b) (ha : F.Lv K a (mid n)) (hb : F.Lv K b (mid n))
    (both : F.Both a) : F.Le K (mid n) a b :=
  le_step H.ranges h (H.edge_mid hi) ha hb both

theorem le_succ {m : Node} (hm : m ∈ i.succs) {a b : Region} (h : F.Le K (mid n) a b)
    (ha : F.Lv K a (start m)) (hb : F.Lv K b (start m)) (both : F.Both a) : F.Le K (start m) a b :=
  le_step H.ranges h (H.edge_succ hi hm) ha hb both

theorem le_base {a b : Region} (h : (a, b) ∈ i.subsets (F.program K)) : F.Le K (mid n) a b := by
  have : SubsetBase (F.facts K) a b (mid n) := by
    refine .inl ((has_subset H.ranges).2 ?_)
    simp only [Rows.subsetBase, List.mem_flatMap, List.mem_map, Prod.exists]
    exact ⟨n, i, mem_nodes.2 hi, a, b, h, rfl⟩
  refine ⟨.inr (.base this), fun l ⟨r, hr, hl⟩ => ?_⟩
  rcases hr with rfl | hr
  · exact ⟨b, .inl rfl, .subset hl this⟩
  · exact ⟨r, .inr hr, hl⟩

theorem in_mid {r : Region} {l : Node} (h : F.In K (start n) r l) (hr : F.Lv K r (mid n)) : F.In K (mid n) r l := by
  have hk : ¬ (F.facts K).loan_killed_at.Has l (start n) := fun hk => by
    obtain ⟨_, _, _, h, _⟩ := killed_mid H.ranges hk
    simp only [start, mid] at h; omega
  exact ⟨.step h.1 hk (H.edge_mid hi) hr, gets_step H.ranges h.2.1 (H.edge_mid hi) hr,
    scope_step H.ranges h.2.1 h.2.2 hk (H.edge_mid hi) hr⟩

theorem in_succ {m : Node} (hm : m ∈ i.succs) {r : Region} {l : Node} {L : Loan} (h : F.In K (mid n) r l)
    (hr : F.Lv K r (start m)) (hl : (F.program K).loan l = some L)
    (hk : i.kills.any (·.overlaps L.place) = false) : F.In K (start m) r l := by
  have hk : ¬ (F.facts K).loan_killed_at.Has l (mid n) := fun hk' => by
    obtain ⟨n', i', L', hn, hi', hl', hk'⟩ := killed_mid H.ranges hk'
    obtain rfl : n = n' := by simp only [mid] at hn; omega
    cases hi.symm.trans hi'
    cases hl.symm.trans hl'
    rw [hk] at hk'; cases hk'
  exact ⟨.step h.1 hk (H.edge_succ hi hm) hr, gets_step H.ranges h.2.1 (H.edge_succ hi hm) hr,
    scope_step H.ranges h.2.1 h.2.2 hk (H.edge_succ hi hm) hr⟩

omit hi in
theorem in_issued {L : Loan} (h : (F.program K).loan n = some L) : F.In K (mid n) L.region n := by
  suffices hi : (F.facts K).loan_issued_at.Has L.region n (mid n) from
    ⟨.base hi, ⟨_, .inl rfl, .issue hi⟩, .inr ⟨_, hi⟩⟩
  refine (has_issued H.ranges).2 ?_
  simp only [Rows.loanIssuedAt, List.mem_map, Prod.exists, Prod.mk.injEq]
  exact ⟨n, L, mem_loans.2 h, rfl, rfl, rfl⟩

/-- An invalidation is an error if both rule sets say that the loan is in use. -/
theorem no_error {r : Region} {l : Node} {L : Loan} (h : OriginContainsLoanOnEntry (F.facts K) r l (start n))
    (hr : F.Lv K r (start n)) (scope : VP.Alpha.InScope (F.facts K) F.directions l (start n))
    (hl : (F.program K).loan l = some L) : i.invalidates (F.program K) L = false := by
  refine Bool.eq_false_iff.2 fun hL => ?_
  have inv : (F.facts K).loan_invalidated_at.Has (start n) l := by
    refine (has_invalidated H.ranges).2 ?_
    simp only [Rows.loanInvalidatedAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
      Prod.mk.injEq]
    exact ⟨n, i, mem_nodes.2 hi, l, L, ⟨mem_loans.2 hl, hL⟩, rfl, rfl⟩
  exact H.legal l (start n) ⟨⟨inv, r, h, hr⟩, inv, scope⟩

/-- No instruction invalidates a loan in a live lifetime. -/
theorem not_invalidated {r : Region} {l : Node} {L : Loan} (h : F.In K (start n) r l) (hr : F.Lv K r (start n))
    (hl : (F.program K).loan l = some L) : i.invalidates (F.program K) L = false := by
  refine H.no_error hi h.1 hr (h.2.2.resolve_right fun ⟨r', h'⟩ => ?_) hl
  have := (issued_mid H.ranges h').1
  simp only [start, mid] at this; omega

/-- An instruction that borrows nothing, such as a call or the end of the function, invalidates none of the loans that
are in any lifetime at its middle point: they were in a live one at its start. -/
theorem not_invalidated_mid (hn : (F.program K).loan n = none) {r : Region} {l : Node} {L : Loan}
    (h : F.In K (mid n) r l) (hl : (F.program K).loan l = some L) : i.invalidates (F.program K) L = false := by
  have issued : ∀ {r}, ¬ (F.facts K).loan_issued_at.Has r l (mid n) := fun h => by
    obtain ⟨hl, L, hL⟩ := issued_mid H.ranges h
    obtain rfl : n = l := by simp only [mid] at hl; omega
    rw [hn] at hL; cases hL
  have before : ∃ r, OriginContainsLoanOnEntry (F.facts K) r l (start n) ∧ F.Lv K r (mid n) := by
    have h₀ := h.1
    clear h hl
    generalize hp : mid n = p at h₀
    induction h₀ with
    | base h => subst hp; exact (issued h).elim
    | subset _ _ ih => exact ih issued hp
    | step h _ he hr =>
      subst hp
      obtain rfl := edge_into H.ranges he
      exact ⟨_, h, hr⟩
  have scope : VP.Alpha.InScope (F.facts K) F.directions l (start n) := by
    have h := h.2.2.resolve_right fun ⟨_, h⟩ => issued h
    generalize hp : mid n = p at h
    cases h with
    | issue h _ he _ =>
      subst hp
      obtain rfl := edge_into H.ranges he
      have := (issued_mid H.ranges h).1
      simp only [start, mid] at this; omega
    | step h _ he _ =>
      subst hp
      obtain rfl := edge_into H.ranges he
      exact h
  obtain ⟨r, h, hr⟩ := before
  refine H.no_error hi h ?_ scope hl
  rcases hr with ⟨_, _, h⟩ | ⟨x, hx, h⟩ | ⟨hu, _⟩
  · exact (no_drops h).elim
  · exact .inr (.inl ⟨x, H.live_start hi hx, h⟩)
  · exact H.universal_start hi ((has_universal H.ranges).1 hu)

end Fn.Accepted
end Safety
