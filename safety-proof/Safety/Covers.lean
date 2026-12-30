/-
# The facts that rustc really made

`covers` compares rustc's facts for a function with those of `Safety/Facts.lean`. rustc's may have more rows in the tables
that lead to errors, and fewer in those that prevent errors. Then rustc's facts have an error whenever the others have one
(`Covers.both`, `Covers.undeclared`). So if the borrow checker finds no error with rustc's facts, the theorem applies.
-/
import Safety.Split
import Safety.Generic
import Std.Data.HashSet

namespace Safety
open VP VP.Spec

/-- `R` has an error wherever `S` has one. `loan` gives for a loan of `S` its number in `R`, and `σ` does the same for a
lifetime. -/
structure Covers (R S : VP.Facts) (dR dS : VP.Directions) (loan : Nat → Nat) (σ : Region → Region) : Prop where
  edge : ∀ {p q}, S.cfg_edge.Has p q → R.cfg_edge.Has p q
  issued : ∀ {a l p}, S.loan_issued_at.Has a l p → R.loan_issued_at.Has (σ a) (loan l) p
  killed : ∀ {a l q p}, S.loan_issued_at.Has a l q → R.loan_killed_at.Has (loan l) p → S.loan_killed_at.Has l p
  invalidated : ∀ {p l}, S.loan_invalidated_at.Has p l → R.loan_invalidated_at.Has p (loan l)
  subset : ∀ {a b p}, SubsetBase S a b p → Link R p (σ a) (σ b)
  used : ∀ {x p}, S.var_used_at.Has x p → R.var_used_at.Has x p
  defined : ∀ {x p}, R.var_defined_at.Has x p → S.var_defined_at.Has x p
  type : ∀ {x a}, S.use_of_var_derefs_origin.Has x a →
    R.use_of_var_derefs_origin.Has x (σ a) ∨ R.universal_region.Has (σ a)
  signature : ∀ {a}, S.universal_region.Has a ↔ R.universal_region.Has (σ a)
  forward : ∀ {a x}, S.use_of_var_derefs_origin.Has x a → dR.forward_only.Has (σ a) →
    S.universal_region.Has a ∨ dS.forward_only.Has a
  backward : ∀ {a x}, S.use_of_var_derefs_origin.Has x a → dR.backward_only.Has (σ a) →
    S.universal_region.Has a ∨ dS.backward_only.Has a

namespace Covers
variable {R S : VP.Facts} {dR dS : VP.Directions} {loan : Nat → Nat} {σ : Region → Region}
  (C : Covers R S dR dS loan σ)

theorem issued_of_contains {a l p : Nat} (h : OriginContainsLoanOnEntry S a l p) : ∃ b q, S.loan_issued_at.Has b l q := by
  induction h with
  | base h => exact ⟨_, _, h⟩
  | subset _ _ ih | step _ _ _ _ ih => exact ih

theorem issued_of_scope {l p : Nat} (h : Alpha.InScope S dS l p) : ∃ b q, S.loan_issued_at.Has b l q := by
  induction h with
  | issue h => exact ⟨_, _, h⟩
  | step _ _ _ _ ih => exact ih

include C

theorem var_live {x p : Nat} (h : VarLiveOnEntry S x p) : VarLiveOnEntry R x p := by
  induction h with
  | base h => exact .base (C.used h)
  | step _ h hd ih => exact .step ih (C.edge h) fun h => hd (C.defined h)

theorem node {p : Nat} (h : CfgNode S p) : CfgNode R p := h.imp fun _ => Or.imp C.edge C.edge

variable (noDrops : ∀ x a, ¬ S.drop_of_var_derefs_origin.Has x a)
include noDrops

theorem live {a p : Nat} (hp : CfgNode S p) (h : OriginLiveOnEntry S a p) : OriginLiveOnEntry R (σ a) p := by
  rcases h with ⟨x, _, h⟩ | ⟨x, hx, h⟩ | ⟨h, _⟩
  · exact (noDrops _ _ h).elim
  · exact (C.type h).elim (fun h => .inr (.inl ⟨x, C.var_live hx, h⟩)) fun h => .inr (.inr ⟨h, C.node hp⟩)
  · exact .inr (.inr ⟨C.signature.1 h, C.node hp⟩)

omit C in
/-- A lifetime that is live is in the type of a variable, or in the signature. -/
theorem typed {a p : Nat} (h : OriginLiveOnEntry S a p) :
    S.universal_region.Has a ∨ ∃ x, S.use_of_var_derefs_origin.Has x a := by
  rcases h with ⟨x, _, h⟩ | ⟨x, _, h⟩ | ⟨h, _⟩
  · exact (noDrops _ _ h).elim
  · exact .inr ⟨x, h⟩
  · exact .inl h

theorem subset_step {a b p : Nat} (h : Subset S a b p) : σ a = σ b ∨ Subset R (σ a) (σ b) p := by
  induction h with
  | base h => exact (C.subset h).subset
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁
    · rw [h₁]; exact ih₂
    · exact .inr (ih₂.elim (fun e => e ▸ h₁) (.trans h₁))
  | step _ he la lb ih =>
    have hp : CfgNode S _ := ⟨_, .inr he⟩
    exact ih.imp_right fun h => .step h (C.edge he) (C.live noDrops hp la) (C.live noDrops hp lb)

theorem contains {a l p : Nat} (h : OriginContainsLoanOnEntry S a l p) :
    OriginContainsLoanOnEntry R (σ a) (loan l) p := by
  induction h with
  | base h => exact .base (C.issued h)
  | subset _ hs ih => exact (C.subset_step noDrops hs).elim (fun e => e ▸ ih) (.subset ih)
  | step h hk he hl ih =>
    obtain ⟨_, _, hi⟩ := issued_of_contains h
    exact .step ih (fun h => hk (C.killed hi h)) (C.edge he) (C.live noDrops ⟨_, .inr he⟩ hl)

theorem reaches {a l p : Nat} (h : Alpha.Reaches S dS l a p) : Alpha.Reaches R dR (loan l) (σ a) p := by
  induction h with
  | issue h => exact .issue (C.issued h)
  | subset _ hs ih => exact (C.subset hs).reaches ih
  | forward _ he hl hd ih =>
    refine .forward ih (C.edge he) (C.live noDrops ⟨_, .inr he⟩ hl) fun h => C.signature.1 ?_
    rcases typed noDrops hl with hu | ⟨x, hx⟩
    · exact hu
    · exact (C.backward hx h).elim id hd
  | backward _ he hl hd hu ih =>
    refine .backward ih (C.edge he) (C.live noDrops ⟨_, .inr he⟩ hl) (fun h => ?_) fun h => hu (C.signature.2 h)
    rcases typed noDrops hl with hu' | ⟨x, hx⟩
    · exact hu hu'
    · exact (C.forward hx h).elim hu hd

theorem alpha_live {l p : Nat} (hp : CfgNode S p) (h : Alpha.Live S dS l p) : Alpha.Live R dR (loan l) p := by
  obtain ⟨a, h, hl⟩ := h
  exact ⟨σ a, C.reaches noDrops h, C.live noDrops hp hl⟩

theorem in_scope {l p : Nat} (h : Alpha.InScope S dS l p) : Alpha.InScope R dR (loan l) p := by
  induction h with
  | issue h hk he hl =>
    exact .issue (C.issued h) (fun h' => hk (C.killed h h')) (C.edge he) (C.alpha_live noDrops ⟨_, .inr he⟩ hl)
  | step h hk he hl ih =>
    obtain ⟨_, _, hi⟩ := issued_of_scope h
    exact .step ih (fun h => hk (C.killed hi h)) (C.edge he) (C.alpha_live noDrops ⟨_, .inr he⟩ hl)

/-- An error that both rule sets have in common. -/
theorem both (nodes : ∀ p l, S.loan_invalidated_at.Has p l → CfgNode S p) {l p : Nat} (h : Alpha.BothError S dS l p) :
    Alpha.BothError R dR (loan l) p := by
  obtain ⟨⟨hi, a, h, hl⟩, _, hs⟩ := h
  exact ⟨⟨C.invalidated hi, σ a, C.contains noDrops h, C.live noDrops (nodes _ _ hi) hl⟩, C.invalidated hi,
    C.in_scope noDrops hs⟩

end Covers

/-- A relation that is not declared. -/
theorem Covers.undeclared {R S : VP.Facts} {dR dS : VP.Directions} {loan : Nat → Nat} (C : Covers R S dR dS loan id)
    (declared : ∀ {a b}, R.known_placeholder_subset.Has a b → S.known_placeholder_subset.Has a b)
    (noDrops : ∀ x a, ¬ S.drop_of_var_derefs_origin.Has x a) {a b p : Nat} (h : SubsetError S a b p) :
    SubsetError R a b p := by
  obtain ⟨hs, ha, hb, hk, ne⟩ := h
  refine ⟨(C.subset_step noDrops hs).resolve_left ne, C.signature.1 ha, C.signature.1 hb, fun h => hk ?_, ne⟩
  clear hk hs ha hb ne
  induction h with
  | base h => exact .base (declared h)
  | step _ h ih => exact .step ih (declared h)

/-! ## The check -/

/-- The rows of a table. -/
def list1 (t : Rel1) : List Nat := (List.range t.rows).map fun i => u32At t.bytes (4 * i)
@[inherit_doc list1] def list2 (t : Rel2) : List (Nat × Nat) :=
  (List.range t.rows).map fun i => (u32At t.bytes (8 * i), u32At t.bytes (8 * i + 4))
@[inherit_doc list1] def list3 (t : Rel3) : List (Nat × Nat × Nat) :=
  (List.range t.rows).map fun i => (u32At t.bytes (12 * i), u32At t.bytes (12 * i + 4), u32At t.bytes (12 * i + 8))

theorem mem_list1 {t : Rel1} {x : Nat} : x ∈ list1 t ↔ t.Has x := by simp [list1, Rel1.Has]
theorem mem_list2 {t : Rel2} {x y : Nat} : (x, y) ∈ list2 t ↔ t.Has x y := by simp [list2, Rel2.Has]
theorem mem_list3 {t : Rel3} {x y z : Nat} : (x, y, z) ∈ list3 t ↔ t.Has x y z := by simp [list3, Rel3.Has]

/-- Everything in the first list is in the second one. -/
def within {α : Type} [BEq α] [Hashable α] (a b : List α) : Bool :=
  let set := Std.HashSet.ofList b
  a.all set.contains

theorem within_sound {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {a b : List α}
    (h : within a b = true) {x : α} (hx : x ∈ a) : x ∈ b := by
  have := List.all_eq_true.1 h x hx
  simpa [Std.HashSet.contains_ofList] using this

/-- Everything that can be reached in up to `n` steps. -/
def closure (next : Region → List Region) : Nat → List Region → List Region
  | 0, seen => seen
  | n + 1, seen =>
    let new := (seen.flatMap next).eraseDups.filter fun a => !seen.contains a
    if new.isEmpty then seen else closure next n (new ++ seen)

theorem Link.push {R : VP.Facts} {p : Nat} {a b c : Region} (h : Link R p a b) (hc : SubsetBase R b c p) : Link R p a c := by
  induction h with
  | refl => exact .step hc (.refl _)
  | step h _ ih => exact .step h (ih hc)

theorem closure_sound {next : Region → List Region} {R : VP.Facts} {p : Nat}
    (hn : ∀ a, ∀ b ∈ next a, SubsetBase R a b p) {a : Region} (n : Nat) {seen : List Region}
    (hs : ∀ b ∈ seen, Link R p a b) : ∀ b ∈ closure next n seen, Link R p a b := by
  induction n generalizing seen with
  | zero => exact hs
  | succ n ih =>
    simp only [closure]
    split
    · exact hs
    · refine ih fun b hb => (List.mem_append.1 hb).elim (fun hb => ?_) (hs b)
      have hb := List.mem_eraseDups.1 (List.mem_filter.1 hb).1
      obtain ⟨c, hc, hb⟩ := List.mem_flatMap.1 hb
      exact (hs c hc).push (hn c b hb)

/-- For the loans of `S` their numbers in `R`, if `nodes` lists for those of `R` the ones in `S`. -/
def loanOf (nodes : Array Nat) (l : Nat) : Nat :=
  let table := nodes.zipIdx.foldl (fun t (l, i) => t.insert l i) (∅ : Std.HashMap Nat Nat)
  table[l]?.getD 0

/-- What `Covers` says. -/
def covers (R S : VP.Facts) (dR dS : VP.Directions) (nodes : Array Nat) : Bool :=
  let table := nodes.zipIdx.foldl (fun t (l, i) => t.insert l i) (∅ : Std.HashMap Nat Nat)
  let loan := fun l => table[l]?.getD 0
  let issued := list3 S.loan_issued_at
  let loans := Std.HashSet.ofList (issued.map fun (_, l, _) => l)
  let signature := list1 R.universal_region
  let rows := list3 R.subset_base
  let base := Std.HashSet.ofList rows
  let everywhere := Std.HashSet.ofList (list2 R.subset_everywhere)
  let holds := fun a b p => base.contains (a, b, p) || everywhere.contains (a, b) && decide (p < R.nPoints)
  let after := rows.foldl (fun t (a, b, p) => t.insert (a, p) (b :: t[(a, p)]?.getD [])) (∅ : Std.HashMap (Nat × Nat) (List Nat))
  let always := (list2 R.subset_everywhere).foldl (fun t (a, b) => t.insert a (b :: t[a]?.getD [])) (∅ : Std.HashMap Nat (List Nat))
  let next := fun p a => (after[(a, p)]?.getD [] ++ always[a]?.getD []).filter fun b => holds a b p
  let linked := fun a b p => a == b || holds a b p || (closure (next p) 20 [a]).contains b
  within (list2 S.cfg_edge) (list2 R.cfg_edge) &&
  within (issued.map fun (a, l, p) => (a, loan l, p)) (list3 R.loan_issued_at) &&
  issued.all (fun (_, l, _) => nodes[loan l]? == some l) &&
  within ((list2 R.loan_killed_at).filterMap fun (l, p) => (nodes[l]?.filter loans.contains).map (·, p)) (list2 S.loan_killed_at) &&
  within ((list2 S.loan_invalidated_at).map fun (p, l) => (p, loan l)) (list2 R.loan_invalidated_at) &&
  (list3 S.subset_base).all (fun (a, b, p) => linked a b p) &&
  (list2 S.subset_everywhere).all (fun (a, b) => (List.range S.nPoints).all fun p => linked a b p) &&
  within (list2 S.var_used_at) (list2 R.var_used_at) &&
  within (list2 R.var_defined_at) (list2 S.var_defined_at) &&
  within ((list2 S.use_of_var_derefs_origin).filter fun (_, a) => !signature.contains a) (list2 R.use_of_var_derefs_origin) &&
  within (list1 S.universal_region) signature && within signature (list1 S.universal_region) &&
  within (list2 R.known_placeholder_subset) (list2 S.known_placeholder_subset) &&
  within (list1 dR.forward_only) (signature ++ list1 dS.forward_only) &&
  within (list1 dR.backward_only) (signature ++ list1 dS.backward_only)

theorem covers_sound {R S : VP.Facts} {dR dS : VP.Directions} {nodes : Array Nat} (h : covers R S dR dS nodes = true) :
    Covers R S dR dS (loanOf nodes) id ∧
      ∀ {a b}, R.known_placeholder_subset.Has a b → S.known_placeholder_subset.Has a b := by
  simp only [covers, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨edge, issued⟩, named⟩, killed⟩, invalidated⟩, base⟩, everywhere⟩, used⟩, defined⟩, type⟩, sig₁⟩,
    sig₂⟩, declared⟩, forward⟩, backward⟩ := h
  have name : ∀ {a l p}, S.loan_issued_at.Has a l p → nodes[loanOf nodes l]? = some l := fun h => by
    have := List.all_eq_true.1 named _ (mem_list3.2 h)
    simpa [loanOf] using this
  have holds : ∀ {a b p : Nat}, ((Std.HashSet.ofList (list3 R.subset_base)).contains (a, b, p) ||
      (Std.HashSet.ofList (list2 R.subset_everywhere)).contains (a, b) && decide (p < R.nPoints)) = true →
      SubsetBase R a b p := by
    intro a b p h
    simp only [Std.HashSet.contains_ofList, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    exact h.imp mem_list3.1 fun h => ⟨mem_list2.1 h.1, h.2⟩
  have link : ∀ {a b p : Nat} {l : Nat → List Nat}, (a == b || ((Std.HashSet.ofList (list3 R.subset_base)).contains (a, b, p) ||
      (Std.HashSet.ofList (list2 R.subset_everywhere)).contains (a, b) && decide (p < R.nPoints)) ||
      (closure (fun a => (l a).filter fun b => (Std.HashSet.ofList (list3 R.subset_base)).contains (a, b, p) ||
        (Std.HashSet.ofList (list2 R.subset_everywhere)).contains (a, b) && decide (p < R.nPoints)) 20 [a]).contains b) = true →
      Link R p a b := by
    intro a b p l h
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | h) | h
    · exact .refl _
    · exact .step (holds h) (.refl _)
    · exact closure_sound (fun a b hb => holds (List.mem_filter.1 hb).2) 20 (by simp [Link.refl]) b h
  refine ⟨?_, fun h => mem_list2.1 (within_sound declared (mem_list2.2 h))⟩
  constructor
  case edge => exact fun h => mem_list2.1 (within_sound edge (mem_list2.2 h))
  case issued => exact fun h => mem_list3.1 (within_sound issued (List.mem_map.2 ⟨_, mem_list3.2 h, rfl⟩))
  case killed =>
    intro a l p q hi h
    have own : l ∈ (list3 S.loan_issued_at).map fun (_, l, _) => l := List.mem_map.2 ⟨_, mem_list3.2 hi, rfl⟩
    exact mem_list2.1 (within_sound killed (List.mem_filterMap.2 ⟨_, mem_list2.2 h, by
      simp only [name hi, Option.filter_some, Std.HashSet.contains_ofList, List.contains_iff_mem, own, if_true, Option.map_some]⟩))
  case invalidated => exact fun h => mem_list2.1 (within_sound invalidated (List.mem_map.2 ⟨_, mem_list2.2 h, rfl⟩))
  case subset =>
    rintro a b p (h | ⟨h, hp⟩)
    · exact link (List.all_eq_true.1 base _ (mem_list3.2 h))
    · exact link (List.all_eq_true.1 (List.all_eq_true.1 everywhere _ (mem_list2.2 h)) p (List.mem_range.2 hp))
  case used => exact fun h => mem_list2.1 (within_sound used (mem_list2.2 h))
  case defined => exact fun h => mem_list2.1 (within_sound defined (mem_list2.2 h))
  case type =>
    intro x a h
    by_cases ha : a ∈ list1 R.universal_region
    · exact .inr (mem_list1.1 ha)
    · exact .inl (mem_list2.1 (within_sound type (List.mem_filter.2 ⟨mem_list2.2 h, by simpa using ha⟩)))
  case signature =>
    exact fun {a} => ⟨fun h => mem_list1.1 (within_sound sig₁ (mem_list1.2 h)), fun h => mem_list1.1 (within_sound sig₂ (mem_list1.2 h))⟩
  case forward =>
    intro a _ _ h
    exact (List.mem_append.1 (within_sound forward (mem_list1.2 h))).imp
      (fun h => mem_list1.1 (within_sound sig₂ h)) mem_list1.1
  case backward =>
    intro a _ _ h
    exact (List.mem_append.1 (within_sound backward (mem_list1.2 h))).imp
      (fun h => mem_list1.1 (within_sound sig₂ h)) mem_list1.1

/-! ## One function -/

/-- What a function of a real program gives: `fn` is its translation into `Safety/Lang.lean`, with the lifetimes that
rustc uses, and the rest comes from rustc. -/
structure Real where
  fn : Fn
  /-- How many of the last lifetimes in its signature stand for type parameters, see `Safety/Generic.lean`. -/
  params : Nat
  /-- The signatures of the functions that it calls. -/
  sigs : List Sig
  /-- The own lifetimes of the parameters, see the end of `Safety/Facts.lean`. -/
  own : List (Region × Region)
  facts : VP.Facts
  directions : VP.Directions
  /-- For each loan the node of its borrow. -/
  nodes : Array Nat

/-- The function as it is written. -/
def Real.written (r : Real) : Fn := r.fn.map (declaredAs r.own)

/-- The function together with those that it calls. Of these only the signature is known. -/
def Real.context (r : Real) : Crate := r.written :: r.sigs.map fun sig => { sig, locals := [], code := [] }

/-- The signatures in it, by their numbers. -/
def Real.known (r : Real) (f : Nat) : Option Sig := r.context[f]?.map (·.sig)

/-- The function as one with black boxes. -/
def Real.generic (r : Real) : Generic := ⟨r.written, r.params⟩

/-- rustc's facts for the function cover those of `Safety/Facts.lean`. -/
def Real.covered (K : Crate) (r : Real) : Bool :=
  r.fn.splits K r.own && covers r.facts (r.fn.splitFacts K r.own) r.directions r.fn.directions r.nodes

/-- No error with rustc's facts, so none with those of `Safety/Facts.lean`. -/
theorem Real.accepted {K : Crate} {r : Real} (valid : r.written.valid K = true) (covered : r.covered K = true)
    (accepted : ∀ loan point, ¬ VP.Alpha.BothError r.facts r.directions loan point)
    (declared : ∀ a b point, ¬ SubsetError r.facts a b point) :
    (∀ loan point, ¬ VP.Alpha.BothError (r.written.facts K) r.written.directions loan point) ∧
      ∀ a b point, ¬ SubsetError (r.written.facts K) a b point := by
  simp only [Real.covered, Bool.and_eq_true] at covered
  obtain ⟨split, covered⟩ := covered
  obtain ⟨C, known⟩ := covers_sound covered
  have H : Ranges K r.fn := by
    simp only [Fn.splits, Bool.and_eq_true] at split
    exact Fn.inRange.ranges split.1
  have noDrops : ∀ x a, ¬ (r.fn.splitFacts K r.own).drop_of_var_derefs_origin.Has x a :=
    fun x a => no_drops (K := K) (F := r.fn) (x := x) (r := a)
  refine Fn.split_accepted split valid (fun l p h => accepted _ p (C.both noDrops (fun p l h => ?_) h))
    fun a b p h => declared a b p (C.undeclared known noDrops h)
  have h := (has_invalidated H).1 h
  simp only [Rows.loanInvalidatedAt, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
    Prod.mk.injEq] at h
  obtain ⟨n, i, hi, _, _, _, rfl, rfl⟩ := h
  refine ⟨mid n, .inl ((has_edge H).2 ?_)⟩
  simp only [Rows.cfgEdge, List.mem_flatMap, Prod.exists]
  exact ⟨n, i, hi, List.mem_cons_self⟩

end Safety
