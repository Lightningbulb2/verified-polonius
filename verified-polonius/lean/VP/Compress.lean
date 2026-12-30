/-
# Why slots are sound

The solver works on slots, not origins. This file relates the two, with no code involved: if the
origins present at each point have different slots, and origins are present wherever they are live
or about to be, then the solver's relation on slots is the relation of the rules on origins
(`subset_iff` and `contains_iff`, at the end).

There are two things to worry about.

*A slot serves different origins at different points.* Can the solver take a fact about one of them
for a fact about another? No. It carries an entry over an edge `p -> q` only if the slots involved
are live at `q`, and whatever is live at `q` is present at `p` already. So a slot in use never
changes hands along an edge (`Seating.same_origin`), and every entry is a fact about the origins
that hold the slots at that point (`table_sound`).

*An origin that is not present at `p` has no slot there*, yet a derivation may go through it:
`a ⊆ t` and `t ⊆ b` give `a ⊆ b` even if `t` is dead. Does the solver miss `a ⊆ b`? No. An origin
that is not present at `p` is live neither at `p` nor at a successor of `p`, so no rule brings a
fact about it into `p` or takes one out. It matters at `p` only through the present origins to
which the facts at `p` lead from it, and the initial rows already contain what follows from those
facts (`Init`). So a row that should have `t` has these origins instead: it *covers* `t`
(`Covers`), and the rules preserve that (`Covers.subset`, `covers_of_containsIn`).

The hypotheses `Seating` and `Starts` are established in `Slots.lean` and `Init.lean`. Why it is
enough to look at the origins of a set `K` is explained in `Theory.lean`.
-/
import VP.Solve
import VP.Theory

namespace VP.Compress
open VP.Spec VP.Theory

variable (f : Facts) (K : Nat → Prop)

/-- `a` reaches `b` along `subset_base` edges at `p`, staying in `K`: what follows at `p` from the
facts at `p` alone. -/
inductive Here (p a : Nat) : Nat → Prop
  | refl : Here p a a
  | step {b c} : Here p a b → K c → SubsetBase f b c p → Here p a c

/-- `pres o p`: origin `o` has a seat at point `p`, in slot `slot o < k`. Origins need one where
they are live, and at the points just before (`next`), from where rules 3 and 6 carry facts. -/
structure Seating (pres : Nat → Nat → Prop) (slot : Nat → Nat) (k : Nat) : Prop where
  mem : ∀ o p, pres o p → K o
  live : ∀ o p, K o → OriginLiveOnEntry f o p → pres o p
  next : ∀ o p q, K o → f.cfg_edge.Has p q → OriginLiveOnEntry f o q → pres o p
  inj : ∀ o o' p, pres o p → pres o' p → slot o = slot o' → o = o'
  lt : ∀ o p, pres o p → slot o < k

/-- The rows at `p` before anything flows in from other points: row `slot a` for a present origin
`a`, and row `k + i` for the loan `loan i`, `i < nl`. -/
inductive Init (pres : Nat → Nat → Prop) (slot : Nat → Nat) (k : Nat) (loan : Nat → Nat)
    (nl : Nat) : Nat → Nat → Nat → Prop
  | origin {a b p} : pres a p → pres b p → Here f K p a b →
      Init pres slot k loan nl (slot a) (slot b) p
  | loan {i o b p} : i < nl → K o → f.loan_issued_at.Has o (loan i) p → pres b p → Here f K p o b →
      Init pres slot k loan nl (k + i) (slot b) p

/-- `L b q`: the origin of `K` in slot `b` is live at `q`. -/
def SlotLive (slot : Nat → Nat) (b q : Nat) : Prop :=
  ∃ o, K o ∧ OriginLiveOnEntry f o q ∧ slot o = b

/-- May row `a` flow from `p` to `q`? -/
def Keep (slot : Nat → Nat) (k : Nat) (loan : Nat → Nat) (a p q : Nat) : Prop :=
  (a < k → SlotLive f K slot a q) ∧ ∀ i, a = k + i → ¬ f.loan_killed_at.Has (loan i) p

variable {f K} {pres : Nat → Nat → Prop} {slot : Nat → Nat} {k : Nat} {loan : Nat → Nat} {nl : Nat}
  {init : Nat → Nat → Nat → Prop}

/-- The solver may be given fewer initial rows than `Init`: that an origin contains itself need
not be said. -/
structure Starts (f : Facts) (K : Nat → Prop) (pres : Nat → Nat → Prop) (slot : Nat → Nat) (k : Nat)
    (loan : Nat → Nat) (nl : Nat) (init : Nat → Nat → Nat → Prop) : Prop where
  sound : ∀ a b p, init a b p → Init f K pres slot k loan nl a b p
  complete : ∀ a b p, Init f K pres slot k loan nl a b p → init a b p ∨ a = b

/-! ## Preliminaries -/

variable (f K slot k loan init) in
/-- The table that the solver computes from the rows `init`: row `r` has column `c` at `p`. -/
abbrev Table : Nat → Nat → Nat → Prop :=
  Flow init f.cfg_edge.Has (Keep f K slot k loan) (SlotLive f K slot)

/-- `R`, or equal. The table need not say that an origin is a subset of itself, and no error
depends on whether it is (`Sanity.lean`, part 1). -/
def OrEq (R : Nat → Nat → Nat → Prop) (a b p : Nat) : Prop := a = b ∨ R a b p

/-- If `R` is transitive at each point, so is `OrEq R`. -/
theorem OrEq.trans {R : Nat → Nat → Nat → Prop} (hR : ∀ {a b c p}, R a b p → R b c p → R a c p)
    {a b c p : Nat} : OrEq R a b p → OrEq R b c p → OrEq R a c p
  | .inl rfl, h => h
  | .inr h, .inl rfl => .inr h
  | .inr h₁, .inr h₂ => .inr (hR h₁ h₂)

/-- The row of an origin is not the row of a loan. -/
theorem Seating.not_loan (hs : Seating f K pres slot k) {o p : Nat} (ho : pres o p) (i : Nat) :
    slot o ≠ k + i := by
  have := hs.lt o p ho
  omega

/-- An origin that is live at `q` is present at both ends of an edge `p -> q`. -/
theorem Seating.both_ends (hs : Seating f K pres slot k) {o p q : Nat} (ho : K o)
    (he : f.cfg_edge.Has p q) (hl : OriginLiveOnEntry f o q) : pres o p ∧ pres o q :=
  ⟨hs.next o p q ho he hl, hs.live o q ho hl⟩

/-! ## Soundness: every entry of the table is a fact about origins -/

/-- Steps at `p` are rules 1 and 2. -/
theorem Here.subset {p a b : Nat} (h : Here f K p a b) : OrEq (Subset f) a b p := by
  induction h with
  | refl => exact .inl rfl
  | step _ _ h ih => exact ih.trans .trans (.inr (.base h))

/-- Rule 5, also for `a = b`. -/
theorem contains_of_orEq {a b l p : Nat} (h : OriginContainsLoanOnEntry f a l p) :
    OrEq (Subset f) a b p → OriginContainsLoanOnEntry f b l p
  | .inl rfl => h
  | .inr hab => .subset h hab

/-- A slot in use never changes hands along an edge `p -> q`: if the slot of `o` is live at `q` and
`o` is present at one end, then it is `o` itself that is live at `q`, and it is present at both. -/
theorem Seating.same_origin (hs : Seating f K pres slot k) {o p q : Nat} (he : f.cfg_edge.Has p q)
    (hl : SlotLive f K slot (slot o) q) (ho : pres o p ∨ pres o q) :
    OriginLiveOnEntry f o q ∧ pres o p ∧ pres o q := by
  obtain ⟨o', hK, hl, e⟩ := hl
  have ⟨hp, hq⟩ := hs.both_ends hK he hl
  obtain rfl : o' = o := ho.elim (hs.inj _ _ _ hp · e) (hs.inj _ _ _ hq · e)
  exact ⟨hl, hp, hq⟩

/-- What an entry of the table means. The column is the slot of an origin `b` present at `p`. If
the row is the slot of an origin `a` present at `p`, then `a` equals `b` or is a subset of `b` at
`p`. If it is the row of a loan, then `b` contains the loan at `p`. -/
theorem table_sound (hs : Seating f K pres slot k) (hi : Starts f K pres slot k loan nl init)
    {r c p : Nat} (h : Table f K slot k loan init r c p) :
    ∃ b, pres b p ∧ slot b = c ∧
      (∀ a, pres a p → slot a = r → OrEq (Subset f) a b p) ∧
      ∀ i, r = k + i → OriginContainsLoanOnEntry f b (loan i) p := by
  induction h with
  | init h =>
    cases hi.sound _ _ _ h with
    | origin ha hb hab =>
      refine ⟨_, hb, rfl, fun a' ha' e => ?_, fun i e => absurd e (hs.not_loan ha i)⟩
      obtain rfl := hs.inj _ _ _ ha' ha e
      exact hab.subset
    | loan _ _ hl hb hob =>
      refine ⟨_, hb, rfl, fun a ha e => absurd e (hs.not_loan ha _), fun j e => ?_⟩
      obtain rfl := Nat.add_left_cancel e
      exact contains_of_orEq (.base hl) hob.subset
  | trans _ _ ih₁ ih₂ =>
    -- the column of the first entry and the row of the second belong to the same `b`: rule 2 or 5
    obtain ⟨b, hb, rfl, hab, hlb⟩ := ih₁
    obtain ⟨c, hc, rfl, hbc, _⟩ := ih₂
    have hbc := hbc b hb rfl
    exact ⟨c, hc, rfl, fun a ha e => (hab a ha e).trans .trans hbc,
      fun i e => contains_of_orEq (hlb i e) hbc⟩
  | step _ he hk hl ih =>
    -- row and column belong to the same origins as before the edge: rule 3 or 6
    obtain ⟨b, hb, rfl, hab, hlb⟩ := ih
    have ⟨hbl, _, hbq⟩ := hs.same_origin he hl (.inl hb)
    refine ⟨b, hbq, rfl, ?_, fun i e => .step (hlb i e) (hk.2 i e) he hbl⟩
    rintro a ha rfl
    have ⟨hal, hap, _⟩ := hs.same_origin he (hk.1 (hs.lt _ _ ha)) (.inr ha)
    exact (hab a hap rfl).imp_right (.step · he hal hbl)

/-! ## Completeness: every fact about present origins is in the table -/

variable (f K pres slot k loan init) in
/-- Row `r` *covers* origin `x` at `p`, present or not: it has every present origin to which `x`
leads by the facts at `p` alone. -/
def Covers (r x p : Nat) : Prop :=
  ∀ y, pres y p → Here f K p x y → OrEq (Table f K slot k loan init) r (slot y) p

/-- The table contains the rows of `Init`. -/
theorem Starts.table (hi : Starts f K pres slot k loan nl init) {r c p : Nat}
    (h : Init f K pres slot k loan nl r c p) : OrEq (Table f K slot k loan init) r c p :=
  (hi.complete _ _ _ h).symm.imp_right .init

/-- A row covers a present origin iff it has it. -/
theorem covers_iff (hi : Starts f K pres slot k loan nl init) {r x p : Nat} (hx : pres x p) :
    Covers f K pres slot k loan init r x p ↔ OrEq (Table f K slot k loan init) r (slot x) p :=
  ⟨fun h => h x hx .refl, fun h _ hy hxy => h.trans .trans (hi.table (.origin hx hy hxy))⟩

/-- A step at `p`, then more of them. -/
theorem Here.head {p a b c : Nat} (hb : K b) (hab : SubsetBase f a b p)
    (h : Here f K p b c) : Here f K p a c := by
  induction h with
  | refl => exact .step .refl hb hab
  | step _ hc h ih => exact .step ih hc h

/-- Both origins of a `SubsetIn` fact are in `K`. -/
theorem mem_of_subsetIn {a b p : Nat} (h : SubsetIn f K a b p) : K a ∧ K b := by
  induction h with
  | base ha hb _ => exact ⟨ha, hb⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | step _ _ _ _ ih => exact ih

/-- The origin of a `ContainsIn` fact is in `K`. -/
theorem mem_of_containsIn {l o p : Nat} (h : ContainsIn f K l o p) : K o := by
  induction h with
  | base ho _ => exact ho
  | subset _ hab _ => exact (mem_of_subsetIn hab).2
  | step _ _ _ _ ih => exact ih

/-- Rules 1 to 3: if `a` is a subset of `b` at `p`, every row that covers `a` covers `b`. Neither
the two nor any origin in between need be present. -/
theorem Covers.subset (hs : Seating f K pres slot k) (hi : Starts f K pres slot k loan nl init)
    {a b p : Nat} (h : SubsetIn f K a b p) :
    ∀ {r}, Covers f K pres slot k loan init r a p → Covers f K pres slot k loan init r b p := by
  induction h with
  | base _ hb hab =>
    -- `a` leads wherever `b` leads
    exact fun hr y hy hby => hr y hy (hby.head hb hab)
  | trans _ _ ih₁ ih₂ => exact fun hr => ih₂ (ih₁ hr)
  | @step a b p q h he hal hbl ih =>
    intro r hr
    -- `a` and `b` are live at `q`, so they are present at both ends of the edge
    have ⟨ha, hb⟩ := mem_of_subsetIn h
    have ⟨hap, haq⟩ := hs.both_ends ha he hal
    have ⟨hbp, hbq⟩ := hs.both_ends hb he hbl
    -- the row of `a` has `a`, so it has `b` at `p`, by the induction hypothesis
    have hab : OrEq (Table f K slot k loan init) (slot a) (slot b) p :=
      (covers_iff hi hbp).1 (ih ((covers_iff hi hap).2 (.inl rfl)))
    -- the solver carries this entry over to `q`
    have hk : Keep f K slot k loan (slot a) p q :=
      ⟨fun _ => ⟨a, ha, hal, rfl⟩, fun i e => absurd e (hs.not_loan hap i)⟩
    have hab : OrEq (Table f K slot k loan init) (slot a) (slot b) q :=
      hab.imp_right (.step · he hk ⟨b, hb, hbl, rfl⟩)
    -- so a row that has `a` at `q` has `b` as well
    exact (covers_iff hi hbq).2 (((covers_iff hi haq).1 hr).trans .trans hab)

/-- Rules 4 to 6: the row of a loan covers every origin that contains the loan. -/
theorem covers_of_containsIn (hs : Seating f K pres slot k)
    (hi : Starts f K pres slot k loan nl init) {i x p : Nat} (hlt : i < nl)
    (h : ContainsIn f K (loan i) x p) : Covers f K pres slot k loan init (k + i) x p := by
  induction h with
  | base ho hl => exact fun y hy hoy => hi.table (.loan hlt ho hl hy hoy)
  | subset _ hab ih => exact ih.subset hs hi hab
  | @step o p q h hkill he hol ih =>
    -- `o` is live at `q`, so it is present at both ends of the edge
    have ho := mem_of_containsIn h
    have ⟨hop, hoq⟩ := hs.both_ends ho he hol
    -- the row has it at `p`, and the solver carries this entry over to `q`
    have hk : Keep f K slot k loan (k + i) p q :=
      ⟨fun h => absurd h (by omega), fun _ e => Nat.add_left_cancel e ▸ hkill⟩
    exact (covers_iff hi hoq).2
      (((covers_iff hi hop).1 ih).imp_right (.step · he hk ⟨o, ho, hol, rfl⟩))

/-! ## Contracts -/

/-- For different origins `a` and `b` present at `p`: the solver relates their slots iff the rules
relate `a` and `b`. -/
theorem subset_iff (hK : Convex f K) (hs : Seating f K pres slot k)
    (hi : Starts f K pres slot k loan nl init) {a b p : Nat} (ha : pres a p) (hb : pres b p)
    (hne : a ≠ b) :
    Flow init f.cfg_edge.Has (Keep f K slot k loan) (SlotLive f K slot) (slot a) (slot b) p ↔
      Subset f a b p := by
  constructor
  · intro h
    obtain ⟨b', hb', e, hab, _⟩ := table_sound hs hi h
    obtain rfl := hs.inj _ _ _ hb' hb e
    exact (hab a ha rfl).resolve_left hne
  · intro h
    have h : SubsetIn f K a b p := (subsetIn_iff f hK (hs.mem _ _ ha) (hs.mem _ _ hb)).2 h
    -- the row of `a` has `a`, so it has `b`
    have h := (covers_iff hi hb).1 (.subset hs hi h ((covers_iff hi ha).2 (.inl rfl)))
    exact h.resolve_left fun e => hne (hs.inj _ _ _ ha hb e)

/-- For an origin `b` present at `p`: the solver puts its slot in the row of a loan iff `b`
contains the loan. -/
theorem contains_iff {i : Nat} (hl : i < nl)
    (hK : ∀ a c, LoanReach f (loan i) a → K c → StaticReach f a c → K a)
    (hs : Seating f K pres slot k) (hi : Starts f K pres slot k loan nl init) {b p : Nat}
    (hb : pres b p) :
    Flow init f.cfg_edge.Has (Keep f K slot k loan) (SlotLive f K slot) (k + i) (slot b) p ↔
      OriginContainsLoanOnEntry f b (loan i) p := by
  constructor
  · intro h
    obtain ⟨b', hb', e, _, hlb⟩ := table_sound hs hi h
    obtain rfl := hs.inj _ _ _ hb' hb e
    exact hlb i rfl
  · intro h
    have h : ContainsIn f K (loan i) b p := (containsIn_iff f hK (hs.mem _ _ hb)).2 h
    have h := (covers_iff hi hb).1 (covers_of_containsIn hs hi hl h)
    exact h.resolve_left fun e => hs.not_loan hb i e.symm

end VP.Compress
