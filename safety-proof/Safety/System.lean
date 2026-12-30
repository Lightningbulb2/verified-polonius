/-
# What the proof needs to know about a program

A `System` is a program without calls, together with what the borrow checker says about it at every point: which
variables and lifetimes are live, which loans are in a lifetime, and which lifetimes are related. `Laws P n` lists what
the proof of safety uses, for the instruction at node `n`: what holds at `start n` holds at `mid n`, and what holds there
holds at the start of every successor, as long as the lifetimes are live and the loan is not killed; and the instruction
does not access what is borrowed by a loan in a live lifetime.

A system also says what is `Sure` about enums at each point. This is not from the borrow checker, but from the check in
`Safety/Variants.lean`.

The files from here to `Safety/Step.lean` prove for every system that an instruction with these laws is safe.
`Safety/Levels.lean` makes systems from the functions of a program that have begun and not ended.
-/
import Safety.Types

namespace Safety

/-! ## What is sure about enums -/

/-- What is known at one point. -/
structure Sure where
  /-- These places end with a step into a variant of an enum, and the enum surely is in this variant if it has a value. -/
  known : Place → Prop
  /-- The variable has the number of the variant in which the enum in the place is. -/
  tagged : Var → Place → List Int → Prop
  /-- The variable has no storage. -/
  free : Var → Prop
  /-- The program does not get here. -/
  never : Prop

/-- `q` is a step into the variant number `j` of the enum in `p`. It has `n` variants. The way to this one begins with `j` times
`right`. Then comes `left`, except for the last one. -/
def InVariant (p : Place) (n j : Nat) (q : Place) : Prop := q.var = p.var ∧
  ((∃ i < j, q.path = .right :: (List.replicate i .right ++ p.path)) ∨
    j + 1 < n ∧ q.path = .left :: (List.replicate j .right ++ p.path))

namespace Sure

def nothing : Sure := ⟨fun _ => False, fun _ _ _ => False, fun _ => False, False⟩

/-- Something is known about what is in this place, so there must be no reference that could change it. -/
def fixed (k : Sure) (x : Var) (π : List Proj) : Prop :=
  (∃ σ ρ, k.known ⟨x, σ :: ρ⟩ ∧ π <:+ ρ) ∨
    ∃ t p vs j, k.tagged t p vs ∧ p.var = x ∧ j + 2 ≤ vs.length ∧ π <:+ List.replicate j .right ++ p.path

/-- `k'` says no more than `k`. -/
structure Less (k' k : Sure) : Prop where
  known : ∀ {q}, k'.known q → k.known q
  tagged : ∀ {t p vs}, k'.tagged t p vs → k.tagged t p vs

/-- The same for everything that can be sure. -/
structure Sub (k' k : Sure) : Prop extends Less k' k where
  free : ∀ {x}, k'.free x → k.free x
  never : k'.never → k.never

theorem Sub.refl (k : Sure) : k.Sub k := ⟨⟨id, id⟩, id, id⟩

theorem nothing_sub (k : Sure) : nothing.Sub k := ⟨⟨False.elim, False.elim⟩, False.elim, False.elim⟩

/-- The instruction is a `switch` on the number of a variant, and there is no variant for which the program goes on at `m`. -/
def Skips (k : Sure) (i : Instr) (m : Node) : Prop := ∃ o cs other t p vs, i = .switch o cs other ∧ o.places = [⟨t, []⟩] ∧
  k.tagged t p vs ∧ ∀ v ∈ vs, target cs other v ≠ m

/-- What is known after the instruction `i`, if the program goes on at `m`, follows from what was known before. -/
structure Leads (P : Program) (i : Instr) (m : Node) (k k' : Sure) : Prop where
  known : ∀ {q}, k'.known q → k.known q ∨
    (∃ p no, i = .test p m no ∧ m ≠ no ∧ q.var = p.var ∧ q.path <:+ p.path ∧ q.path.head? ≠ some .deref) ∨
    ∃ o cs other t p vs, i = .switch o cs other ∧ o.places = [⟨t, []⟩] ∧ k.tagged t p vs ∧
      ∀ j v, vs[j]? = some v → target cs other v = m → InVariant p vs.length j q
  tagged : ∀ {t p vs}, k'.tagged t p vs → (i = .goto m ∧ k.tagged t p vs) ∨
    i = .assign ⟨t, []⟩ (.tag p vs) m ∧ t ≠ p.var
  free : ∀ {x}, k'.free x → (k.free x ∧ ∀ m', i ≠ .storageLive x m') ∨ ∃ m', i = .storageDead x m'
  never : ¬ k'.never
  /-- If more is known now about what is in a place, then the instruction has read it. This would have been an error for a
  `&mut` that can still be used. -/
  fixed : ∀ {x π}, k'.fixed x π → k.fixed x π ∨ ∀ {l L}, P.loan l = some L → L.kind = .mut → L.place.var = x →
    L.place.path <:+ π → i.invalidates P L = true
  /-- Nothing is known about what was just borrowed with `&mut`, or got a new value. -/
  borrowed : ∀ {d r p m' π}, i = .assign d (.ref r .mut p) m' → k'.fixed p.var π → ¬ p.path <:+ π
  assigned : ∀ {d e m' π}, i = .assign d e m' → k'.fixed d.var π → ¬ d.path <:+ π
  returned : ∀ {d f ρ args next unwind π}, i = .call d f ρ args next unwind → ¬ k'.fixed d π

theorem fixed.prefix {k : Sure} {x : Var} {π ρ : List Proj} (h : k.fixed x π) (hρ : ρ <:+ π) : k.fixed x ρ :=
  h.imp (fun ⟨σ, μ, h, hμ⟩ => ⟨σ, μ, h, hρ.trans hμ⟩) fun ⟨t, p, vs, j, h, hx, hj, hμ⟩ => ⟨t, p, vs, j, h, hx, hj, hρ.trans hμ⟩

theorem fixed.less {k k' : Sure} (l : k'.Less k) {x : Var} {π : List Proj} (h : k'.fixed x π) : k.fixed x π :=
  h.imp (fun ⟨σ, μ, h, hμ⟩ => ⟨σ, μ, l.known h, hμ⟩) fun ⟨t, p, vs, j, h, h'⟩ => ⟨t, p, vs, j, l.tagged h, h'⟩

end Sure

structure System extends Program where
  /-- The variable may still be used at this point, before it gets another value. -/
  live : Var → Nat → Prop
  /-- The lifetime matters at this point. -/
  lv : Region → Nat → Prop
  /-- The lifetime is live at this point and at all that led there: it is one of the signature. -/
  always : Region → Nat → Prop
  /-- Loans move both ways along with this lifetime, in the rules of `VP/Alpha.lean`. -/
  both : Region → Prop
  /-- At this point every loan in the first lifetime is in the second one, too. -/
  le : Nat → Region → Region → Prop
  /-- At this point the loan is in the lifetime. -/
  mem : Nat → Region → Node → Prop
  always_lv : ∀ {r p}, always r p → lv r p
  le_refl : ∀ {p} a, le p a a
  le_trans : ∀ {p a b c}, le p a b → le p b c → le p a c
  mem_le : ∀ {p a b l}, mem p a l → le p a b → mem p b l
  sure : Nat → Sure

instance : Coe System Program := ⟨System.toProgram⟩

def Live (P : System) (x : Var) (p : Nat) : Prop := P.live x p
def Lv (P : System) (r : Region) (p : Nat) : Prop := P.lv r p
def Always (P : System) (r : Region) (p : Nat) : Prop := P.always r p
def Both (P : System) (r : Region) : Prop := P.both r
def Le (P : System) (p : Nat) (a b : Region) : Prop := P.le p a b
def In (P : System) (p : Nat) (r : Region) (l : Node) : Prop := P.mem p r l

variable {P : System}

theorem Always.lv {r : Region} {p : Nat} (h : Always P r p) : Lv P r p := P.always_lv h
theorem Le.refl {p : Nat} (a : Region) : Le P p a a := P.le_refl a
theorem Le.trans {p : Nat} {a b c : Region} (h₁ : Le P p a b) (h₂ : Le P p b c) : Le P p a c := P.le_trans h₁ h₂
theorem In.le {p : Nat} {a b : Region} {l : Node} (h : In P p a l) (hab : Le P p a b) : In P p b l := P.mem_le h hab

/-- The place belongs to its variable, and all lifetimes in its type are always live. Then it does not matter whether its
variable is live. -/
def Plain (P : System) (p : Place) (q : Nat) : Prop :=
  p.owned P = true ∧ ∀ t, (P.ty p.var).at p.path = some t → ∀ r ∈ t.regions, Always P r q

/-- What the instruction at node `n` obeys. -/
structure Laws (P : System) (n : Node) : Prop where
  typed : ∀ {i}, P.code n = some i → i.wellTyped P = true
  used : ∀ {i p}, P.code n = some i → p ∈ i.places → Live P p.var (mid n) ∨ Plain P p (mid n)
  start : ∀ {i x}, P.code n = some i → Live P x (mid n) → Live P x (start n)
  succ : ∀ {i x m}, P.code n = some i → m ∈ i.succs → Live P x (Safety.start m) → x ∉ i.defs → Live P x (mid n)
  always_start : ∀ {i r}, P.code n = some i → Always P r (mid n) → Always P r (Safety.start n)
  always_mid : ∀ {i r m}, P.code n = some i → m ∈ i.succs → Always P r (Safety.start m) → Always P r (mid n)
  /-- The lifetimes in the type of a live variable are live. -/
  lv : ∀ {x r p}, Live P x p → r ∈ (P.ty x).regions → Lv P r p
  both : ∀ {x r}, r ∈ (P.ty x).mutRegions → Both P r
  /-- Relations are only kept for lifetimes along which loans move both ways: `VP/Alpha.lean` asks where the loans
  of `a` were before the step. -/
  le_mid : ∀ {i a b}, P.code n = some i → Le P (Safety.start n) a b → Lv P a (mid n) → Lv P b (mid n) → Both P a →
    Le P (mid n) a b
  le_succ : ∀ {i m a b}, P.code n = some i → m ∈ i.succs → Le P (mid n) a b → Lv P a (Safety.start m) →
    Lv P b (Safety.start m) → Both P a → Le P (Safety.start m) a b
  le_base : ∀ {i a b}, P.code n = some i → (a, b) ∈ i.subsets P → Le P (mid n) a b
  in_mid : ∀ {i r l}, P.code n = some i → In P (Safety.start n) r l → Lv P r (mid n) → In P (mid n) r l
  in_succ : ∀ {i m r l L}, P.code n = some i → m ∈ i.succs → In P (mid n) r l → Lv P r (Safety.start m) →
    P.loan l = some L → i.kills.any (·.overlaps L.place) = false → In P (Safety.start m) r l
  issued : ∀ {L}, P.loan n = some L → In P (mid n) L.region n
  /-- The instruction does not invalidate a loan in a live lifetime. -/
  safe : ∀ {i r l L}, P.code n = some i → In P (Safety.start n) r l → Lv P r (Safety.start n) →
    P.loan l = some L → i.invalidates P L = false
  sure : ∀ {i m}, P.code n = some i → m ∈ i.succs → ¬ (P.sure (Safety.start n)).never →
    (P.sure (Safety.start n)).Skips i m ∨ (P.sure (Safety.start n)).Leads P i m (P.sure (Safety.start m))

section laws
variable {n : Node} (H : Laws P n)
include H

theorem both_of_mut {x : Var} {r : Region} (h : r ∈ (P.ty x).mutRegions) : Both P r := H.both h
theorem lv_of_live {x : Var} {r : Region} {p : Nat} (hx : Live P x p) (hr : r ∈ (P.ty x).regions) : Lv P r p :=
  H.lv hx hr
theorem in_issued {L : Loan} (h : P.loan n = some L) : In P (mid n) L.region n := H.issued h

variable {i : Instr} (hi : P.code n = some i)
include hi

theorem used {p : Place} (hp : p ∈ i.places) : Live P p.var (mid n) ∨ Plain P p (mid n) := H.used hi hp
theorem always_start {r : Region} (h : Always P r (mid n)) : Always P r (start n) := H.always_start hi h
theorem always_mid {r : Region} {m : Node} (hm : m ∈ i.succs) (h : Always P r (start m)) : Always P r (mid n) :=
  H.always_mid hi hm h
theorem live_start {x : Var} (hx : Live P x (mid n)) : Live P x (start n) := H.start hi hx
theorem live_succ {x : Var} {m : Node} (hm : m ∈ i.succs) (hx : Live P x (start m)) (hd : x ∉ i.defs) :
    Live P x (mid n) := H.succ hi hm hx hd
theorem le_mid {a b : Region} (h : Le P (start n) a b) (ha : Lv P a (mid n)) (hb : Lv P b (mid n))
    (both : Both P a) : Le P (mid n) a b := H.le_mid hi h ha hb both
theorem le_succ {m : Node} (hm : m ∈ i.succs) {a b : Region} (h : Le P (mid n) a b)
    (ha : Lv P a (start m)) (hb : Lv P b (start m)) (both : Both P a) : Le P (start m) a b :=
  H.le_succ hi hm h ha hb both
theorem le_base {a b : Region} (h : (a, b) ∈ i.subsets P) : Le P (mid n) a b := H.le_base hi h
theorem in_mid {r : Region} {l : Node} (h : In P (start n) r l) (hr : Lv P r (mid n)) : In P (mid n) r l :=
  H.in_mid hi h hr
theorem in_succ {m : Node} (hm : m ∈ i.succs) {r : Region} {l : Node} {L : Loan} (h : In P (mid n) r l)
    (hr : Lv P r (start m)) (hl : P.loan l = some L) (hk : i.kills.any (·.overlaps L.place) = false) :
    In P (start m) r l := H.in_succ hi hm h hr hl hk
theorem not_invalidated {r : Region} {l : Node} {L : Loan} (h : In P (start n) r l) (hr : Lv P r (start n))
    (hl : P.loan l = some L) : i.invalidates P L = false := H.safe hi h hr hl

end laws
end Safety
