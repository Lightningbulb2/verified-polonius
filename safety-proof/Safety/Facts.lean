/-
# The facts of a program

The input of the borrow checker for a program of `Safety/Lang.lean`, as rustc 1.101.0 makes it. Every
definition names its source in `compiler/rustc_borrowck/src/`. The rules that work on these facts are
those of `VP/Spec.lean`.

Each node `n` has two points, `start n` and `mid n`. Loans are named after the node of their borrow.
-/
import Safety.Lang
import VP.Alpha
import VP.Sanity

namespace Safety

/-- `polonius/legacy/location.rs` -/
def start (n : Node) : Nat := 2 * n
@[inherit_doc start] def mid (n : Node) : Nat := 2 * n + 1

def Instr.succs : Instr → List Node
  | .assign _ _ n | .drop _ n | .storageLive _ n | .storageDead _ n | .goto n => [n]
  | .call _ _ _ _ n unwind => n :: unwind.toList
  | .switch _ cases other => cases.map (·.2) ++ [other]
  | .test _ yes no => [yes, no]
  | .ret | .resume | .unreachable => []

/-! ## Uses and definitions of variables (`polonius/legacy/accesses.rs`, `def_use.rs`) -/

def Operand.places : Operand → List Place
  | .const _ => []
  | .copy p | .move p => [p]

def Expr.places : Expr → List Place
  | .op o => o.places
  | .pair a b => a.places ++ b.places
  | .left a _ | .right _ a => a.places

def Rvalue.places : Rvalue → List Place
  | .make e => e.places
  | .box o => o.places
  | .ref _ _ p | .tag p _ => [p]
  | .compute e _ => e.places
  | .input => []

/-- The places that an instruction uses. Changing or dropping `*x` or `x.0` uses `x`. Dropping `x` itself does not: that is
a `var_dropped_at`. The end of a function uses the variable for the result. -/
def Instr.places : Instr → List Place
  | .assign p e _ => e.places ++ if p.path = [] then [] else [p]
  | .drop p _ => if p.path = [] then [] else [p]
  | .switch o _ _ => o.places
  | .call _ _ _ args _ _ => args.flatMap Operand.places
  | .ret => [⟨0, []⟩]
  | _ => []

def Instr.uses (i : Instr) : List Var := i.places.map (·.var)

def Instr.defs : Instr → List Var
  | .assign p _ _ => if p.path = [] then [p.var] else []
  | .storageLive x _ | .storageDead x _ => [x]
  | .call d _ _ _ _ _ => [d]
  | _ => []

def Instr.drops : Instr → List Var
  | .drop p _ => if p.path = [] then [p.var] else []
  | _ => []

/-! ## Loans (`borrow_set.rs`, `place_ext.rs`) -/

structure Loan where
  region : Region
  kind : Mut
  place : Place

variable (P : Program)

/-- The loan of the borrow at node `n`. There is none for a place behind a shared reference
(`ignore_borrow`). -/
def Program.loan (n : Node) : Option Loan :=
  match P.code n with
  | some (.assign _ (.ref r m p) _) => if p.mutable P then some ⟨r, m, p⟩ else none
  | _ => none

/-! ## Accesses that invalidate loans (`polonius/legacy/loan_invalidations.rs`) -/

inductive Depth
  | shallow
  | deep
  | drop

structure Access where
  place : Place
  depth : Depth
  write : Bool

def Operand.accesses : Operand → List Access
  | .const _ => []
  | .copy p => [⟨p, .deep, false⟩]
  | .move p => [⟨p, .deep, true⟩]

def Expr.accesses : Expr → List Access
  | .op o => o.accesses
  | .pair a b => a.accesses ++ b.accesses
  | .left a _ | .right _ a => a.accesses

def Rvalue.accesses : Rvalue → List Access
  | .make e => e.accesses
  | .box o => o.accesses
  | .ref _ m p => [⟨p, .deep, m = .mut⟩]
  | .compute e _ => e.accesses
  | .tag p _ => [⟨p, .shallow, false⟩]
  | .input => []

/-- `Box::new` is a function call, and the result of a call is written with depth `deep`. -/
def Rvalue.writeDepth : Rvalue → Depth
  | .box _ => .deep
  | _ => .shallow

def Instr.accesses : Instr → List Access
  | .assign p e _ => e.accesses ++ [⟨p, e.writeDepth, true⟩]
  | .drop p _ => [⟨p, .drop, true⟩]
  | .storageDead x _ => [⟨⟨x, []⟩, .shallow, true⟩]
  | .switch o _ _ => o.accesses
  | .call d _ _ args _ _ => args.flatMap Operand.accesses ++ [⟨⟨d, []⟩, .deep, true⟩]
  -- not in MIR before borrow checking, but the test looks at the enums on the way to `p`
  | .test p _ _ => [⟨p, .shallow, false⟩]
  | _ => []

/-- An access of this depth to a place of type `t` reaches what is further on along the path. A shallow access does
not reach what is behind a pointer, and a drop only what is in a `Box`. -/
def Depth.reaches (t : Ty) (π : List Proj) : Depth → Bool
  | .shallow => .deref ∉ π
  | .deep => true
  | .drop => t.owned π

/-- `places_conflict.rs`: one of the two places has to be a part of the other, or behind it. If that is the borrowed
one, it depends on the depth of the access. Different fields do not conflict, and neither do different variants. -/
def Access.conflicts (a : Access) (l : Loan) : Bool :=
  a.place.var == l.place.var && (a.write || l.kind == .mut) &&
    (l.place.path.isSuffixOf a.place.path ||
      a.place.path.isSuffixOf l.place.path && a.depth.reaches ((a.place.ty P).getD .int)
        (l.place.path.take (l.place.path.length - a.place.path.length)))

/-- At the end of the function all loans of variables are invalidated, also after a panic. -/
def Instr.invalidates (i : Instr) (l : Loan) : Bool :=
  i.accesses.any (·.conflicts P l) ||
    match i with
    | .ret | .resume => .deref ∉ l.place.path
    | _ => false

/-! ## Loans that end (`polonius/legacy/loan_kills.rs`)

An assignment ends the loans of the place, of its parts and of everything behind it, and also those of the places
that it is a part of or behind. -/

def Place.overlaps (p q : Place) : Bool :=
  p.var == q.var && (p.path.isSuffixOf q.path || q.path.isSuffixOf p.path)

def Instr.kills : Instr → Option Place
  | .assign p _ _ => some p
  | .storageDead x _ => some ⟨x, []⟩
  | .call d _ _ _ _ _ => some ⟨d, []⟩
  | _ => none

/-! ## Relations between lifetimes (`type_check/`) -/

/-- Two lists of lifetimes that belong together one by one, in both directions if `both`. -/
def relate (both : Bool) (as bs : List Region) : List (Region × Region) :=
  (as.zip bs).flatMap fun (a, b) => (a, b) :: if both then [(b, a)] else []

/-- One of the definitions contains another one behind a `&mut`. `m`: this one is behind a `&mut` itself. -/
def Ty.varViaMut (m : Bool) : Ty → Bool
  | .var _ => m
  | .box t => t.varViaMut m
  | .ref _ w t => t.varViaMut (m || w == .mut)
  | .pair t u | .sum t u => t.varViaMut m || u.varViaMut m
  | _ => false

/-- What `s <: t` requires. The pair `(a, b)` means that every loan in `a` is also in `b`. Behind `&mut`
both types have to agree (`inv`), so the relations hold in both directions. -/
def Ty.sub (inv : Bool) : Ty → Ty → List (Region × Region)
  | .box s, .box t => s.sub inv t
  | .ref a m s, .ref b _ t =>
    (a, b) :: ((if inv then [(b, a)] else []) ++ s.sub (inv || m == .mut) t)
  | .pair s s', .pair t t' | .sum s s', .sum t t' => s.sub inv t ++ s'.sub inv t'
  | .named _ co both, .named _ co' both' => relate inv co co' ++ relate true both both'
  | .recur defs _, .recur defs' _ => defs.sub (inv || defs.varViaMut false) defs'
  | _, _ => []

/-- `add_reborrow_constraint`: a borrow `&'r **x` must not outlast the references it goes through, from the
last one back to the first, but no further than to a shared one. -/
def Ty.reborrow (t : Ty) (r : Region) : List Proj → List (Region × Region)
  | [] => []
  | _ :: π => match t.at π with
    | some (.ref a .shr _) => [(a, r)]
    | some (.ref a .mut _) => (a, r) :: t.reborrow r π
    | _ => t.reborrow r π

/-- What a call requires: the arguments fit to the parameters, the result to its variable, and what the function
declares about its lifetimes holds. -/
def Sig.subsets (g : Sig) (d : Var) (ρ : List Region) (args : List Operand) : List (Region × Region) :=
  (args.zip g.inputs).flatMap (fun (o, t) => match o.ty P with
    | some s => s.sub false (t.map (inst ρ))
    | none => []) ++
  (g.output.map (inst ρ)).sub false (P.ty d) ++
  g.bounds.map fun (a, b) => (inst ρ a, inst ρ b)

def Instr.subsets : Instr → List (Region × Region)
  | .assign p e _ =>
    (match e.ty P, p.ty P with
      | some s, some t => s.sub false (e.goal t)
      | _, _ => []) ++
    (match e with
      | .ref r _ q => (P.ty q.var).reborrow r q.path
      | _ => [])
  | .call d f ρ args _ _ => match P.sigs f with
    | some g => g.subsets P d ρ args
    | none => []
  | _ => []

/-! ## The tables -/

def Ty.regions : Ty → List Region
  | .int => []
  | .box t => t.regions
  | .ref r _ t => r :: t.regions
  | .pair t u | .sum t u => t.regions ++ u.regions
  | .named _ co inv => co ++ inv
  | .recur defs _ => defs.regions
  | .var _ => []

/-- The lifetimes behind a `&mut`, or that may be behind one. -/
def Ty.mutRegions : Ty → List Region
  | .int => []
  | .box t | .ref _ .shr t => t.mutRegions
  | .ref _ .mut t => t.regions
  | .pair t u | .sum t u => t.mutRegions ++ u.mutRegions
  | .named _ _ inv => inv
  | .recur defs _ => if defs.varViaMut false then defs.regions else defs.mutRegions
  | .var _ => []

/-- A part that belongs to its variable, with no lifetimes in its type but those of the signature, which are numbered
below `u` and live everywhere. To use this part, nothing needs to be known about the rest of the variable. -/
def Place.plain (u : Nat) (p : Place) : Bool :=
  p.path ≠ [] && p.owned P && (p.ty P).any (·.regions.all (· < u))

/-- The variables whose lifetimes have to be live at an instruction. rustc has all of `uses` here, but the theorem does not
need the others. This matters for the code that drops a variable part by part: `rustc` asks at a drop only for the
lifetimes that are needed for it, and other ones may have ended before. -/
def Instr.needs (u : Nat) (i : Instr) : List Var := (i.places.filter (!·.plain P u)).map (·.var)

variable (K : Crate) (F : Fn)

def Fn.nodes : List (Node × Instr) := F.code.zipIdx.map fun (i, n) => (n, i)

def Fn.loans : List (Node × Loan) :=
  F.nodes.filterMap fun (n, _) => ((F.program K).loan n).map (n, ·)

namespace Rows

/-- `(origin, loan, point)` -/
def loanIssuedAt : List (Nat × Nat × Nat) := (F.loans K).map fun (n, l) => (l.region, n, mid n)

/-- `(point₁, point₂)` -/
def cfgEdge : List (Nat × Nat) :=
  F.nodes.flatMap fun (n, i) => (start n, mid n) :: i.succs.map fun m => (mid n, start m)

/-- `(loan, point)` -/
def loanKilledAt : List (Nat × Nat) :=
  let loans := F.loans K
  F.nodes.flatMap fun (n, i) =>
    (loans.filter fun (_, l) => i.kills.any (·.overlaps l.place)).map fun (k, _) => (k, mid n)

/-- `(origin₁, origin₂, point)` -/
def subsetBase : List (Nat × Nat × Nat) :=
  F.nodes.flatMap fun (n, i) => (i.subsets (F.program K)).map fun (a, b) => (a, b, mid n)

/-- `(point, loan)` -/
def loanInvalidatedAt : List (Nat × Nat) :=
  let loans := F.loans K
  F.nodes.flatMap fun (n, i) =>
    (loans.filter fun (_, l) => i.invalidates (F.program K) l).map fun (k, _) => (start n, k)

/-- `(variable, point)`, for each kind of occurrence of a variable. -/
def varAt (f : Instr → List Var) : List (Nat × Nat) :=
  F.nodes.flatMap fun (n, i) => (f i).map fun x => (x, mid n)

/-- `(variable, origin)` -/
def useOfVarDerefsOrigin : List (Nat × Nat) :=
  F.vars.zipIdx.flatMap fun (t, x) => t.regions.map fun r => (x, r)

end Rows

/-- The largest number in a list, plus one. -/
def bound (l : List Nat) : Nat := l.foldl (fun m n => max m (n + 1)) 0

def Fn.regions : List Region :=
  List.range F.sig.lifetimes ++
  F.vars.flatMap Ty.regions ++ (F.loans K).map (·.2.region) ++
    F.nodes.flatMap fun (_, i) => (i.subsets (F.program K)).flatMap fun (a, b) => [a, b]

open VP.Sanity in
/-- What the borrow checker gets.

These tables stay empty. `drop_of_var_derefs_origin`: to drop a value with references in it does not use them, as no
type here implements `Drop` itself. `subset_everywhere`: no relation is required at all points. `child_path` and all
with `path`: they are about moves, which this theorem does not need. -/
def Fn.facts : VP.Facts where
  nPoints := 2 * F.code.length
  nOrigins := bound (F.regions K)
  nLoans := F.code.length
  nVars := F.vars.length
  nPaths := 0
  loan_issued_at := tab3 (Rows.loanIssuedAt K F)
  universal_region := tab1 (List.range F.sig.lifetimes)
  cfg_edge := tab2 (Rows.cfgEdge F)
  loan_killed_at := tab2 (Rows.loanKilledAt K F)
  subset_base := tab3 (Rows.subsetBase K F)
  subset_everywhere := tab2 []
  loan_invalidated_at := tab2 (Rows.loanInvalidatedAt K F)
  var_used_at := tab2 (Rows.varAt F (Instr.needs (F.program K) F.sig.lifetimes))
  var_defined_at := tab2 (Rows.varAt F Instr.defs)
  var_dropped_at := tab2 (Rows.varAt F Instr.drops)
  use_of_var_derefs_origin := tab2 (Rows.useOfVarDerefsOrigin F)
  drop_of_var_derefs_origin := tab2 []
  child_path := tab2 []
  path_is_var := tab2 []
  path_assigned_at_base := tab2 []
  path_moved_at_base := tab2 []
  path_accessed_at_base := tab2 []
  known_placeholder_subset := tab2 F.sig.bounds
  placeholder := tab2 ((List.range F.sig.lifetimes).map fun u => (u, F.code.length + u))

open VP.Sanity in
/-- What the rules of `VP/Alpha.lean` need besides (`polonius/liveness.rs`): loans move only forward along with a
lifetime that is nowhere behind a `&mut` in the type of a variable. No lifetime is contravariant, this would take
function pointers. -/
def Fn.directions : VP.Directions where
  forward_only := tab1 ((F.vars.flatMap Ty.regions).filter fun r => !(F.vars.flatMap Ty.mutRegions).contains r)
  backward_only := tab1 []

/-- The tables hold numbers below 2^32, variables are declared, and control flow stays inside. -/
def Fn.inRange : Bool :=
  decide (2 * F.code.length < 2 ^ 32 ∧ F.vars.length < 2 ^ 32 ∧ bound (F.regions K) ≤ 2 ^ 32) &&
  F.nodes.all fun (_, i) =>
    i.succs.all (· < F.code.length) && (i.uses ++ i.defs ++ i.drops).all (· < F.vars.length)

/-- The signature uses only the lifetimes that it declares. -/
def Sig.closed (g : Sig) : Bool :=
  (g.output :: g.inputs).all (·.regions.all (· < g.lifetimes)) &&
    g.bounds.all fun (a, b) => a < g.lifetimes && b < g.lifetimes

def Fn.valid : Bool := F.wellTyped K && F.inRange K && F.sig.closed

/-- What the theorem asks of a program, besides that the borrow checker finds no error. -/
def Crate.valid (K : Crate) : Bool := K.all (Fn.valid K)

/-! ## Own lifetimes for parameters

In one point rustc makes other facts. Above, the types of the parameters and of the result have the lifetimes of the
signature in them. rustc gives them new ones (`renumber.rs`), and requires that these are equal to those of the
signature at all points (`type_check/input_output.rs`). With the rules of `-Zpolonius=next` this makes a difference, they
find more errors then: loans can move backwards along a new lifetime, but not along one of the signature.
The theorem holds for both forms (`split_safe` in `Safety/Main.lean`). -/

def Expr.map (σ : Region → Region) : Expr → Expr
  | .op o => .op o
  | .pair a b => .pair (a.map σ) (b.map σ)
  | .left a u => .left (a.map σ) (u.map σ)
  | .right t b => .right (t.map σ) (b.map σ)

def Rvalue.map (σ : Region → Region) : Rvalue → Rvalue
  | .make e => .make (e.map σ)
  | .ref r m p => .ref (σ r) m p
  | .compute e two => .compute (e.map σ) two
  | e => e

def Instr.map (σ : Region → Region) : Instr → Instr
  | .assign p e n => .assign p (e.map σ) n
  | .call d f ρ args n unwind => .call d f (ρ.map σ) args n unwind
  | i => i

/-- The function with the lifetime `σ r` in place of each `r`. -/
def Fn.map (σ : Region → Region) : Fn where
  sig := { F.sig with inputs := F.sig.inputs.map (Ty.map σ), output := F.sig.output.map σ }
  locals := F.locals.map (Ty.map σ)
  code := F.code.map (Instr.map σ)

/-- Each pair in `own` is a new lifetime and the one of the signature that it is equal to. This gives the second for
the first, and leaves all others as they are. -/
def declaredAs (own : List (Region × Region)) (r : Region) : Region := (own.lookup r).getD r

/-- `own` is as described there, and the numbers are in range. -/
def Fn.splits (own : List (Region × Region)) : Bool :=
  F.inRange K && own.all fun (a, b) => b < F.sig.lifetimes && F.sig.lifetimes ≤ a && a < 2 ^ 32

open VP.Sanity in
/-- The facts as rustc makes them, for a function `F` with new lifetimes in the types of its parameters and of its
result. The function as it is written is then `F.map (declaredAs own)`. -/
def Fn.splitFacts (own : List (Region × Region)) : VP.Facts :=
  { F.facts K with subset_everywhere := tab2 (own ++ own.map fun (a, b) => (b, a)) }

end Safety
