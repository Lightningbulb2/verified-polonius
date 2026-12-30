/-
# The check for the variants of enums

A program may only look into a variant of an enum if the enum is in this variant. In Rust, only `match` can do this, so it
is always so. rustc's MIR does not show it at once: a `match` reads the number of the variant, a `switch` goes on at a node
for this number, and there the program looks into the variant. If the `match` has a case for every variant, then the rest of the
`switch` goes to a node with `unreachable`. The rules of Polonius say nothing about all this, so here is a check of its own: for
each node of a function it finds the variants in which the enums surely are. It also finds the variables that surely have no
storage: only then the storage of a variable may begin.

`Fn.search` finds this. Nothing is proved about it, because `Fn.tests` checks the result. What `Fn.tests` guarantees is proved in
`Safety/Found.lean` and `Safety/Progress.lean`: the program never ends with the errors `variant` and `invalid`. So to believe the
theorem one does not have to read this file.
-/
import Safety.Gaps

namespace Safety

/-- What is known before an instruction. -/
structure Found where
  /-- For each of these places: every enum on the way there is in the variant that the way goes into. (More exactly: as long as
  there is a value. Nothing is said about places that have none.) -/
  ways : List Place
  /-- `(t, p, values)`: the variable `t` has just got the number of the variant in which the enum in `p` is. -/
  tag : Option (Var × Place × List Int)
  /-- These variables surely have no storage: bit `x` of the number stands for the variable `x`. -/
  free : Nat
  deriving DecidableEq, Repr

/-- The last step goes into a variant of an enum. -/
def Place.inside (p : Place) : Bool :=
  match p.path with
  | .left :: _ | .right :: _ => true
  | _ => false

/-- The way that is open if the enum in `p`, with `n` variants, is in number `j`. -/
def Place.variant (p : Place) (n j : Nat) : Place :=
  let path := List.replicate j .right ++ p.path
  ⟨p.var, if j + 1 < n then .left :: path else path⟩

/-- Those of the first list that are not in the second one. Both are in order. -/
def Place.minus : List Place → List Place → List Place
  | [], _ => []
  | ps, [] => ps
  | p :: ps, q :: qs =>
    if p = q then minus ps qs else if p.before q then p :: minus ps (q :: qs) else minus (p :: ps) qs

/-- The part of the path up to the last step into a variant. -/
def upToVariant : List Proj → List Proj
  | .left :: π => .left :: π
  | .right :: π => .right :: π
  | _ :: π => upToVariant π
  | [] => []

namespace Found
variable (k : Found)

/-- Every enum on the way to `p` is in the right variant. -/
def way (p : Place) : Bool :=
  match upToVariant p.path with
  | [] => true
  | π => k.ways.any (·.within ⟨p.var, π⟩)

/-- What the instruction needs is known. -/
def allows : Instr → Bool
  | .assign d e _ => e.places.all k.way && k.way d
  | .drop p _ => k.way p
  | .storageLive x _ => k.free.testBit x
  | .switch o _ _ => o.places.all k.way
  | .call _ _ _ args _ _ => args.all fun o => o.places.all k.way
  | .unreachable => false
  | .test .. | .storageDead .. | .goto _ | .ret | .resume => true

/-- For a `switch` on the number of a variant: the enum, how many variants it has, and where the program goes on for each. -/
structure Branches where
  place : Place
  variants : Nat
  targets : List (Node × Nat)

def branches : Instr → Option Branches
  | .switch o cases other => do
    let (t, p, values) ← k.tag
    if o.places = [⟨t, []⟩] then
      some ⟨p, values.length, values.zipIdx.map fun (v, j) => ((cases.lookup v).getD other, j)⟩
    else none
  | _ => none

/-- There is no variant for which the program goes on at `m`. -/
def skips (b : Option Branches) (m : Node) : Bool := b.any fun b => b.targets.all (·.1 != m)

/-- Nothing is known any more about enums below `p`. -/
def forgets (p : Place) : Bool := k.ways.all fun w => !w.within p || p.within w

/-- If `k` is right and the program goes on at `m` after the instruction, then `h` is right there. -/
def leads (i : Instr) (b : Option Branches) (m : Node) (h : Found) : Bool :=
  -- each way was open before, or it was just found out
  ((Place.minus h.ways k.ways).all fun w => k.ways.any (·.within w) ||
    (match i with
      | .test p yes no => m = yes && yes ≠ no && p.within w
      | _ => false) ||
    b.any fun b => k.way b.place && b.targets.all fun (m', j) => m' != m || (b.place.variant b.variants j).within w) &&
  -- nothing is kept that may have changed
  (match i with
    | .assign d (.ref _ .mut p) _ => h.forgets d && h.forgets p
    | .assign d _ _ => h.forgets d
    | .call d .. => h.forgets ⟨d, []⟩
    | _ => true) &&
  (h.tag.isNone || match i with
    | .goto _ => h.tag = k.tag
    | .assign ⟨t, []⟩ (.tag p values) _ => h.tag = some (t, p, values) && t ≠ p.var
    | _ => false) &&
  match i with
    | .storageLive x _ => h.free &&& k.free == h.free && !h.free.testBit x
    | .storageDead x _ => h.free &&& (k.free ||| 2 ^ x) == h.free
    | _ => h.free &&& k.free == h.free

end Found

/-- `g` says for each node what is known there, or `none` if the program never gets there. This checks that `g` is right and
that each instruction can be executed. -/
def Fn.tests (F : Fn) (g : Node → Option Found) : Bool :=
  !F.code.isEmpty && (g 0).any (fun k => k.ways = [] && k.tag.isNone && F.alwaysLive.all fun x => !k.free.testBit x) &&
    F.code.zipIdx.all fun (i, n) => match g n with
      | some k => k.allows i &&
        let b := k.branches i
        i.succs.all fun m => Found.skips b m || (g m).any (k.leads i b m)
      | none => true

/-! ## The search -/

/-- The part that two ways have in common. -/
def Place.common (p q : Place) : Place :=
  let rec go : List Proj → List Proj → List Proj → List Proj
    | σ :: π, τ :: ρ, all => if σ = τ then go π ρ (σ :: all) else all
    | _, _, all => all
  ⟨p.var, upToVariant (go p.path.reverse q.path.reverse [])⟩

namespace Found
variable (k : Found)

/-- Another way is open. Ways that are a part of others are left out. -/
def add (p : Place) : Found :=
  let p := { p with path := upToVariant p.path }
  if p.path.isEmpty || k.ways.any (·.within p) then k
  else { k with ways := p.insert (k.ways.filter fun w => !p.within w) }

/-- All that is below `p` is closed. -/
def lose (p : Place) : Found :=
  if k.ways.any (·.within p) then { k with ways := k.ways.filter fun w => !w.within p }.add p else k

/-- All nodes where the program may go on after the instruction, and what is known there. -/
def after (i : Instr) : List (Node × Found) :=
  let h := { k with tag := none }
  match i with
  | .assign d e n =>
    let h := match e with | .ref _ .mut p => h.lose p | _ => h
    let h := h.lose d
    match d, e with
    | ⟨t, []⟩, .tag p values => [(n, if t ≠ p.var then { h with tag := some (t, p, values) } else h)]
    | _, _ => [(n, h)]
  | .storageLive x n => [(n, { h with free := if k.free.testBit x then k.free ^^^ 2 ^ x else k.free })]
  | .storageDead x n => [(n, { h with free := k.free ||| 2 ^ x })]
  | .goto n => [(n, k)]
  | .test p yes no => if yes = no then [(yes, h)] else [(yes, h.add p), (no, h)]
  | .call d _ _ _ next unwind => (next :: unwind.toList).map (·, h.lose ⟨d, []⟩)
  | .switch _ cases other =>
    let succs := other :: cases.map (·.2)
    match k.branches i with
    | none => succs.map (·, h)
    | some b => succs.eraseDups.filterMap fun m =>
      match (b.targets.filter (·.1 == m)).map fun (_, j) => b.place.variant b.variants j with
      | [] => none
      | w :: ws => some (m, h.add (ws.foldl Place.common w))
  | _ => i.succs.map (·, h)

/-- If `h` is right, then `g` is, too: it says less. -/
def le (h g : Found) : Bool :=
  (Place.minus g.ways h.ways).all (fun w => h.ways.any (·.within w)) && (g.tag.isNone || g.tag == h.tag) &&
    h.free &&& g.free == g.free

/-- For a node to which two ways lead. -/
def join (g h : Found) : Found :=
  let start : Found := { ways := [], tag := if g.tag == h.tag then g.tag else none, free := g.free &&& h.free }
  g.ways.foldl (fun k w => (h.ways.filter fun w' => w'.var == w.var).foldl (fun k w' => k.add (w.common w')) k) start

end Found

/-- At the start of a function, the variables have no storage except for those of the result and the parameters, and some others. -/
def Fn.found (F : Fn) : Found :=
  let alive := F.alwaysLive
  ⟨[], none, (List.range F.vars.length).foldl (fun l x => if alive.contains x then l else l ||| 2 ^ x) 0⟩

def Fn.search (F : Fn) : Array (Option Found) := F.follow F.found (fun i k => k.after i) Found.le Found.join

/-- The function looks into an enum only where the variant is certain, never gets to `unreachable`, and gives no variable storage
twice. -/
def Fn.tested (F : Fn) : Bool :=
  let found := F.search
  F.tests fun n => found[n]?.join

end Safety
