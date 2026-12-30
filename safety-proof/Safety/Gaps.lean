/-
# The check for places without a value

A variable has no value before the first assignment, and after the value was moved away or dropped. rustc does not let a
program use it then. The rules of Polonius say nothing about this, so here is a check of its own: for each node of a
function it finds the places that *may* have no value there. Then no instruction may need one of them.

`Fn.solve` finds the places. Nothing is proved about it, because `Fn.fills` checks the result. What `Fn.fills` guarantees
is proved in `Safety/Filled.lean`: the program never ends with the error `uninit`. So to believe the theorem one does not
have to read this file.
-/
import Safety.Facts

namespace Safety

/-- The place `q` is `p`, or a part of it, or behind it. -/
def Place.within (q p : Place) : Bool := q.var == p.var && p.path.isSuffixOf q.path

def Place.before (p q : Place) : Bool :=
  p.var < q.var || p.var == q.var && compare (p.path.map Proj.ctorIdx) (q.path.map Proj.ctorIdx) == .lt

/-- The lists of places are in order, so that it is quick to compare two of them. -/
def Place.insert (p : Place) : List Place → List Place
  | [] => [p]
  | q :: qs => if p = q then q :: qs else if p.before q then p :: q :: qs else q :: p.insert qs

/-- All places of two lists that are in order. -/
def Place.merge : List Place → List Place → List Place
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs =>
    if p = q then p :: merge ps qs else if p.before q then p :: merge ps (q :: qs) else q :: merge (p :: ps) qs

/-- What is known before an instruction. -/
structure Gaps where
  /-- These variables surely have storage: bit `x` of the number stands for the variable `x`. -/
  live : Nat
  /-- The places that may have no value, of those that a variable owns. If a part of a value may be missing, then the place
  of this part is in the list. -/
  holes : List Place
  deriving DecidableEq, Repr

namespace Gaps
variable (g : Gaps)

/-- The program can get to the place `p`: there is storage, and nothing is missing on the way. -/
def way (p : Place) : Bool := g.live.testBit p.var && g.holes.all fun q => !p.within q || q.within p

/-- There is a complete value in `p`. -/
def full (p : Place) : Bool := g.live.testBit p.var && g.holes.all fun q => !p.within q && !q.within p

/-- `p` gets a value. -/
def fill (p : Place) : Gaps := { g with holes := g.holes.filter fun q => !q.within p }

/-- `p` loses its value. -/
def take (p : Place) : Gaps := { g with holes := p.insert (g.fill p).holes }

/-- After the operand was evaluated. `none` if it may need a value that is missing, also below. -/
def operand : Operand → Option Gaps
  | .const _ => some g
  | .copy p => if g.full p then some g else none
  | .move p => if g.full p then some (g.take p) else none

def args (g : Gaps) : List Operand → Option Gaps
  | [] => some g
  | o :: os => do (← g.operand o).args os

def expr (g : Gaps) : Expr → Option Gaps
  | .op o => g.operand o
  | .pair a b => do (← g.expr a).expr b
  | .left a _ | .right _ a => g.expr a

def rvalue : Rvalue → Option Gaps
  | .make e | .compute e _ => g.expr e
  | .ref _ _ p => if g.full p then some g else none
  | .box o => g.operand o
  -- `State.tag` looks at `p`, and then at the second variant as long as there are more of them
  | .tag p values => if g.way ⟨p.var, List.replicate (values.length - 1) .right ++ p.path⟩ then some g else none
  | .input => some g

/-- All nodes where the program may go on after the instruction, and what may be missing there. -/
def after : Instr → Option (List (Node × Gaps))
  | .assign p e n => do
    let g ← g.rvalue e
    if g.way p then some [(n, g.fill p)] else none
  | .drop p n => if g.way p then some [(n, g.take p)] else none
  | .storageLive x n => some [(n, { g.take ⟨x, []⟩ with live := g.live ||| 2 ^ x })]
  | .storageDead x n => some [(n, { g.fill ⟨x, []⟩ with live := if g.live.testBit x then g.live ^^^ 2 ^ x else g.live })]
  | .goto n => some [(n, g)]
  | .switch o cases other => do
    let g ← g.operand o
    some ((other :: cases.map (·.2)).map (·, g))
  -- if there is a value, then nothing is missing on the way there
  | .test p yes no => some [(yes, { g with holes := g.holes.filter fun q => !p.within q }), (no, g)]
  | .call d _ _ args next unwind => do
    let g ← g.args args
    if g.live.testBit d then some ((next, g.fill ⟨d, []⟩) :: unwind.toList.map (·, g.take ⟨d, []⟩)) else none
  | .ret => if g.full ⟨0, []⟩ then some [] else none
  | .resume | .unreachable => some []

/-- If `h` is right, then `g` is, too: it says less. -/
def le (h g : Gaps) : Bool := g.live &&& h.live == g.live && h.holes.isSublist g.holes

/-- For a node to which two ways lead. -/
def join (g h : Gaps) : Gaps := ⟨g.live &&& h.live, Place.merge g.holes h.holes⟩

end Gaps

/-- At the start of a function only the parameters have a value. -/
def Fn.gaps (F : Fn) : Gaps where
  live := F.alwaysLive.foldl (fun l x => l ||| 2 ^ x) 0
  holes := (F.alwaysLive.filter fun x => x == 0 || F.sig.inputs.length < x).map (⟨·, []⟩)

/-- `g` says for each node what may be missing there, or `none` if the program never gets there. This checks that `g` is right
and that no instruction needs what may be missing. -/
def Fn.fills (F : Fn) (g : Node → Option Gaps) : Bool :=
  let leads := fun (n, h) => (g n).any h.le
  leads (0, F.gaps) && F.code.zipIdx.all fun (i, n) => match g n with
    | some h => (h.after i).any fun l => l.all leads
    | none => true

/-! ## The search -/

/-- The nodes that the program can get to, each one after those that lead to it, except for loops. -/
def Fn.order (F : Fn) : Array Node := Id.run do
  let succs := (F.code.map Instr.succs).toArray
  let mut seen := (Array.replicate succs.size false).setIfInBounds 0 true
  let mut todo := [(0, (succs[0]?).getD [])]
  let mut order := #[]
  for _ in [0 : succs.foldl (fun k l => k + l.length + 1) 1] do
    match todo with
    | [] => break
    | (n, []) :: rest => order := order.push n; todo := rest
    | (n, m :: ms) :: rest =>
      todo := (n, ms) :: rest
      if seen[m]? == some false then
        seen := seen.setIfInBounds m true
        todo := (m, (succs[m]?).getD []) :: todo
  return order.reverse

/-- Follows the program from the start, again and again until nothing changes any more. `after` says what is known after an
instruction. If `le new old`, then nothing is new, and `join new old` is what is known on both ways. -/
def Fn.follow {α : Type} (F : Fn) (start : α) (after : Instr → α → List (Node × α)) (le : α → α → Bool) (join : α → α → α) :
    Array (Option α) := Id.run do
  let code := F.code.toArray
  let order := F.order
  let rank := order.zipIdx.foldl (fun r (n, i) => r.setIfInBounds n i) (Array.replicate code.size 0)
  let mut found := (Array.replicate code.size none).setIfInBounds 0 (some start)
  let mut todo := (Array.replicate code.size false).setIfInBounds 0 true
  for _ in [0 : 1000] do
    let mut again := false
    for (n, i) in order.zipIdx do
      if todo[n]? == some true then
        todo := todo.setIfInBounds n false
        if let (some c, some (some k)) := (code[n]?, found[n]?) then
          for (m, h) in after c k do
            let new := match found[m]? with
              | some none => some h
              | some (some h') => if le h h' then none else some (join h h')
              | none => none
            if let some h := new then
              found := found.setIfInBounds m (some h)
              todo := todo.setIfInBounds m true
              again := again || rank[m]?.getD 0 ≤ i
    if !again then break
  return found

def Fn.solve (F : Fn) : Array (Option Gaps) := F.follow F.gaps (fun i g => (g.after i).getD []) Gaps.le Gaps.join

/-- The function never uses a place without a value. -/
def Fn.filled (F : Fn) : Bool :=
  let gaps := F.solve
  F.fills fun n => gaps[n]?.join

end Safety
