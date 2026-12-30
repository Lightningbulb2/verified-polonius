/-
Wrong versions of the check in `Safety/Gaps.lean`, to test the tests. Each of them forgets one thing. Then there are programs
that pass the check and use something that has no value, and `fuzz` should find one.
-/
import Safety.Gaps

namespace Testing
open Safety

/-- Copies, where the expression has moves. -/
def copied : Expr → Expr
  | .op (.move p) => .op (.copy p)
  | .op o => .op o
  | .pair a b => .pair (copied a) (copied b)
  | .left a t => .left (copied a) t
  | .right t a => .right t (copied a)

def gapVersions : Nat := 21

/-- `Gaps.after`, with a mistake. -/
def afterWrong (version : Nat) (g : Gaps) (i : Instr) : Option (List (Node × Gaps)) :=
  match version, i with
  -- the value is still there after a move, or after `drop`
  | 1, .assign p (.make e) n => g.after (.assign p (.make (copied e)) n)
  | 2, .drop _ n => (g.after i).map fun _ => [(n, g)]
  -- new storage has a value
  | 3, .storageLive x n => some [(n, { g with live := g.live ||| 2 ^ x })]
  -- there is still storage after `storageDead`
  | 4, .storageDead x n => some [(n, g.fill ⟨x, []⟩)]
  -- there is a result after a panic
  | 5, .call d .. => (g.after i).map (·.map fun (n, h) => (n, h.fill ⟨d, []⟩))
  -- these are not looked at
  | 6, .call d f ρ args next unwind => g.after (.call d f ρ (args.filter (· matches .move _)) next unwind)
  | 7, .call d f ρ args next unwind => { g with live := g.live ||| 2 ^ d }.after (.call d f ρ args next unwind)
  | 8, .ret => some []
  | 9, .assign p (.tag ..) n | 10, .assign p (.ref ..) n | 11, .assign p (.box (.copy _)) n => g.after (.assign p .input n)
  | 12, .assign p (.make (.op (.copy _))) n => g.after (.assign p .input n)
  | 13, .switch _ cases other => g.after (.switch (.const 0) cases other)
  | 14, .assign p e n => (g.rvalue e).map fun g => [(n, g.fill p)]
  | 15, .drop p n => some [(n, g.take p)]
  -- after a test there is a value in both cases
  | 16, .test p yes no => (g.after (.test p yes no)).map fun l => l.map fun (n, _) => (n, (l.map (·.2)).headD g)
  -- a value that gets one of its parts has all of them
  | 17, .assign p _ _ => (g.after i).map (·.map fun (n, h) => (n, { h with holes := h.holes.filter (·.var ≠ p.var) }))
  -- parts are not looked at
  | 18, _ => (g.after i).map (·.map fun (n, h) => (n, { h with holes := h.holes.filter (·.path = []) }))
  | _, _ => g.after i

/-- `Fn.filled`, with a mistake. -/
def filledWrong (version : Nat) (F : Fn) : Bool := Id.run do
  let start := match version with
    -- the result, or a variable without `storageLive`, has a value from the start
    | 19 => F.gaps.fill ⟨0, []⟩
    | 20 => { F.gaps with holes := F.gaps.holes.filter (·.var = 0) }
    | _ => F.gaps
  let code := F.code.toArray
  let mut gaps : Array (Option Gaps) := (Array.replicate code.size none).setIfInBounds 0 (some start)
  let mut todo := [0]
  let mut good := true
  for _ in [0 : 100 * code.size] do
    let n :: rest := todo | break
    todo := rest
    let some (some g) := gaps[n]? | continue
    let some i := code[n]? | continue
    let some l := afterWrong version g i | good := false; break
    for (m, h) in l do
      match gaps[m]? with
      | some none => gaps := gaps.setIfInBounds m (some h); todo := todo ++ [m]
      -- where two ways meet, only the first one counts
      | some (some h') => if version ≠ 21 && !h.le h' then
          gaps := gaps.setIfInBounds m (some (h.join h')); todo := todo ++ [m]
      | none => good := false
  return good && todo.isEmpty

end Testing
