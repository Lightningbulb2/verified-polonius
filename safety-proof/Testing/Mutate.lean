/-
More random programs for the tests: the examples of `Testing/Examples.lean` with a few instructions replaced. Among
them are many more programs on which the two rule sets differ.
-/
import Testing.Examples

namespace Testing
open Safety Examples

/-- Those on which the rule sets differ come more often. -/
def seeds : List Single :=
  [inOrder, dangling, outOfScope, throughMut, twoLevels, loop, onlyPolonius, copiedBefore, copiedBefore, copiedBefore,
    killedOnOneWay, killedOnOneWay, killedOnOneWay, noneInCommon, noneInCommon, readAfterMut, mutAfterShared, readDeep,
    otherField, wholeStruct, inStruct, variantReplaced, variantTaken, fieldAssigned, fieldKills, throughStruct]

def mutate (P : Ctx) : G Fn := do
  modify fun g => { g with region := bound (P.F.regions P.K) }
  let params := P.F.sig.inputs.length
  let locals := (List.range P.vars.length).filter (· > params)
  let mut code := P.code
  for _ in List.range (1 + (← rand 4)) do
    let n ← rand (code.length - 1)
    code := code.set n (← randInstr true true (P.withCode code) locals (List.range P.vars.length) n code.length).1
  return { P.F with code }

def someCrate : G Crate := do
  match ← rand 6 with
  | 0 => return [← mutate { K := [], F := (← pick seeds).main }]
  | 1 =>
    let K ← randCrate
    let i ← rand K.length
    let some F := K[i]? | return K
    return K.set i (← mutate { K, F, index := i })
  | _ => randCrate

def anyCrate : G Crate := do
  let K ← if (← get).takes ∧ (← rand 6) = 0 then randSwaps else someCrate
  match ← rand 5 with
  | 0 => return K
  | 1 | 2 => return repair K [1, 0, 1, 1] 12
  | _ => return repair K [0, 1, 0, 0] 12

end Testing
