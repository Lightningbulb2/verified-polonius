/-
Tests the definitions on random programs: a program in which the verified checker finds no error must not access
freed memory, or follow a reference to something moved away or dropped. An error is here what both rule sets call
one (`VP.Alpha.checkBoth`). With `broken N` one part of the facts is wrong (`Testing/Random.lean`), and then such a
program must be found. This takes a few hundred thousand programs at most, except for 29 (see `stashedBeforePanic` in
`Testing/Examples.lean`), for 27, which only rejects too much, and for 33 and 34 (see `Testing/Random.lean`). With 35, a value
may be moved out from behind a reference without a new one, and a program must be found that uses something that has no value.

A program that also passes the check in `Safety/Gaps.lean` must not use something without a value. With 100 and more for
`broken`, this check is wrong (`Testing/Gaps.lean`). One that passes the check in `Safety/Variants.lean` must not look into the
wrong variant of an enum, and not get to `unreachable`. With 200 and more, that check is wrong (`Testing/Variants.lean`). A
program that passes both must not go wrong at all.

    lake exe fuzz SEED COUNT [broken]
-/
import Testing.Mutate
import Testing.Gaps
import Testing.Variants

open Safety Testing

def main (args : List String) : IO UInt32 := do
  let [seed, count, kind] := (args ++ ["0"]).take 3 |>.map String.toNat! | return 2
  let mut gen : Gen := { rng := mkStdGen seed, refill := kind ≠ 35 }
  let mut stats : List (String × Nat) := []
  let bump (k : String) (l : List (String × Nat)) : List (String × Nat) :=
    if l.any (·.1 == k) then l.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else l ++ [(k, 1)]
  let mut best : Option (Crate × List Int × List (Nat × Node)) := none
  let size := fun (K : Crate) => K.foldl (fun n F => n + F.code.length) 0
  let calls := fun (K : Crate) => K.any fun F => F.code.any fun i => i matches .call ..
  let rec contains : Ty → Bool
    | .recur .. => true
    | .box t | .ref _ _ t => contains t
    | .pair t u | .sum t u => contains t || contains u
    | _ => false
  let fuel := 150
  for k in List.range count do
    if kind ≠ 0 ∧ best.isSome then break
    let enums := k % 3 = 0 && (kind = 0 || kind ≥ 200)
    let (K, gen') := (if enums then randEnums else anyCrate).run gen
    gen := gen'
    -- most of them so that they pass the checks for missing values and for variants
    let K : Crate := if k % 4 ≠ 0 && (kind = 0 || kind ≥ 100) then K.map (settled kind) else K
    if !validWrong kind K then stats := bump "not valid" stats; continue
    let some vs := verdicts K (if kind < 100 then kind else 0) | stats := bump "NO ANSWER" stats; continue
    if !vs.all (·.accepts) then
      let bad := [[1, 0, 1], [0, 1, 0]].any fun i => ["FREED", "GONE", "LOOP"].contains (run K fuel (K.start i) []).1
      stats := bump (if bad then "rejected, really wrong" else "rejected") stats
      if vs.all (·.both.isEmpty) then
        stats := bump (if bad then "rejected only for lifetimes, really wrong" else "rejected only for lifetimes") stats
      continue
    stats := bump "accepted" stats
    if calls K then stats := bump "accepted, with calls" stats
    if K.any fun F => F.code.any (takes { K, F }) then stats := bump "accepted, and something is moved out from behind a reference" stats
    if K.any fun F => F.vars.any contains then stats := bump "accepted, with types that contain themselves" stats
    if K.any fun F => F.sig.lifetimes > 0 && !(F.loans K).isEmpty then stats := bump "accepted, with loans in a called function" stats
    if kind = 0 && (K.any fun F => F.code.any fun i => i.places.any (·.plain (F.program K) F.sig.lifetimes)) then
      if (verdicts K wholeUses).any (·.any (!·.accepts)) then stats := bump "accepted only because a part is used without the rest" stats
    if vs.any (!·.next.isEmpty) then
      stats := bump (if vs.all (·.official.isEmpty) then "accepted only by the official rules" else "errors, but none in common") stats
    else if vs.any (!·.official.isEmpty) then stats := bump "accepted only by Alpha" stats
    let filled := K.all fun F => if kind < 100 || kind ≥ 200 then F.filled else filledWrong (kind - 100) F
    if filled then stats := bump "accepted, and no value is missing" stats
    let tested := K.all fun F => if kind < 200 then F.tested else testedWrong (kind - 200) F
    if tested then stats := bump "accepted, and the variants are certain" stats
    let looks := K.any fun F => F.code.any fun i => i matches .assign _ (.tag ..) _
    if tested && looks then stats := bump "accepted, and the variants are certain, with match" stats
    if filled && tested then stats := bump "accepted by all three checks" stats
    for inputs in [[1, 0, 1, 1], [0, 1, 0, 0]] do
      let (r, tr) := run K fuel (K.start inputs) []
      stats := bump s!"  run: {r}" stats
      if filled then
        stats := bump s!"  run without missing values: {r}" stats
        if r == "uninit" && best.all fun (Q, _) => size K < size Q then best := some (K, inputs, tr)
      if tested then
        stats := bump s!"  run with certain variants: {r}" stats
        if ["variant", "invalid"].contains r && best.all fun (Q, _) => size K < size Q then best := some (K, inputs, tr)
      if filled && tested then
        stats := bump s!"  run after all three checks: {r}" stats
        if tr.any fun (f, n) => (K[f]?.bind (·.code[n]?)).any fun i => i.places.any (·.path.any (· matches .left | .right)) then
          stats := bump "  run after all three checks that looks into an enum" stats
      if tr.any fun (f, n) => (K[f]?.bind fun F => F.code[n]?.map (takes { K, F })).getD false then
        stats := bump s!"  run in which something is moved out from behind a reference: {r}" stats
      if tr.any (·.1 ≠ 0) then stats := bump s!"  run with a call: {r}" stats
      if (tr.zip tr.tail).any fun (a, b) => a.1 ≠ 0 ∧ b.1 = 0 then stats := bump s!"  run with a return: {r}" stats
      if ["FREED", "GONE", "LOOP"].contains r then
        if best.all fun (Q, _) => size K < size Q then best := some (K, inputs, tr)
  IO.println s!"broken {kind}: {stats}"
  if let some (K, i, tr) := best then
    IO.println s!"accepted, but goes wrong with inputs {i}, nodes {tr}:"
    for (F, f) in K.zipIdx do
      IO.println s!"function {f}: {repr F.sig}"
      for (t, x) in F.vars.zipIdx do IO.println s!"  x{x} : {repr t}"
      for (t, x) in F.code.zipIdx do IO.println s!"  {x}: {(repr t).pretty 200}"
    return 1
  return 0
