/-
Audit: lists every declaration of the project that depends on anything beyond Lean's three
standard axioms (`sorry` shows up as `sorryAx`).
Run with `lake env lean Audit.lean`.
-/
import Lean
import VP
import VP.OutlineTest

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut thms := 0
  let mut bad := #[]
  for (c, i) in env.constants.map₁.toList do
    let some m := env.getModuleIdxFor? c | continue
    unless (env.header.moduleNames[m.toNat]!).getRoot == `VP do continue
    if i matches .thmInfo _ then thms := thms + 1
    let ax ← liftCoreM (collectAxioms c)
    unless ax.all (ok.contains ·) do bad := bad.push (c, ax.filter (!ok.contains ·))
  logInfo m!"{thms} theorems checked; {bad.size} declarations use other axioms"
  for (c, ax) in bad do logInfo m!"  {c}: {ax}"
