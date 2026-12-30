/-
Audit: looks for declarations of this project, and of the part of verified-polonius that it uses, that depend on
anything beyond Lean's three standard axioms (`sorry` shows up as `sorryAx`), and prints the main theorems.
Run with `lake env lean Audit.lean`.
-/
import Lean
import Safety

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [`Safety, `VP] do
    let mut thms := 0
    let mut names := #[]
    -- what all declarations together depend on: every one is visited, but only once
    let mut state : CollectAxioms.State := {}
    for (c, i) in env.constants.map₁.toList do
      let some m := env.getModuleIdxFor? c | continue
      unless (env.header.moduleNames[m.toNat]!).getRoot == root do continue
      if i matches .thmInfo _ then thms := thms + 1
      names := names.push c
      state := ((CollectAxioms.collect c).run env).run state |>.2
    let mut bad := #[]
    unless state.axioms.all (ok.contains ·) do
      for c in names do
        let ax ← liftCoreM (collectAxioms c)
        unless ax.all (ok.contains ·) do bad := bad.push (c, ax.filter (!ok.contains ·))
    logInfo m!"{root}: {thms} theorems checked; {bad.size} declarations use other axioms"
    for (c, ax) in bad do logInfo m!"  {c}: {ax}"

#print axioms Safety.accepted_safe
#print axioms Safety.official_safe
#print axioms Safety.next_safe
#print axioms Safety.checked_safe
#print axioms Safety.split_safe
#print axioms Safety.split_checked_safe
#print axioms Safety.accepted_filled
#print axioms Safety.accepted_tested
#print axioms Safety.rustc_safe
#print axioms Safety.library_safe
#print axioms Safety.Filling.accepted
