/-
`vpcheck <bundle.vpb> [--results FILE] [--times FILE.csv] [--repeat K]`

Runs the verified checker on every function of a bundle. `--times` records the time of the
`check` call alone (minimum over K runs), as the baseline harness does for the official engine.
-/
import VP.Bundle
import VP.Check

open VP

/-- Kept out of line so that the work happens between the two clock reads. -/
@[noinline] def runCheck (f : Facts) : IO (Option Output) := pure (check f)

def insertUniq {α} [Inhabited α] [BEq α] (a : Array α) (lt : α → α → Bool) : Array α := Id.run do
  let s := a.qsort lt
  let mut out := #[]
  for x in s do
    if out.isEmpty || !(out.back! == x) then out := out.push x
  return out

def lt2 (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
def lt3 (a b : Nat × Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && lt2 a.2 b.2)

/-- One function in the canonical result format of docs/FORMAT.md. -/
def render (i : Nat) (name : String) (r : Option Output) : String := Id.run do
  let mut s := s!"F {i} {name}\n"
  match r with
  | none => return s ++ "X malformed\n"
  | some out =>
    for (p, l) in insertUniq (out.loanErrors.map fun (l, p) => (p, l)) lt2 do
      s := s ++ s!"E {p} {l}\n"
    for (p, a, b) in insertUniq (out.subsetErrors.map fun (a, b, p) => (p, a, b)) lt3 do
      s := s ++ s!"S {p} {a} {b}\n"
    for (p, m) in insertUniq (out.moveErrors.map fun (m, p) => (p, m)) lt2 do
      s := s ++ s!"M {p} {m}\n"
    return s

structure Opts where
  bundle : String := ""
  results : Option String := none
  times : Option String := none
  repeats : Nat := 1

partial def parseArgs (o : Opts) : List String → Except String Opts
  | [] => if o.bundle.isEmpty then .error "no bundle given" else .ok o
  | "--results" :: f :: rest => parseArgs { o with results := some f } rest
  | "--times" :: f :: rest => parseArgs { o with times := some f } rest
  | "--repeat" :: k :: rest => match k.toNat? with
    | some k => parseArgs { o with repeats := max k 1 } rest
    | none => .error s!"bad repeat count {k}"
  | a :: rest => if a.startsWith "--" then .error s!"unknown option {a}"
    else parseArgs { o with bundle := a } rest

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs {} args with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"{e}"
      IO.eprintln "usage: vpcheck <bundle.vpb> [--results FILE] [--times FILE.csv] [--repeat K]"
      return 2
  let bytes ← IO.FS.readBinFile o.bundle
  let fail {α} (e : String) : IO α := throw (IO.userError s!"{o.bundle}: {e}")
  let ((version, n), start) ← match (Bundle.header.run 0).run bytes with
    | .ok r => pure r
    | .error e => fail e
  let res ← o.results.mapM fun p => IO.FS.Handle.mk p .write
  let tim ← o.times.mapM fun p => IO.FS.Handle.mk p .write
  if let some h := tim then h.putStrLn "index,name,points,ns"
  let mut pos := start
  let mut total := 0
  let mut flagged := 0
  for i in [0:n] do
    let ((name, f), pos') ← match ((Bundle.function version).run pos).run bytes with
      | .ok r => pure r
      | .error e => fail s!"function {i}: {e}"
    pos := pos'
    let mut best := 0
    let mut out := none
    for k in [0:o.repeats] do
      let t0 ← IO.monoNanosNow
      let r ← runCheck f
      let t1 ← IO.monoNanosNow
      if k == 0 || t1 - t0 < best then best := t1 - t0
      out := r
    total := total + best
    match out with
    | some r => if !(r.loanErrors.isEmpty && r.subsetErrors.isEmpty && r.moveErrors.isEmpty) then
        flagged := flagged + 1
    | none => flagged := flagged + 1
    if let some h := res then h.putStr (render i name out)
    if let some h := tim then h.putStrLn s!"{i},\"{name.replace "\"" "\"\""}\",{f.nPoints},{best}"
  IO.println s!"{n} functions, {flagged} with errors, {total / 1000} us in check"
  return 0
