/-
# Functions of real crates

Reads what `extract/translate.rs` wrote for each function: its translation into `Safety/Lang.lean` and the facts of rustc.
For each one it runs the check of the theorem `rustc_safe`: the program is valid, rustc's facts cover those of
`Safety/Facts.lean` (`Real.covered`), nothing is used that may have no value, no enum is looked into where the variant is not
certain, and the verified checker finds no error with rustc's facts. The functions that it calls are only known by their
signatures.
-/
import Testing.Read

namespace Safety.Testing

/-- The first table in which rustc's facts do not cover the others, with a row. -/
def difference (R S : VP.Facts) (dR dS : VP.Directions) (nodes : Array Nat) : String := Id.run do
  let loan := loanOf nodes
  let less := fun (name : String) (a b : List (Nat × Nat)) => (a.find? (!b.contains ·)).map fun r => s!"{name} {r}"
  let checks := [less "edge" (list2 S.cfg_edge) (list2 R.cfg_edge),
    less "issued" ((list3 S.loan_issued_at).map fun (a, l, _) => (a, loan l)) ((list3 R.loan_issued_at).map fun (a, l, _) => (a, l)),
    less "killed" ((list2 R.loan_killed_at).filterMap fun (l, p) => (nodes[l]?.filter fun l =>
      (list3 S.loan_issued_at).any (·.2.1 = l)).map (·, p)) (list2 S.loan_killed_at),
    less "invalidated" ((list2 S.loan_invalidated_at).map fun (p, l) => (p, loan l)) (list2 R.loan_invalidated_at),
    less "used" (list2 S.var_used_at) (list2 R.var_used_at), less "defined" (list2 R.var_defined_at) (list2 S.var_defined_at),
    less "type" ((list2 S.use_of_var_derefs_origin).filter fun (_, a) => !(list1 R.universal_region).contains a) (list2 R.use_of_var_derefs_origin),
    less "declared" (list2 R.known_placeholder_subset) (list2 S.known_placeholder_subset),
    less "forward" ((list1 dR.forward_only).map (0, ·)) ((list1 S.universal_region ++ list1 dS.forward_only).map (0, ·))]
  let always := list2 R.subset_everywhere
  let next := fun p a => ((list3 R.subset_base).filterMap fun (x, y, q) => if x = a ∧ q = p then some y else none) ++
    always.filterMap fun (x, y) => if x = a then some y else none
  let missing := (list3 S.subset_base).find? fun (a, b, p) => a != b && !(closure (next p) 20 [a]).contains b
  return (checks.findSome? id).getD s!"subset {missing}"

/-- The instruction at a node, for people who look for the cause of something. -/
def at' (r : Real) (n : Node) : String := match r.written.code[n]? with
  | some (.call _ f ..) => s!"at call {f}"
  | some i => s!"at {reprStr i}"
  | none => ""

/-- The first place that is needed and may have no value. -/
def missing (F : Fn) : String := Id.run do
  let gaps := F.solve
  for (i, n) in F.code.zipIdx do
    if let some g := gaps[n]?.join then
      if (g.after i).isNone then
        let near := i.places.map fun p => (p, g.live.testBit p.var, g.holes.filter (·.var = p.var))
        return s!"node {n}, {reprStr i} with {reprStr near}"
  return "no solution"

/-- The first instruction for which not enough is known about enums or about storage. -/
def uncertain (F : Fn) : String × String := Id.run do
  let found := F.search
  let known := fun n : Node => found[n]?.join
  for (i, n) in F.code.zipIdx do
    if let some k := known n then
      if !k.allows i then
        let word := match i with | .unreachable => "unreachable" | .storageLive .. => "storage" | _ => "variant"
        return (word, s!"node {n}, {reprStr i} with {reprStr (k.ways.filter fun p => i.places.any (·.var = p.var))}")
  return ("variant", "no solution")

/-- What the check says about a function: a word, and a remark. "safe" is `Real.passes`, the condition in the theorem. The
rest is for people who want to know why a function does not pass. -/
def judge (r : Real) : String × String := Id.run do
  if r.passes then return ("safe", "")
  let K := r.context
  if !r.written.valid K then
    let F := r.written
    if !F.sig.closed then return ("invalid", "signature")
    if !F.inRange K then return ("invalid", "range")
    let bad := F.code.zipIdx.find? fun (i, _) => !(i.wellTyped (F.program K) && i.regular F)
    return ("invalid", s!"node {bad.map (·.2)}: {reprStr (bad.map (·.1))}")
  if !r.generic.clean r.known then return ("invalid", "type parameters")
  if !r.written.filled then return ("no value", missing r.written)
  let clean := fun (f : VP.Facts) d => match VP.Alpha.checkBoth f d with
    | some out => out.loanErrors.isEmpty && out.subsetErrors.isEmpty
    | none => false
  if !r.covered K then
    let why := if r.fn.splits K r.own then difference r.facts (r.fn.splitFacts K r.own) r.directions r.fn.directions r.nodes else "own lifetimes"
    return (if clean (r.written.facts K) r.written.directions then "differs, but safe" else "differs", why)
  match VP.Alpha.checkBoth r.facts r.directions with
  | none => return ("error", "facts that make no sense")
  | some out =>
    if !out.loanErrors.isEmpty then return ("error", s!"access {reprStr (out.loanErrors.map fun e => (e.1, e.2 / 2))[0]?} {at' r (out.loanErrors[0]?.elim 0 (·.2 / 2))}")
    if !out.subsetErrors.isEmpty then return ("error", s!"relation {reprStr out.subsetErrors[0]?} of {r.fn.sig.lifetimes} lifetimes, {r.params} for types")
    return uncertain r.written

def main (args : List String) : IO UInt32 := do
  for file in args do
    for line in (← IO.FS.readFile file).splitOn "\n" do
      let [front, code] := line.splitOn "\",\"code\":\"" | continue
      let name := (((front.splitOn "\",\"nodes\"").headD "").splitOn "\"name\":\"").getLastD ""
      let refused := (front.splitOn "\"refused\":\"").getLastD ""
      let remark := (((front.splitOn "\"remark\":\"").getD 1 "").splitOn "\",\"refused").headD ""
      if refused ≠ "" then
        IO.println s!"refused\t{name}\t{refused}"
      else match function ((code.splitOn " ").filter fun t => t ≠ "" && t ≠ "\"}") with
        | some (r, []) =>
          let begin ← IO.monoMsNow
          let (word, why) := judge r
          let (word, why, remark) := Id.run do
            if word = "error" && why.startsWith "relation" then
              let (r', asked) := r.ask ((field line "outer").toNat?.getD 0)
              if asked ≠ [] && r'.passes then
                return ("safe", "", String.intercalate "; " ([remark, "the function around it has to prove relations"].filter (· ≠ "")))
            return (word, why, remark)
          let time := (← IO.monoMsNow) - begin
          if time > 2000 then IO.eprintln s!"{time / 1000} s: {name}, {r.fn.code.length} nodes, {r.fn.vars.length} variables, {(list3 r.facts.subset_base).length} relations"
          let why := if word.startsWith "differs" then s!"{why} {at' r ((((why.splitOn ", ").getLastD "").splitOn ")").headD "" |>.toNat?.getD 0 |> (· / 2))}" else why
          IO.println s!"{word}\t{name}\t{r.nodes.toList.countP (· < r.fn.code.length)} loans, {r.sigs.length} calls, {r.fn.code.length} nodes\t{why.replace "\n" " "}\t{remark}"
        | _ => IO.println s!"unreadable\t{name}\t"
  return 0

end Safety.Testing

def main := Safety.Testing.main
