/-
Compares the facts of `Safety/Facts.lean` with those that rustc makes, and the errors with its messages, on random
programs.

    against-rustc emit SEED COUNT > programs.rs        the programs as hand-written MIR
    against-rustc compare SEED COUNT DIR [BROKEN]      DIR has what the compilers said, see scripts/against-rustc.sh

With BROKEN, one part of our facts is wrong (`broken` in `Testing/Random.lean`), and there must be differences.

Every node `n` starts with an assignment to a variable of its own, `m<n>`. This tells which place in rustc's
control flow graph is node `n`, although rustc joins and renumbers blocks. From these places we make the program
again, with one node for each of them (`asBuilt`). For this program all of the following have to be the same:

* the control flow; the loans and where they start; which instructions invalidate and kill which loans; the uses,
  definitions and drops of variables; and what the official rules make of it: which loans are in a live lifetime at
  which points, and the errors;
* the errors according to `VP/Alpha.lean`, and those that `rustc -Zpolonius=next` prints. In one point these rules
  allow more than rustc: they take from the facts where loans are killed, and rustc has other code for this, which
  overlooks some assignments (`rustcsNext`). Here it is imitated. This only adds messages after an error: whether
  there is any error has to be the same for both;
* the errors according to both rule sets, and those that `vp-rustc` prints.

Our facts are here in the form in which rustc makes them, with own lifetimes for the parameters and the result
(`Fn.splitFacts`). For each function it is checked that `split_safe` applies to them (`Fn.splits`).

An error is a loan and the node of the illegal access. rustc prints only one of the loans for each access. If
something goes away while it is borrowed (`drop`, `storageDead`, `ret`), it does not name the loan, and prints
nothing if it has complained about the same borrow before; and the other way round (`Said.compare`).
-/
import Testing.Write
import Lean.Data.Json

namespace Testing
open Safety

/-! ## Reading what rustc wrote -/

/-- `"Mid(bb3[1])"` is `(3, 1, 1)`, `"'?12"` is `(12, 0, 0)`. -/
def atom (s : String) : Nat × Nat × Nat :=
  let ns := (s.toList.splitBy fun a b => a.isDigit == b.isDigit).filterMap fun l =>
    if l.all Char.isDigit then (String.ofList l).toNat? else none
  match ns with
  | [b, j] => (b, j, if s.contains "Mid" then 1 else 0)
  | [b] => (b, 0, 0)
  | _ => (0, 0, 99999)

def rows (dir : System.FilePath) (name : String) : IO (List (List (Nat × Nat × Nat))) := do
  let text ← IO.FS.readFile (dir / (name ++ ".facts"))
  return ((text.splitOn "\n").filter (· ≠ "")).map fun l => (l.splitOn "\t").map atom

/-- A place in rustc's control flow graph: the block, and the number of the statement in it. -/
abbrev Loc := Nat × Nat

/-- The program with one node for each place in rustc's control flow graph `locs`. Markers are variables, too, and
`marker` says where they are assigned. rustc keeps some of the jumps between nodes and removes others. The second
result has for each new node the old one. -/
def asBuilt (P : Ctx) (locs : List Loc) (marker : List (Loc × Node)) : Option (Ctx × List Node) := do
  let node := fun (l : Loc) => locs.findIdx? (· == l)
  let target := fun (n : Node) => (marker.find? (·.2 == n)).bind fun (l, _) => node l
  let before := fun ((b, j) : Loc) (k : Nat) => if j < k then none else marker.lookup (b, j - k)
  let mut code := []
  let mut old := []
  for (b, j) in locs do
    let next := node (b, j + 1)
    if let some n := before (b, j) 0 then
      code := code ++ [.assign ⟨P.vars.length + n, []⟩ .input (← next)]
      old := old ++ [n]
    else if let some n := before (b, j) 1 then
      code := code ++ [← match P.code[n]? with
        | some (.assign p (.box o) m) => (target m).map (.assign p (.box o) ·)
        | some (.assign p e _) => next.map (.assign p e ·)
        | some (.storageLive x _) => next.map (.storageLive x ·)
        | some (.storageDead x _) => next.map (.storageDead x ·)
        | some (.drop p m) => (target m).map (.drop p ·)
        | some (.goto m) => (target m).map .goto
        | some (.call d f ρ args m u) => do
          return .call d f ρ args (← target m) (← match u with | some u => (target u).map some | none => some none)
        | some (.switch o cases other) => do
          return .switch o (← cases.mapM fun (n, a) => do return (n, ← target a)) (← target other)
        | some (.test p yes no) => do return .test p (← target yes) (← target no)
        | some .ret => some .ret
        | some .resume => some .resume
        | some .unreachable => some .unreachable
        | none => none]
      old := old ++ [n]
    else
      let n := (before (b, j) 2).getD 0
      let m ← if (b, j) = (0, 0) then some 0 else (P.code[n]?.map Instr.succs).bind List.head?
      code := code ++ [.goto (← target m)]
      old := old ++ [n]
  return ({ P with F := { P.F with locals := P.F.locals ++ P.code.map fun _ => .int, code } }, old)

/-- The lifetimes in the code. Not all of them are in `Fn.regions`: a lifetime parameter can be without use. -/
def codeRegions (F : Fn) : List Region := F.code.flatMap fun
  | .assign _ (.ref r _ _) _ => [r]
  | .assign _ (.make e) _ => expr e
  | .call _ _ ρ _ _ _ => ρ
  | _ => []
where expr : Expr → List Region
  | .op _ => []
  | .pair a b => expr a ++ expr b
  | .left a u => expr a ++ u.regions
  | .right t b => t.regions ++ expr b

/-- New lifetimes for the parameters and the result, as rustc makes them: the function for `Fn.splitFacts`. -/
def withOwn (style : Style) (P : Ctx) : Ctx := Id.run do
  let mut next := bound (P.F.regions P.K ++ codeRegions P.F)
  let mut types := []
  let mut own := []
  for t in P.F.sig.output :: P.F.sig.inputs do
    let (t', n) := Ty.renumber style t next
    types := types ++ [t']
    own := own ++ (t'.regions.zip t.regions).eraseDups
    next := n
  return { P with F := { P.F with sig := { P.F.sig with output := types.headD .int, inputs := types.tail } }, own }

/-- What is compared: lists of numbers, by name. Points are numbered as in `Safety/Facts.lean`. -/
abbrev Summary := List (String × List (List Nat))

def tidy (l : List (List Nat)) : List (List Nat) :=
  let l := l.mergeSort fun a b => !(compare b a).isLT
  l.foldr (fun a r => if r.head? == some a then r else a :: r) []

/-- The errors `(loan, point)` of the official rules, and all pairs of a loan and a point where it is in a live
lifetime: these are the errors if everything is illegal everywhere. At last the points where lifetimes of the signature
have relations that are not declared, with the number of these relations: rustc numbers the lifetimes in its own way. -/
def judge (f : VP.Facts) : Option (List (List Nat) × List (List Nat) × List (List Nat)) := do
  let errors ← VP.check f
  let all := VP.Sanity.tab2 ((List.range f.nPoints).flatMap fun p => (List.range f.nLoans).map (p, ·))
  let live ← VP.check { f with loan_invalidated_at := all }
  let out (o : VP.Output) := o.loanErrors.toList.map fun (l, p) => [l, p]
  let undeclared := errors.subsetErrors.toList.eraseDups.map fun (_, _, p) => p
  return (out errors, out live, undeclared.eraseDups.map fun p => [p, undeclared.count p])

/-- The errors `(loan, point)` as loans and nodes of the first program, and whether something goes away there. -/
def named (P : Ctx) (old : List Node) (errors : Array (Nat × Nat)) : List (Node × Node × Bool) :=
  errors.toList.map fun (l, p) =>
    let gone := P.code[p / 2]? matches some (.drop ..) | some (.storageDead ..) | some .ret | some .resume
    (old.getD l 999999, old.getD (p / 2) 999999, gone)

/-- The errors according to `VP/Alpha.lean`, if loans are only killed where `-Zpolonius=next` does it
(`rustc_borrowck/src/dataflow.rs`, `Borrows`). An assignment kills the loans of the place that it changes, but there
this is missing for the results of calls, and for borrows that rustc ignores because they are behind a shared
reference. The facts have both (`polonius/legacy/loan_kills.rs`). -/
def rustcsNext (P : Ctx) (kind : Nat) : Option (Array (Nat × Nat)) :=
  let overlooked := fun (p : Nat) => match P.code[p / 2]? with
    | some (.assign _ (.box _) _) | some (.call ..) => true
    | some (.assign _ (.ref ..) _) => (P.loan (p / 2)).isNone
    | _ => false
  let killed := (Rows.loanKilledAt P.K P.F).filter fun (_, p) => !overlooked p
  let all := (P.nodes.flatMap fun (n, _) => P.loans.map fun (l, _) => (l, start n)).toArray
  VP.Alpha.keep? { likeRustc P kind with loan_killed_at := VP.Sanity.tab2 killed } (brokenDirections P kind) all

/-- What we say about a program. The errors are those of `VP/Alpha.lean`, and those of both rule sets. -/
structure Ours where
  facts : Summary
  next : List (Node × Node × Bool)
  common : List (Node × Node × Bool)
  /-- `VP/Alpha.lean` finds no error although rustc does, or the other way round. -/
  otherAnswer : Bool
  /-- Lifetimes of the signature have relations that are not declared. -/
  undeclared : Bool
  /-- The answer of `VP/Alpha.lean` is another one without own lifetimes for parameters. -/
  simpler : Bool

open VP.Sanity in
/-- What we say about the program, and what rustc's facts say. -/
def both (style : Style) (P : Ctx) (dir : System.FilePath) (kind : Nat) : IO (Except String (Ours × Summary)) := do
  let row1 := fun n => return (← rows dir n).filterMap fun | [a] => some a.1 | _ => none
  let row2 := fun n => return (← rows dir n).filterMap fun | [a, b] => some (a, b) | _ => none
  let row3 := fun n => return (← rows dir n).filterMap fun | [a, b, c] => some (a, b, c) | _ => none
  let issued : List _ ← row3 "loan_issued_at"
  let killed : List _ ← row2 "loan_killed_at"
  let invalidated : List _ ← row2 "loan_invalidated_at"
  let edges : List _ ← row2 "cfg_edge"
  let subsets : List _ ← row3 "subset_base"
  let used : List _ ← row2 "var_used_at"
  let defined : List _ ← row2 "var_defined_at"
  let dropped : List _ ← row2 "var_dropped_at"
  let useOf : List _ ← row2 "use_of_var_derefs_origin"
  let dropOf : List _ ← row2 "drop_of_var_derefs_origin"
  let universal : List _ ← row1 "universal_region"
  let known : List _ ← row2 "known_placeholder_subset"
  let locs := (tidy (edges.flatMap fun ((b, j, _), (b', j', _)) => [[b, j], [b', j']])).filterMap fun
    | [b, j] => some (b, j)
    | _ => none
  -- local 0 is the result, then come the parameters, the parameter `c`, our other variables and at last the markers
  let v := P.vars.length
  let params := P.F.sig.inputs.length
  let mine := fun (j : Nat) => if j ≤ params then some j else if j = params + 1 then none else some (j - 1)
  let some (Q, old) := asBuilt P locs (defined.filterMap fun (x, (b, j, _)) =>
      if x.1 ≥ 1 + v then some ((b, j), x.1 - 1 - v) else none)
    | return .error "rustc's control flow graph is not as expected"
  let simple := Q
  let Q := withOwn style Q
  -- `split_safe` is about these facts
  unless Q.F.splits Q.K Q.own ∧ Q.F.map (declaredAs Q.own) = simple.F do return .error "wrong lifetimes for parameters"
  let point := fun ((b, j, m) : Nat × Nat × Nat) => 2 * (locs.findIdx? (· == (b, j))).getD 499999 + m
  let nodes := issued.map fun (_, l, p) => (l.1, point p / 2)
  let loan := fun (l : Nat × Nat × Nat) => (nodes.lookup l.1).getD 499999
  let regions := subsets.flatMap (fun (a, b, _) => [a.1, b.1]) ++ issued.map (·.1.1) ++ useOf.map (·.2.1) ++
    dropOf.map (·.2.1) ++ universal ++ known.flatMap fun (a, b) => [a.1, b.1]
  let vars := [useOf.map (·.1.1), dropOf.map (·.1.1), used.map (·.1.1), defined.map (·.1.1), dropped.map (·.1.1)]
  let f : VP.Facts := {
    nPoints := 2 * locs.length, nOrigins := bound regions, nLoans := locs.length, nVars := bound vars.flatten
    nPaths := 0
    loan_issued_at := tab3 (issued.map fun (r, l, p) => (r.1, loan l, point p))
    universal_region := tab1 universal
    cfg_edge := tab2 (edges.map fun (p, q) => (point p, point q))
    loan_killed_at := tab2 (killed.map fun (l, p) => (loan l, point p))
    subset_base := tab3 (subsets.map fun (a, b, p) => (a.1, b.1, point p))
    subset_everywhere := tab2 []
    loan_invalidated_at := tab2 (invalidated.map fun (p, l) => (point p, loan l))
    var_used_at := tab2 (used.map fun (x, p) => (x.1, point p))
    var_defined_at := tab2 (defined.map fun (x, p) => (x.1, point p))
    var_dropped_at := tab2 (dropped.map fun (x, p) => (x.1, point p))
    use_of_var_derefs_origin := tab2 (useOf.map fun (x, r) => (x.1, r.1))
    drop_of_var_derefs_origin := tab2 (dropOf.map fun (x, r) => (x.1, r.1))
    child_path := tab2 [], path_is_var := tab2 [], path_assigned_at_base := tab2 []
    path_moved_at_base := tab2 [], path_accessed_at_base := tab2 []
    known_placeholder_subset := tab2 (known.map fun (a, b) => (a.1, b.1)), placeholder := tab2 [] }
  let some (errors, live, undeclared) := judge f | return .error "the checker does not answer on rustc's facts"
  let some (errors', live', undeclared') := judge (likeRustc Q kind) | return .error "no answer"
  let some { next := exact, both := common, .. } := verdict Q kind true | return .error "no answer from both rule sets"
  let some alpha := rustcsNext Q kind | return .error "no answer from Polonius next"
  let pairs := fun (l : List (Nat × Nat)) => l.map fun (a, b) => [a, b]
  let var := fun (l : List ((Nat × Nat × Nat) × (Nat × Nat × Nat))) =>
    l.filterMap fun (x, p) => (mine x.1).map ([·, point p])
  let ours : Summary := [("control flow", pairs (Rows.cfgEdge Q.F)), ("loans", Q.loans.map fun (l, _) => [l]),
    ("invalidated", pairs (Rows.loanInvalidatedAt Q.K Q.F)), ("killed", pairs (Rows.loanKilledAt Q.K Q.F)),
    ("used", pairs (Rows.varAt Q.F Instr.uses)), ("defined", pairs (Rows.varAt Q.F Instr.defs)),
    ("dropped", pairs (Rows.varAt Q.F Instr.drops)), ("drop needs", []), ("live loans", live'), ("errors", errors'),
    ("undeclared", undeclared')]
  let rustcs : Summary := [("control flow", edges.map fun (p, q) => [point p, point q]),
    ("loans", issued.map fun (_, l, _) => [loan l]),
    ("invalidated", invalidated.map fun (p, l) => [point p, loan l]),
    ("killed", killed.map fun (l, p) => [loan l, point p]),
    ("used", var used), ("defined", var defined), ("dropped", var dropped),
    ("drop needs", dropOf.map fun (x, r) => [x.1, r.1]), ("live loans", live), ("errors", errors),
    ("undeclared", undeclared)]
  let said : Ours := {
    facts := ours.map fun (n, l) => (n, tidy l)
    next := named Q old alpha
    common := named Q old common
    otherAnswer := exact.isEmpty != alpha.isEmpty
    undeclared := !undeclared'.isEmpty
    simpler := ((verdict simple kind true).map (·.next.isEmpty)) != some exact.isEmpty }
  return .ok (said, rustcs.map fun (n, l) => (n, tidy l))

/-- For each line of the emitted file the number of the function, and the node if the line has one. -/
def sourceLines (text : String) : Array (Nat × Option Nat) := Id.run do
  let number := fun (s : String) => ((s.toList.dropWhile (!·.isDigit)).takeWhile Char.isDigit).foldl
    (fun n c => 10 * n + (c.toNat - 48)) 0
  let mut program := 0
  let mut out := #[(0, none)]
  for line in text.splitOn "\n" do
    if line.startsWith "#[custom_mir" then program := number ((line.splitOn " fn ").getD 1 "")
    out := out.push (program, if line.startsWith "  b" then some (number line) else none)
  return out

/-- An instruction uses the variable that it assigns, as in `x = x`. rustc does not make such MIR, it takes a
temporary variable. If it is written by hand, then `-Zpolonius=next` and today's borrow checker overlook the use
(`compute_use_live_points_for` in `type_check/liveness/trace.rs`), but the facts have it. -/
def usesAndDefines (P : Ctx) : Bool :=
  P.code.any fun i => i.uses.any fun x => i.defs.contains x && !(P.ty x).regions.isEmpty

/-- What a compiler said. -/
structure Said where
  /-- `(function, loan, node)` -/
  errors : List (Nat × Node × Node) := []
  /-- `(function, node)`: something goes away there while it is borrowed. -/
  gone : List (Nat × Node) := []
  /-- These functions return a reference to one of their variables. The message does not say where they end. -/
  returned : List Nat := []
  /-- In these functions a lifetime of the signature has to outlive another one, but this is not declared. -/
  undeclared : List Nat := []
  /-- The compiler crashed on these functions. -/
  crashed : List Nat := []

/-- Reads a compiler's messages. `none`: it was killed, so we cannot tell which messages are missing. -/
def messages (dir : System.FilePath) (name : String) (lines : Array (Nat × Option Nat)) : IO (Option Said) := do
  let source := lines.map fun (f, n) => n.map (f, ·)
  let status := (← IO.FS.readFile (dir / (name ++ ".status"))).trimAscii.toString
  if !["0", "1", "101"].contains status then return none
  let mut said : Said := {}
  for line in (← IO.FS.readFile (dir / (name ++ ".log"))).splitOn "\n" do
    if let [_, after] := line.splitOn "borrow-checking `f" then
      said := { said with crashed := (after.takeWhile Char.isDigit).toString.toNat! :: said.crashed }
    unless line.startsWith "{" do continue
    let bad {α : Type} : IO α := throw (.userError s!"not understood: {line.take 600}")
    let .ok message := Lean.Json.parse line | bad
    let text := (message.getObjValAs? String "message").toOption.getD ""
    let code := ((message.getObjVal? "code").bind (·.getObjValAs? String "code")).toOption.getD ""
    if code = "" ∧ text ≠ "lifetime may not live long enough" then continue
    -- use of something that was moved or has no value: this is another check
    if ["E0381", "E0382"].contains code then continue
    let .ok spans := message.getObjValAs? (Array Lean.Json) "spans" | bad
    let mut places := []
    if code = "" ∨ code = "E0521" then
      for span in spans do
        let .ok first := span.getObjValAs? Bool "is_primary" | bad
        let .ok l := span.getObjValAs? Nat "line_start" | bad
        if first then said := { said with undeclared := (lines[l]?.getD (0, none)).1 :: said.undeclared }
      continue
    for span in spans do
      let .ok first := span.getObjValAs? Bool "is_primary" | bad
      let .ok l := span.getObjValAs? Nat "line_start" | bad
      let label := (span.getObjValAs? String "label").toOption.getD ""
      places := places ++ [(first, label, (source[l]?).join)]
    let find := fun (labels : List String) => (places.find? fun (_, label, _) => labels.any (label.startsWith ·)).bind (·.2.2)
    if code = "E0716" then
      let some at_ := find ["temporary value is freed"] | bad
      said := { said with gone := at_ :: said.gone }
    else if code = "E0597" then
      let some at_ := (places.find? fun (_, label, _) => label.endsWith "dropped here while still borrowed").bind (·.2.2) | bad
      said := { said with gone := at_ :: said.gone }
    else if code = "E0515" then
      let some (f, _) := (places.find? (·.1)).bind (·.2.2) | bad
      said := { said with returned := f :: said.returned }
    else
      unless ["E0499", "E0502", "E0503", "E0505", "E0506"].contains code do bad
      let some (k, n) := (places.find? (·.1)).bind (·.2.2) | bad
      let some (k', l) := ((places.filter (!·.1)).find? fun (_, label, _) =>
          ["first mutable borrow occurs", "immutable borrow occurs", "mutable borrow occurs", "value is borrowed",
            "borrow of value occurs"].any (label.startsWith ·)).bind (·.2.2) <|>
        find ["value was mutably borrowed here in the previous iteration"] | bad
      if k ≠ k' then bad
      said := { said with errors := (k, l, n) :: said.errors }
  return some said

/-- The nodes with errors in function `k`: ours, and those that the compiler confirms. An error of the compiler that we
do not have is added with its loan, so that both are the same only if everything agrees. -/
def Said.compare (said : Said) (k : Nat) (P : Ctx) (ours : List (Node × Node × Bool)) : List (List Nat) × List (List Nat) :=
  let atEnd := fun (n : Node) => P.code[n]? matches some .ret | some .resume
  let whole := fun (n : Node) => P.code[n]? matches some (.assign _ (.ref _ _ ⟨_, []⟩) _)
  -- a returned reference to something that went away; the message does not say where
  let returned := said.returned.contains k
  let errors := (said.errors.filter (·.1 == k)).map (·.2)
  let gone := (said.gone.filter (·.1 == k)).map (·.2)
  -- the compiler has complained that something goes away while it is borrowed at `l`
  let complained := fun (l : Node) => ours.any fun (l', n, g) => g && l == l' && gone.contains n
  let ends := ((gone.filter fun n => atEnd n && gone.count n > ours.countP fun (_, m, g) => g && m == n).map fun n => [n, 999999]) ++
    if returned && !ours.any (·.2.2) then [[888888]] else []
  -- Then it says nothing about other errors of the same borrow, if this is one of a whole variable
  -- (`access_place_error_reported` in `lib.rs`).
  let silent := fun (n : Node) => whole n &&
    (complained n || returned && ours.any (fun (l, _, g) => g && l == n))
  let confirmed := ours.filter fun (l, n, g) =>
    -- a function has several ends if it can panic; `silent` is also true for them
    if g then gone.contains n || errors.any (·.2 == l) || complained l || returned || atEnd n && silent l
    else errors.contains (l, n) || silent n
  let extra := (errors.filter fun (l, n) => !ours.contains (l, n, false)).map (fun (l, n) => [n, l]) ++
    ((gone.filter fun n => !atEnd n && !ours.any fun (_, m, g) => g && m == n).map fun n => [n, 999999]) ++ ends
  (tidy (ours.map fun (_, n, _) => [n]), tidy (confirmed.map (fun (_, n, _) => [n]) ++ extra))

end Testing
open Safety Testing

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", seed, count] =>
    IO.println "#![feature(custom_mir, core_intrinsics)]\n#![allow(warnings, internal_features)]"
    IO.println "use core::intrinsics::mir::*;"
    IO.println "#[derive(Clone, Copy)] #[repr(i32)] pub enum E<A, B> { L(A), R(B) }"
    for ((K, style), k) in (programs seed.toNat! count.toNat!).zipIdx do IO.print (emit K style k)
    return 0
  | "compare" :: seed :: count :: dir :: kind =>
    let kind := (kind.head?.map String.toNat!).getD 0
    let dir := System.FilePath.mk dir
    let source := sourceLines (← IO.FS.readFile (dir / "p.rs"))
    let next ← messages dir "next" source
    let vp ← messages dir "vp" source
    let mut counts : List (String × Nat) := ["functions", "the same", "different", "no facts, rustc crashed",
      "no messages from Polonius next", "not compared with Polonius next", "no messages from vp rustc", "without errors for vp rustc",
      "accepted only by the official rules", "accepted only by Polonius next",
      "not the same errors for both rule sets", "accepted by only one of Alpha and Polonius next",
      "accepted by Alpha only without own lifetimes"].map (·, 0)
    let add := fun (n : String) (k : Nat) (l : List (String × Nat)) =>
      if l.any (·.1 == n) then l.map fun (m, t) => if m == n then (m, t + k) else (m, t) else l ++ [(n, k)]
    let mut shown := 0
    let functions := (programs seed.toNat! count.toNat!).zipIdx.flatMap fun ((K, style), k) =>
      (K.zipIdx.filter (!isPanic ·.1)).map fun (F, i) => (K, style, k, F, 10 * k + i)
    for (K, style, number, F, k) in functions do
      let P : Ctx := { K, F }
      counts := add "functions" 1 counts
      let facts := dir / "facts" / s!"f{k}"
      unless ← facts.pathExists do counts := add "no facts, rustc crashed" 1 counts; continue
      match ← both style P facts kind with
      | .error e => IO.println s!"f{k}: {e}"; return 1
      | .ok (ours, rustcs) =>
        let mut pairs := ours.facts.zip rustcs |>.map fun ((name, l), (_, r)) => (name, l, r)
        for (name, said, errors) in [("Polonius next", next, ours.next), ("vp rustc", vp, ours.common)] do
          match said with
          | some said =>
            if said.crashed.contains k then counts := add s!"no messages from {name}" 1 counts
            else if name = "Polonius next" ∧ usesAndDefines P then counts := add "not compared with Polonius next" 1 counts
            else
              let (l, r) := said.compare k P errors
              pairs := pairs ++ [(s!"errors of {name}", l, r)]
          | none => counts := add s!"no messages from {name}" 1 counts
        if let some said := vp then
          unless said.crashed.contains k do
            pairs := pairs ++ [("undeclared for vp rustc", if ours.undeclared then [[k]] else [], if said.undeclared.contains k then [[k]] else [])]
        let official := ((ours.facts.lookup "errors").getD []).isEmpty
        if ours.common.isEmpty then counts := add "without errors for vp rustc" 1 counts
        if official && !ours.next.isEmpty then counts := add "accepted only by the official rules" 1 counts
        if !official && ours.next.isEmpty then counts := add "accepted only by Polonius next" 1 counts
        let official := ((ours.facts.lookup "errors").getD []).length
        if official ≠ ours.common.length ∨ ours.next.length ≠ ours.common.length then
          counts := add "not the same errors for both rule sets" 1 counts
        if ours.otherAnswer then counts := add "accepted by only one of Alpha and Polonius next" 1 counts
        if ours.simpler then counts := add "accepted by Alpha only without own lifetimes" 1 counts
        let mut same := !ours.otherAnswer
        for (name, l, r) in pairs do
          counts := add name l.length counts
          if l != r then
            same := false
            if shown < 3 then
              IO.println s!"f{k}, {name}: only here {l.filter (!r.contains ·)}, only rustc {r.filter (!l.contains ·)}"
        if !same then
          if shown < 3 then IO.println (emit K style number)
          shown := shown + 1
        counts := add (if same then "the same" else "different") 1 counts
    IO.println (" ".intercalate (counts.map fun (n, k) => s!"{n.replace " " "-"} {k}"))
    return if shown = 0 then 0 else 1
  | _ => return 2
