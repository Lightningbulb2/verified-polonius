/-
# Reads what `extract/translate.rs` wrote

One line for each function: its translation into `Safety/Lang.lean`, and the facts of rustc.
-/
import Safety.Main

namespace Safety.Testing

abbrev Read := StateT (List String) Option

def word : Read String := do
  match ← get with
  | [] => failure
  | t :: ts => set ts; return t
def nat : Read Nat := do match (← word).toNat? with
  | some n => return n
  | none => failure
def list {α : Type} (r : Read α) : Read (List α) := do
  let mut l := #[]
  for _ in [0:← nat] do l := l.push (← r)
  return l.toList
def pair : Read (Nat × Nat) := do return (← nat, ← nat)
def three : Read (Nat × Nat × Nat) := do return (← nat, ← nat, ← nat)

partial def ty : Read Ty := do
  match ← word with
  | "i" => return .int
  | "b" => return .box (← ty)
  | "r" => return .ref (← nat) .shr (← ty)
  | "m" => return .ref (← nat) .mut (← ty)
  | "p" => return .pair (← ty) (← ty)
  | "s" => return .sum (← ty) (← ty)
  | "n" => return .named (← nat) (← list nat) (← list nat)
  | "c" => let i ← nat; return .recur (← ty) i
  | "v" => return .var (← nat)
  | _ => failure

def place : Read Place := do
  let x ← nat
  let path ← list do match ← word with
    | "D" => return .deref
    | "F" => return .fst
    | "S" => return .snd
    | "L" => return .left
    | "R" => return .right
    | _ => failure
  return ⟨x, path.reverse⟩

def operand : Read Operand := do
  match ← word with
  | "c" => return .const (← nat)
  | "C" => return .copy (← place)
  | "M" => return .move (← place)
  | _ => failure

partial def expr : Read Expr := do
  match ← word with
  | "o" => return .op (← operand)
  | "P" => return .pair (← expr) (← expr)
  | "L" => let t ← ty; return .left (← expr) t
  | "R" => let t ← ty; return .right t (← expr)
  | _ => failure

def rvalue : Read Rvalue := do
  match ← word with
  | "e" => return .make (← expr)
  | "r" => return .ref (← nat) .shr (← place)
  | "m" => return .ref (← nat) .mut (← place)
  | "n" => let two := (← nat) = 1; return .compute (← expr) two
  | "t" => return .tag (← place) ((← list nat).map Int.ofNat)
  | "x" => return .box (← operand)
  | _ => failure

def instr : Read Instr := do
  match ← word with
  | "A" => return .assign (← place) (← rvalue) (← nat)
  | "D" => return .drop (← place) (← nat)
  | "+" => return .storageLive (← nat) (← nat)
  | "-" => return .storageDead (← nat) (← nat)
  | "G" => return .goto (← nat)
  | "S" => return .switch (← operand) ((← list pair).map fun (v, n) => (Int.ofNat v, n)) (← nat)
  | "?" => return .test (← place) (← nat) (← nat)
  | "K" => return .call (← nat) (← nat) (← list nat) (← list operand) (← nat) (← list nat).head?
  | "X" => return .ret
  | "Z" => return .resume
  | "U" => return .unreachable
  | _ => failure

def sig : Read Sig := do
  let lifetimes ← nat
  let bounds ← list pair
  let inputs ← list ty
  return { lifetimes, bounds, inputs, output := ← ty }

open VP.Sanity in
/-- `extract/translate.rs` also writes out what happens at drops. rustc has no facts for this code, as it writes it out only after
borrow checking. This adds them: the rows of `Safety/Facts.lean` for nodes, variables, lifetimes and loans that rustc does not
have. As with all changes of rustc's facts, nobody has to trust this: the theorem asks for enough rows and no error. -/
def _root_.Safety.Real.extend (r : Real) : Real :=
  let R := r.facts
  let S := r.fn.splitFacts r.context r.own
  let dS := r.fn.directions
  let new := fun p => R.nPoints ≤ p
  let borrows := ((list3 S.loan_issued_at).filter fun (_, _, p) => new p).map fun (_, l, _) => l
  -- rustc has numbers without a borrow after those of its loans
  let nodes := r.nodes ++ Array.replicate (R.nLoans - r.nodes.size) (2 ^ 40) ++ borrows.toArray
  let table := nodes.zipIdx.foldl (fun t (l, i) => t.insert l i) (∅ : Std.HashMap Nat Nat)
  let isNew := Std.HashSet.ofList borrows
  -- from these points the program goes to a new node first
  let detours := Std.HashSet.ofList (((list2 S.cfg_edge).filter fun (p, q) => !new p && new q).map (·.1))
  let used := fun (a b : VP.Rel2) => tab2 (list2 a ++ (list2 b).filter fun (x, p) => new p || R.nVars ≤ x)
  let forward := (r.fn.vars.drop R.nVars).flatMap Ty.mutRegions
  { r with
    nodes
    directions := { r.directions with
      forward_only := tab1 ((list1 r.directions.forward_only).filter (!forward.contains ·) ++ (list1 dS.forward_only).filter (R.nOrigins ≤ ·)) }
    facts := { R with
      nPoints := S.nPoints, nVars := S.nVars, nOrigins := max R.nOrigins S.nOrigins, nLoans := nodes.size
      loan_issued_at := tab3 (list3 R.loan_issued_at ++ (list3 S.loan_issued_at).filterMap fun (a, l, p) =>
        if new p then (table[l]?).map (a, ·, p) else none)
      cfg_edge := tab2 ((list2 R.cfg_edge).filter (!detours.contains ·.1) ++
        (list2 S.cfg_edge).filter fun (p, _) => new p || detours.contains p)
      loan_killed_at := tab2 (list2 R.loan_killed_at ++ (list2 S.loan_killed_at).filterMap fun (l, p) =>
        if new p || isNew.contains l then (table[l]?).map (·, p) else none)
      loan_invalidated_at := tab2 (list2 R.loan_invalidated_at ++ (list2 S.loan_invalidated_at).filterMap fun (p, l) =>
        if new p || isNew.contains l then (table[l]?).map (p, ·) else none)
      subset_base := tab3 (list3 R.subset_base ++ (list3 S.subset_base).filter fun (_, _, p) => new p)
      var_used_at := used R.var_used_at S.var_used_at
      var_defined_at := used R.var_defined_at S.var_defined_at
      var_dropped_at := used R.var_dropped_at S.var_dropped_at
      use_of_var_derefs_origin := tab2 (list2 R.use_of_var_derefs_origin ++
        (list2 S.use_of_var_derefs_origin).filter fun (x, _) => R.nVars ≤ x) } }

open VP.Sanity in
/-- A closure can need relations between lifetimes that only the function around it knows. rustc makes that function prove them
(`try_propagate_universal_region_error`). Here the closure declares them, and with the theorem they have to be proved wherever it
is called. The lifetimes below `outer` are those of the function around it, and so are those for type parameters. If a missing
relation is about one of the closure's own, then outer ones take its place: one that it outlives, or one that outlives it. -/
def _root_.Safety.Real.ask (r : Real) (outer : Nat) : Real × List (Region × Region) := Id.run do
  let some out := VP.Alpha.checkBoth r.facts r.directions | return (r, [])
  let missing := (out.subsetErrors.toList.map fun (a, b, _) => (a, b)).eraseDups
  let sig := r.fn.sig
  let outers := (List.range sig.lifetimes).filter fun a => a < outer || sig.lifetimes - r.params ≤ a
  let follows := fun (bounds : List (Region × Region)) (a b : Region) =>
    (closure (fun a => bounds.filterMap fun (x, y) => if x = a then some y else none) sig.lifetimes [a]).contains b
  let known := follows sig.bounds
  let asked := missing.flatMap fun (a, b) =>
    let below := if outers.contains a then [a] else outers.filter (known a)
    let above := if outers.contains b then [b] else outers.filter (known · b)
    let all := (below.flatMap fun a => above.map (a, ·)).filter fun (a, b) => a ≠ b
    match all.filter missing.contains with
    | [] => all
    | l => l
  -- without those that follow from the others
  let asked := asked.eraseDups.foldr (init := asked.eraseDups) fun (a, b) all =>
    let others := all.filter (· ≠ (a, b))
    if follows (sig.bounds ++ others) a b then others else all
  return ({ r with
    fn := { r.fn with sig := { sig with bounds := sig.bounds ++ asked } }
    facts := { r.facts with known_placeholder_subset := tab2 (list2 r.facts.known_placeholder_subset ++ asked) } }, asked)

open VP.Sanity in
/-- The tables about moves are left out: the theorem does not need them. -/
def function : Read Real := do
  let fn : Fn := { sig := ← sig, locals := ← list ty, code := ← list instr }
  let params ← nat
  let own ← list pair
  let sigs ← list sig
  let nodes ← list nat
  let nPoints ← nat
  let nOrigins ← nat
  let nLoans ← nat
  let nVars ← nat
  let facts : VP.Facts := {
    nPoints, nOrigins, nLoans, nVars
    nPaths := 0
    loan_issued_at := tab3 (← list three)
    universal_region := tab1 (← list nat)
    cfg_edge := tab2 (← list pair)
    loan_killed_at := tab2 (← list pair)
    subset_base := tab3 (← list three)
    subset_everywhere := tab2 (← list pair)
    loan_invalidated_at := tab2 (← list pair)
    var_used_at := tab2 (← list pair)
    var_defined_at := tab2 (← list pair)
    var_dropped_at := tab2 (← list pair)
    use_of_var_derefs_origin := tab2 (← list pair)
    drop_of_var_derefs_origin := tab2 (← list pair)
    placeholder := tab2 (← list pair)
    known_placeholder_subset := tab2 fn.sig.bounds
    child_path := tab2 []
    path_is_var := tab2 []
    path_assigned_at_base := tab2 []
    path_moved_at_base := tab2 []
    path_accessed_at_base := tab2 [] }
  let directions := { forward_only := tab1 (← list nat), backward_only := tab1 [] }
  let real : Real := { fn, params, sigs, own, facts, directions, nodes := nodes.toArray }
  return if 2 * fn.code.length = nPoints then real else real.extend

/-- The text after `"field":"` up to the end of the string. -/
def field (line name : String) : String :=
  match line.splitOn s!"\"{name}\":\"" with
  | _ :: rest :: _ => (rest.splitOn "\"").headD ""
  | _ => ""

/-- The function in a line, or `none` if it was not translated. -/
def readFunction (line : String) : Option Real :=
  match function (((field line "code").splitOn " ").filter (· ≠ "")) with
  | some (r, []) => some r
  | _ => none

end Safety.Testing
