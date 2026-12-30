/-
`outlinetest FACTS.vpb OUTLINES.vpo [--mutate N [SEED]]`

Both files hold the same functions in the same order: their official facts, and the outlines that
rustc made for them, each as the number of its words and then the words.

* Does every outline describe its function? (`OutlineTest.describes`, proved to be exact.)
* Does the quick check accept a function in which the full checker finds errors? If the outline
  describes the function, this contradicts the theorem about the quick check. But the errors may be
  conditions that the outline lists: then the function has to be a closure, and its creator has to
  fulfil them.
* Which functions without errors does it not accept, and why?

With `--mutate`: the second question after N random changes of outlines, and after N of facts.
-/
import VP.Bundle
import VP.Check
import VP.Quick
import VP.OutlineTest

open VP

/-! ## One function -/

structure Fn where
  name : String
  facts : Facts
  outline : Outline
deriving Inhabited

inductive Verdict where
  | fine | moveErrors | conditions | errors | malformed
deriving BEq

/-- Are these all conditions of the outline with the words `w`: that universal region `a` outlives `b`? -/
def areConditions (w : Array Nat) (pairs : Std.HashSet (Nat × Nat)) : Bool :=
  let numbers := (List.range (min (OutlineTest.rows w 2) w.size)).foldl
    (fun s j => s.insert (OutlineTest.cell w 2 2 j 0) j) (∅ : Std.HashMap Nat Nat)
  let ends g r := if g = 0 then OutlineTest.cell w 1 4 r 1 else rd w (OutlineTest.cell w 11 2 g 0 + r)
  pairs.all fun (a, b) =>
    match numbers[a]?, numbers[b]? with
    | some i, some j => (ends (j / 32) a).testBit (j % 32) && !(OutlineTest.known w (j / 32) i).testBit (j % 32)
    | _, _ => false

/-- What the full checker finds. The quick check does not look at moves. -/
def verdict (c : Outline) (f : Facts) : Verdict :=
  match check f with
  | none => .malformed
  | some r =>
    if !r.loanErrors.isEmpty then .errors
    else if !r.subsetErrors.isEmpty then
      -- the same pairs again at every point
      let pairs := r.subsetErrors.foldl (fun s (a, b, _) => s.insert (a, b)) (∅ : Std.HashSet (Nat × Nat))
      if areConditions (OutlineTest.words c) pairs then .conditions else .errors
    else if r.moveErrors.isEmpty then .fine else .moveErrors

/-- The fields of `Describes` that do not hold. -/
def failing (c : Outline) (f : Facts) : List String :=
  ((OutlineTest.fields c f).filter (!·.2)).map (·.1)

/-- The first part of the quick check that says no. -/
def reason (c : Outline) : String := Id.run do
  let b := c.bytes
  let t := Quick.tables b
  if !Quick.edgesOk b t.tE t.tR t.tI 0 t.nE then return "edges"
  if !Quick.universalsOk b t.tU t.tR true 0 t.nU then return "universal regions"
  if t.nU > 32 && !((t.nU - 1) >>> 5 < t.nG && Quick.groupsOk b t true 1 t.nG) then
    return "groups of universal regions"
  if t.nN == 0 then return "size"
  if Quick.rd b 15 == 0 || !Quick.blocksOk b t.tB 0 t.nB (Quick.rd b t.tB) then return "blocks"
  if !Quick.holdersOk b t t.tX t.tR 0 t.nX then return "holders"
  for l in [0:c.loans] do
    if !Quick.loansOk b t t.tN t.tR l.toUInt64 (l.toUInt64 + 1) then
      if !(c.flags (c.loanRegion l)).testBit 0 then return "region of a loan without its flag"
      let s := (c.scopeFrom l).toUInt64
      let e := (c.scopeTo l).toUInt64
      if !Quick.inOrder b t.tI s e 0 then return "order of a scope"
      if !Quick.noneIn b t s e (c.conflictFrom l).toUInt64 (c.conflictTo l).toUInt64 then
        return "conflict in the scope of a loan"
      return "scope of a loan"
  return "?"

/-! ## Random changes -/

/-- A random number below `n`, by George Marsaglia's xorshift. -/
def random (state : IO.Ref UInt64) (n : Nat) : IO Nat := do
  let s ← state.get
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  state.set s
  return ((s >>> 11) % n.toUInt64).toNat

/-- The four bytes of a word. -/
def wordBytes (v : Nat) : ByteArray :=
  ⟨#[v.toUInt8, (v / 256).toUInt8, (v / 65536).toUInt8, (v / 16777216).toUInt8]⟩

/-- `b` with `new` instead of the bytes from `i` to `j`. -/
def splice (b : ByteArray) (i j : Nat) (new : ByteArray) : ByteArray :=
  b.extract 0 i ++ new ++ b.extract j b.size

/-- Is word `i` a set of universal regions? -/
def isSet (c : Outline) (i : Nat) : Bool :=
  (c.start 1 ≤ i && i < c.start 1 + 4 * c.rows 1 && (i - c.start 1) % 4 == 1) ||
  (c.start 2 ≤ i && i < c.start 2 + 2 * c.rows 2 && (i - c.start 2) % 2 == 1) ||
  (1 < c.groups && c.endsAt 1 ≤ i)

/-- Changes one word. Ends of ranges do not get very large, as `accept` would go through all numbers
up to there. -/
def changeOutline (random : Nat → IO Nat) (c : Outline) : IO Outline := do
  let b := c.bytes
  let n := b.size / 4
  let i ← random n
  let bits := if isSet c i then 32 else 14
  let old := Bundle.word b i
  let new ← match ← random 7 with
    | 0 => pure 0
    | 1 => pure (old + 1)
    | 2 => pure (old - 1)
    | 3 => return ⟨splice b (4 * i) (4 * i + 4) (wordBytes (old ^^^ (1 <<< (← random bits))))⟩
    | 4 => pure (Bundle.word b (← random n))
    | 5 => pure (old + 2 + (← random 10))
    | _ => random (1 <<< bits)
  return ⟨splice b (4 * i) (4 * i + 4) (wordBytes new)⟩

/-- A table of facts: how many ids there are for each column, and how to get at it. -/
structure Table where
  columns : List (Facts → Nat)
  get : Facts → ByteArray
  set : Facts → ByteArray → Facts
deriving Inhabited

open Facts in
def tables : Array Table := #[
  ⟨[nOrigins, nLoans, nPoints], (·.loan_issued_at.bytes), ({ · with loan_issued_at := ⟨·⟩ })⟩,
  ⟨[nOrigins], (·.universal_region.bytes), ({ · with universal_region := ⟨·⟩ })⟩,
  ⟨[nPoints, nPoints], (·.cfg_edge.bytes), ({ · with cfg_edge := ⟨·⟩ })⟩,
  ⟨[nLoans, nPoints], (·.loan_killed_at.bytes), ({ · with loan_killed_at := ⟨·⟩ })⟩,
  ⟨[nOrigins, nOrigins, nPoints], (·.subset_base.bytes), ({ · with subset_base := ⟨·⟩ })⟩,
  ⟨[nOrigins, nOrigins], (·.subset_everywhere.bytes), ({ · with subset_everywhere := ⟨·⟩ })⟩,
  ⟨[nPoints, nLoans], (·.loan_invalidated_at.bytes), ({ · with loan_invalidated_at := ⟨·⟩ })⟩,
  ⟨[nVars, nPoints], (·.var_used_at.bytes), ({ · with var_used_at := ⟨·⟩ })⟩,
  ⟨[nVars, nPoints], (·.var_defined_at.bytes), ({ · with var_defined_at := ⟨·⟩ })⟩,
  ⟨[nVars, nPoints], (·.var_dropped_at.bytes), ({ · with var_dropped_at := ⟨·⟩ })⟩,
  ⟨[nVars, nOrigins], (·.use_of_var_derefs_origin.bytes),
    ({ · with use_of_var_derefs_origin := ⟨·⟩ })⟩,
  ⟨[nVars, nOrigins], (·.drop_of_var_derefs_origin.bytes),
    ({ · with drop_of_var_derefs_origin := ⟨·⟩ })⟩,
  ⟨[nPaths, nPaths], (·.child_path.bytes), ({ · with child_path := ⟨·⟩ })⟩,
  ⟨[nPaths, nVars], (·.path_is_var.bytes), ({ · with path_is_var := ⟨·⟩ })⟩,
  ⟨[nPaths, nPoints], (·.path_assigned_at_base.bytes), ({ · with path_assigned_at_base := ⟨·⟩ })⟩,
  ⟨[nPaths, nPoints], (·.path_moved_at_base.bytes), ({ · with path_moved_at_base := ⟨·⟩ })⟩,
  ⟨[nOrigins, nOrigins], (·.known_placeholder_subset.bytes),
    ({ · with known_placeholder_subset := ⟨·⟩ })⟩]

/-- Removes a row, adds one, or changes one column of a row, all with valid ids. -/
def changeFacts (random : Nat → IO Nat) (f : Facts) : IO Facts := do
  let t := tables[← random tables.size]!
  let b := t.get f
  let size := 4 * t.columns.length
  let rows := b.size / size
  let ids := t.columns.map (· f)
  if ids.contains 0 then return f
  let kind ← random 4
  if rows == 0 || kind == 0 then
    let mut row := .empty
    for n in ids do row := row ++ wordBytes (← random n)
    return t.set f (b ++ row)
  let i := size * (← random rows)
  if kind == 1 then return t.set f (splice b i (i + size) .empty)
  let j ← random ids.length
  let row := splice (b.extract i (i + size)) (4 * j) (4 * j + 4) (wordBytes (← random ids[j]!))
  return t.set f (if kind == 2 then splice b i (i + size) row else b ++ row)

/-! ## Reports -/

/-- How often a reason was seen, and the first places. -/
structure Group where
  reason : String
  count : Nat := 1
  places : List String

def addTo (groups : List Group) (reason place : String) : List Group :=
  match groups with
  | [] => [{ reason, places := [place] }]
  | g :: gs =>
    if g.reason == reason then
      let places := if g.count < 40 then g.places ++ [place] else g.places
      { g with count := g.count + 1, places } :: gs
    else g :: addTo gs reason place

/-- Prints the groups, the largest first, each with at most `shown` places. -/
def printGroups (title : String) (shown : Nat) (groups : List Group) : IO Unit := do
  if groups.isEmpty then return
  IO.println title
  for g in groups.toArray.qsort (·.count > ·.count) do
    let more := if min shown g.places.length < g.count then ", ..." else ""
    IO.println s!"  {g.count} {g.reason}: {", ".intercalate (g.places.take shown)}{more}"

/-- Random changes. Whatever is accepted and has errors must not be described by its outline. -/
def mutate (fns : Array Fn) (n seed : Nat) : IO Bool := do
  let state ← IO.mkRef (seed.toUInt64 * 2654435769 + 88172645463325252)
  let random := random state
  let bad := fns.filter fun x => verdict x.outline x.facts == .errors
  let good := fns.filter fun x => Quick.accept x.outline true && (x.outline.loans > 0 || x.outline.groups > 0)
  let mut ok := true
  let mut accepted := 0
  let mut caught : List Group := []
  if !bad.isEmpty then
    for k in [0:n] do
      let x := bad[k % bad.size]!
      let c ← changeOutline random x.outline
      if Quick.accept c true && verdict c x.facts == .errors then
        accepted := accepted + 1
        let no := failing c x.facts
        if no.isEmpty then
          ok := false
          IO.println s!"WRONG: changed outline of {x.name} is accepted and fits (change {k})"
        else caught := addTo caught s!"{no}" x.name
    IO.println s!"{n} changed outlines of {bad.size} functions with errors: {accepted} accepted"
    printGroups "  the test says no because of" 2 caught
  let mut withErrors := 0
  let mut described := 0
  caught := []
  if !good.isEmpty then
    for k in [0:n] do
      let x := good[k % good.size]!
      let f ← changeFacts random x.facts
      let no := failing x.outline f
      if no.isEmpty then described := described + 1
      if verdict x.outline f == .errors then
        withErrors := withErrors + 1
        if no.isEmpty then
          ok := false
          IO.println s!"WRONG: changed facts of {x.name} have errors, but fit (change {k})"
        else caught := addTo caught s!"{no}" x.name
    IO.println s!"{n} changed facts of {good.size} accepted functions with loans: \
      {withErrors} with errors, {described} still described"
    printGroups "  with errors, and the test says no because of" 2 caught
  return ok

/-- The functions of both files. -/
def readAll (facts outlines : String) : IO (Array Fn) := do
  let bytes ← IO.FS.readBinFile facts
  let words ← IO.FS.readBinFile outlines
  let fail {α} (e : String) : IO α := throw (IO.userError e)
  let ((version, n), start) ← match (Bundle.header.run 0).run bytes with
    | .ok r => pure r
    | .error e => fail s!"{facts}: {e}"
  let mut pos := start
  let mut at_ := 0
  let mut fns := #[]
  for i in [0:n] do
    let ((name, f), pos') ← match ((Bundle.function version).run pos).run bytes with
      | .ok r => pure r
      | .error e => fail s!"{facts}: function {i}: {e}"
    pos := pos'
    if 4 * at_ + 4 > words.size then fail s!"{outlines}: only {i} outlines for {n} functions"
    let e := at_ + 1 + Bundle.word words at_
    if 4 * e > words.size then fail s!"{outlines}: outline {i} ends early"
    fns := fns.push { name, facts := f, outline := ⟨words.extract (4 * at_ + 4) (4 * e)⟩ }
    at_ := e
  if 4 * at_ != words.size then fail s!"{outlines}: more outlines than functions"
  return fns

/-- Kept out of line so that the work happens between the two clock reads. -/
@[noinline] def run {α : Type} (g : Unit → α) : IO α := pure (g ())

def timed {α : Type} (g : Unit → α) (sum : IO.Ref Nat) : IO α := do
  let t ← IO.monoNanosNow
  let r ← run g
  let t' ← IO.monoNanosNow
  sum.modify (· + (t' - t))
  return r

def test (fns : Array Fn) : IO Bool := do
  let time₁ ← IO.mkRef 0
  let time₂ ← IO.mkRef 0
  let time₃ ← IO.mkRef 0
  let mut described := 0
  let mut accepted := 0
  let mut conditional := 0
  let mut counts := (0, 0, 0)
  let mut wrong := 0
  let mut noError : List Group := []
  let mut error : List Group := []
  let mut unfit := 0
  for h : i in [0:fns.size] do
    let x := fns[i]
    let place := s!"{i} {x.name}"
    let no ← timed (fun _ => failing x.outline x.facts) time₁
    if no.isEmpty then described := described + 1
    else
      unfit := unfit + 1
      if unfit ≤ 20 then IO.println s!"NOT DESCRIBED: {place}: {no}"
    let a ← timed (fun _ => Quick.accept x.outline) time₂
    let a' ← timed (fun _ => a || Quick.accept x.outline true) time₂
    let v ← timed (fun _ => verdict x.outline x.facts) time₃
    if a then accepted := accepted + 1
    else if a' then conditional := conditional + 1
    let (e, m, u) := counts
    match v with
    | .errors => counts := (e + 1, m, u)
    | .moveErrors => counts := (e, m + 1, u)
    | .malformed => counts := (e, m, u + 1)
    | .fine | .conditions => pure ()
    if a' && (v == .errors || v == .malformed) || a && v == .conditions then
      wrong := wrong + 1
      IO.println s!"ACCEPTED WITH ERRORS: {place}"
    if !a' then
      if v == .errors || v == .malformed then error := addTo error (reason x.outline) place
      else noError := addTo noError (reason x.outline) place
  let (e, m, u) := counts
  IO.println s!"{fns.size} functions"
  IO.println s!"{described} are described by their outlines"
  IO.println s!"{accepted} are accepted by the quick check, {conditional} more under conditions"
  IO.println s!"{e} have errors (loans or universal regions), {m} only move errors, \
    {u} are malformed"
  IO.println s!"{wrong} are accepted although they have errors"
  printGroups "not accepted, without errors:" 40 noError
  printGroups "not accepted, with errors:" 3 error
  IO.println s!"time in us: describes {(← time₁.get) / 1000}, quick check {(← time₂.get) / 1000}, \
    full checker {(← time₃.get) / 1000}"
  return unfit == 0 && wrong == 0

def main (args : List String) : IO UInt32 := do
  let on (facts outlines : String) (go : Array Fn → IO Bool) : IO UInt32 := do
    return if ← go (← readAll facts outlines) then 0 else 1
  match args with
  | [facts, outlines] => on facts outlines test
  | facts :: outlines :: "--mutate" :: n :: seed =>
    on facts outlines fun fns => mutate fns n.toNat! ((seed.head?.bind String.toNat?).getD 1)
  | _ =>
    IO.eprintln "usage: outlinetest FACTS.vpb OUTLINES.vpo [--mutate N [SEED]]"
    return 2
