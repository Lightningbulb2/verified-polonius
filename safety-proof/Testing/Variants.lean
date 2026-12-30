/-
Wrong versions of the check in `Safety/Variants.lean`, to test the tests. Each of them forgets one thing. Then there are
programs that pass the check and look into the wrong variant of an enum, get to `unreachable`, or give a variable storage twice,
and `fuzz` should find one.
-/
import Safety.Variants
import Testing.Gaps
import Testing.Random

namespace Testing
open Safety

def variantVersions : Nat := 23

/-- `Found.allows`, with a mistake: something is not looked at. -/
def allowsWrong (version : Nat) (k : Found) (i : Instr) : Bool :=
  match version, i with
  | 1, .unreachable | 2, .storageLive .. | 3, .drop .. | 4, .switch .. | 5, .call .. => true
  | 6, .assign d _ _ => k.way d
  | 7, .assign d e _ => k.allows i || e.places.all k.way && d.path ≠ []
  | _, _ => k.allows i

/-- `Found.after`, with a mistake. -/
def afterWrong' (version : Nat) (k : Found) (i : Instr) : List (Node × Found) :=
  let keep := fun (ps : List Place) => (k.after i).map fun (n, h) =>
    (n, k.ways.foldl (fun h w => if ps.any (w.within ·) then h.add w else h) h)
  match version, i with
  -- an enum is still in the same variant after it was assigned, or borrowed with `&mut`, or after a call that returned it
  | 8, .assign d _ _ => keep [d]
  | 9, .assign _ (.ref _ .mut p) _ => keep [p]
  | 10, .call d .. => keep [⟨d, []⟩]
  -- only the enum itself is looked at, but not enums in what is assigned or borrowed
  | 11, .assign d e _ =>
    let ps := d :: match e with | .ref _ .mut p => [p] | _ => []
    (k.after i).map fun (n, h) => (n, k.ways.foldl (fun h w =>
      if ps.any fun p => w.within p && w.path.length > p.path.length + 1 then h.add w else h) h)
  -- the number of a variant is still right after another instruction
  | 12, .assign ⟨_, []⟩ (.tag ..) _ | 12, .switch .. | 12, .goto _ => k.after i
  | 12, _ => (k.after i).map fun (n, h) => (n, { h with tag := k.tag })
  -- where several variants lead to the same node, only the first or the last one counts
  | 13, .switch _ cases other | 14, .switch _ cases other =>
    match k.branches i with
    | none => k.after i
    | some b => (other :: cases.map (·.2)).eraseDups.filterMap fun m =>
      let ways := (b.targets.filter (·.1 == m)).map fun (_, j) => b.place.variant b.variants j
      (if version = 13 then ways.head? else ways.getLast?).map fun w => (m, { k with tag := none }.add w)
  -- the program does not get to `other`, or only there for the last variant
  | 15, .switch _ cases _ => (k.after i).filter fun (m, _) => cases.any (·.2 = m)
  | 16, .switch _ cases other =>
    match k.branches i with
    | none => k.after i
    | some b => cases.zipIdx.map (fun ((_, m), j) => (m, { k with tag := none }.add (b.place.variant b.variants j))) ++
      [(other, { k with tag := none }.add (b.place.variant b.variants (b.variants - 1)))]
  -- after a test it is the variant in both cases, or if both cases go on at the same node
  | 17, .test p yes no => [(yes, { k with tag := none }.add p), (no, { k with tag := none }.add p)]
  | 18, .test p yes no => if yes = no then [(yes, { k with tag := none }.add p)] else k.after i
  -- there is no storage after `storageLive`
  | 19, .storageLive _ n => [(n, { k with tag := none })]
  | _, _ => k.after i

/-- Two ways lead to a node: `Found.join`, with a mistake. -/
def joinWrong (version : Nat) (g h : Found) : Found :=
  match version with
  -- everything that is known on one of the two is known
  | 20 => { g.join h with ways := (h.ways.foldl Found.add g).ways }
  | 21 => { g.join h with tag := g.tag.or h.tag }
  | 22 => { g.join h with free := g.free ||| h.free }
  -- only the first one counts
  | 23 => g
  | _ => g.join h

/-- `Fn.search`, with a mistake. -/
def searchWrong (version : Nat) (F : Fn) : Array (Option Found) := Id.run do
  let code := F.code.toArray
  let mut found : Array (Option Found) := (Array.replicate code.size none).setIfInBounds 0 (some F.found)
  let mut todo := [0]
  for _ in [0 : 100 * code.size] do
    let n :: rest := todo | break
    todo := rest
    let some (some k) := found[n]? | continue
    let some i := code[n]? | continue
    for (m, h) in afterWrong' version k i do
      match found[m]? with
      | some none => found := found.setIfInBounds m (some h); todo := todo ++ [m]
      | some (some h') =>
        let new := joinWrong version h' h
        if new ≠ h' then found := found.setIfInBounds m (some new); todo := todo ++ [m]
      | none => pure ()
  return found

/-- `Fn.tested`, with a mistake. -/
def testedWrong (version : Nat) (F : Fn) : Bool :=
  let found := searchWrong version F
  F.code.zipIdx.all fun (i, n) => (found[n]?.join).all (allowsWrong version · i)

/-- Where one of the two checks is not content with an instruction, a jump takes its place. So most of these functions pass both.
With 100 and more for `version`, the check for missing values is wrong, with 200 and more the one for variants. -/
def settled (version : Nat) (F : Fn) : Fn := Id.run do
  let mut F := F
  for _ in [0 : 12] do
    let found := if version < 200 then F.search else searchWrong (version - 200) F
    let gaps := F.solve
    let bad := fun (i : Instr) (n : Node) => (found[n]?.join).any (!allowsWrong (version - 200) · i) ||
      (gaps[n]?.join).any fun g => (if 100 < version && version < 200 then afterWrong (version - 100) g i else g.after i).isNone
    if F.code.zipIdx.all fun (i, n) => !bad i n then break
    F := { F with code := F.code.zipIdx.map fun (i, n) => if !bad i n then i
      else if i.succs.contains (n + 1) then .goto (n + 1) else (i.succs.head?.map Instr.goto).getD .ret }
  return F

instance : Inhabited Place := ⟨⟨0, []⟩⟩

/-- A small program that does little more than look into enums. `x2` and `x3` are numbers, `x4` is an enum, `x5` is a struct with
an enum in it, and `x6` is a reference to one. -/
def randEnums : G Crate := do
  let three := (← rand 2) = 0
  let enum : Ty := .sum .int (if three then .sum .int .int else .int)
  let value : G Expr := do
    let n : Expr := .op (.const (← rand 3))
    match ← rand (if three then 3 else 2) with
    | 0 => return .left n (if three then .sum .int .int else .int)
    | 1 => return .right .int (if three then .left n .int else n)
    | _ => return .right .int (.right .int n)
  modify fun g => { g with region := 1 }
  let owned : List Place := [⟨4, []⟩, ⟨5, [.fst]⟩]
  let count := if three then 3 else 2
  let mut code : List Instr := [
    .storageLive 1 1, .assign ⟨2, []⟩ (use (.const (← rand 3))) 2, .assign ⟨3, []⟩ .input 3, .assign ⟨4, []⟩ (.make (← value)) 4,
    .assign ⟨5, []⟩ (.make (.pair (← value) (.op (.const 0)))) 5, .assign ⟨6, []⟩ (.ref (← fresh) .mut (← pick owned)) 6,
    .assign ⟨0, []⟩ (use (.const 0)) 7]
  let round := 4 + 3 * count
  let len := 7 + 2 * round
  -- something that may change an enum, a number or some storage
  let other := fun (p : Place) (t : Var) (next : Node) => do
    let some_variant := p.variant count (← rand count)
    let a ← rand len
    let k ← rand 5
    match ← rand 15 with
    | 0 | 1 | 2 => return Instr.assign p (.make (← value)) next
    | 3 => return .assign ⟨4, []⟩ (.make (← value)) next
    | 4 => return .assign ⟨5, []⟩ (.make (.pair (← value) (.op (.const 0)))) next
    | 5 | 6 => return .assign ⟨6, []⟩ (.ref (← fresh) .mut (← pick owned)) next
    | 7 | 13 | 14 => return .assign ⟨6, [.deref]⟩ (.make (← value)) next
    | 8 => return if p.var = 6 then .goto next else .test some_variant next (if k = 0 then a else next)
    | 9 => return if k < 3 then .storageLive 1 next else .storageDead 1 next
    | 10 => return .call 4 1 [] [] next none
    | 11 => return .assign ⟨t, []⟩ (use (.const k)) next
    | _ => return .switch (.copy ⟨3, []⟩) [(0, next)] a
  -- twice: the number of a variant, a `switch`, and for each variant three instructions, the last of which looks into it
  for r in List.range 2 do
    let start := 7 + r * round
    let p ← pick (⟨6, [.deref]⟩ :: owned)
    let t := 2 + (← rand 2)
    code := code ++ [.assign ⟨t, []⟩ (.tag p ((List.range count).map Int.ofNat)) (start + 1)]
    code := code ++ [← if (← rand 3) = 0 then other p t (start + 2) else pure (.goto (start + 2))]
    let mut cases := []
    for j in List.range count do
      let to ← if (← rand 6) = 0 then rand count else pure j
      if (← rand 5) ≠ 0 then cases := cases ++ [((j : Int), start + 3 + 3 * to)]
    let rest ← if (← rand 3) = 0 then rand count else pure count
    code := code ++ [.switch (.copy ⟨t, []⟩) (if (← rand 5) = 0 then cases.reverse else cases) (start + 3 + 3 * rest)]
    for j in List.range count do
      let node := start + 3 + 3 * j
      let any ← rand len
      let next := if (← rand 9) = 0 then any else start + round
      let looks := Instr.assign ⟨0, []⟩ (use (.copy (p.variant count (← if (← rand 4) = 0 then rand count else pure j)))) next
      for k in List.range 2 do
        code := code ++ [← if (← rand 3) = 0 then other p t (node + k + 1) else pure (.goto (node + k + 1))]
      code := code ++ [looks]
    code := code ++ [if (← rand 3) = 0 then .goto (start + round) else .unreachable]
  let main : Fn := ⟨⟨0, [], [], .int⟩, [.int, .int, .int, enum, .pair enum .int, .ref 0 .mut enum], code ++ [.ret]⟩
  return [main, ⟨⟨0, [], [], enum⟩, [], [.assign ⟨0, []⟩ (.make (← value)) 1, .ret]⟩]

end Testing
