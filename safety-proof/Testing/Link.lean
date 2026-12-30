/-
# Whole programs

The theorem `rustc_safe` is about programs in which each function is an instance of one that was checked. This test shows
that there are such programs. It takes real functions from two crates (`Testing/link/`), and finds all instances that the
program needs, as a compiler does: for each call, what the type parameters and lifetimes of the called function stand for.
Then it checks all conditions of the theorem. `scripts/link.sh` runs it.

A black box of a library is filled with the type as it is written in the library. For this, each function is translated a
second time, with these types written out (`opened`).

What a drop does depends on the type, which is only known here if it stands for a type parameter. The call is then written as
one of a function `drop of T`. The two crates have functions `drop_...` for this, which get a value and do nothing with it, so
that their code is that of the drop, with the calls of the destructors. The right one is found by the shape of the type: the
types with destructors in the test all have different shapes. A type without such a function has no destructors inside. In the same
way, the functions `default_...` are the implementations of `Default::default`.

`mem::swap`, `mem::replace`, `mem::take`, `Option::take` and `Option::replace` are those of `Safety/Library.lean`.
-/
import Testing.Read
import Safety.Library

namespace Safety.Testing

structure Known where
  name : String
  /-- The crate, as a prefix of names. -/
  crate : String
  /-- What the check is about. -/
  real : Real
  /-- The same function without black boxes of the library. -/
  opened : Fn
  /-- The names of the type parameters in `opened`, if they occur there. -/
  params : List (Option Nat)
  /-- The number of variables that rustc knows. Those of written-out drops come after them, and `opened` can have others. -/
  vars : Nat
  calls : Array String

/-- The functions of the standard library, with their names in rustc. -/
def standard : List Known :=
  [("std::mem::swap", Library.swap, #[]), ("std::mem::replace", Library.replace, #[]),
    ("std::mem::take", Library.take, #["std::default::Default::default"]),
    ("std::option::Option::<T>::take", Library.optionTake, #[]),
    ("std::option::Option::<T>::replace", Library.optionReplace, #[])].map fun (name, real, calls) =>
    { name, crate := "", real, opened := real.fn, params := [some 0], vars := real.fn.vars.length, calls }

/-- Where the first type has a lifetime or a black box, and what the second one has there. -/
def pairs : Ty → Ty → Option (List (Region × Region) × List (Nat × List Region × Ty))
  | .named n co inv, t => some ([], [(n, co ++ inv, t)])
  | .int, .int => some ([], [])
  | .box t, .box u => pairs t u
  | .ref r m t, .ref s w u => do
    guard (m = w)
    let (a, b) ← pairs t u
    return ((r, s) :: a, b)
  | .pair t t', .pair u u' | .sum t t', .sum u u' => do
    let (a, b) ← pairs t u
    let (a', b') ← pairs t' u'
    return (a ++ a', b ++ b')
  | .recur d i, .recur e j => do guard (i = j); pairs d e
  | .var i, .var j => do guard (i = j); return ([], [])
  | _, _ => none

/-- The function with `args` in place of its type parameters. The lifetimes in `args` are the numbers below `new`. -/
def filling (k : Known) (args : List Ty) (new : Nat) : Filling :=
  let boxes := ((k.real.written.vars.zip k.opened.vars).take k.vars).flatMap fun (t, u) => ((pairs t u).map (·.2)).getD []
  { type := fun n =>
      let l := boxes.filter (·.1 = n)
      match (l.find? fun (_, own, _) => own.eraseDups = own) <|> l.head? with
      | some (_, own, u) => close own u
      | none => .int
    new, parts := fun g => ((args[g]?.map Ty.regions).getD []).eraseDups, bounds := [], call := fun _ => (0, []) }
where
  close (own : List Region) : Ty → Ty
    | .int => .int
    | .box t => .box (close own t)
    | .ref r m t => .ref ((own.idxOf? r).getD (own.length + new)) m (close own t)
    | .pair t u => .pair (close own t) (close own u)
    | .sum t u => .sum (close own t) (close own u)
    | .recur d i => .recur (close own d) i
    | .var i => .var i
    | .named n _ _ => ((k.params.idxOf? (some n)).bind (args[·]?)).elim .int (Ty.map (own.length + ·))

/-- The lifetimes and type parameters with which the signature of `k` has these types (result, parameters): the lifetimes of
the caller, the types with lifetimes from 0 on, and how many these are. -/
def solve (k : Known) (actual : List Ty) : Option (List Region × List Ty × Nat) := do
  let sig := k.opened.sig
  guard (actual.length = sig.inputs.length + 1)
  let found ← ((sig.output :: sig.inputs).zip actual).mapM fun (t, u) => pairs t u
  let args ← k.params.mapM fun
    | some n => ((found.flatMap (·.2)).find? (·.1 = n)).map (·.2.2)
    | none => some .int
  let new := (args.flatMap Ty.regions).eraseDups
  let old := (List.range (sig.lifetimes - k.real.params)).map fun r =>
    if r = 0 then 0 else ((found.flatMap (·.1)).lookup r).getD 0
  return (old ++ new, args.map (Ty.map (new.idxOf ·)), new.length)

/-- A function with this signature and code, and the lifetimes of the call. -/
def simple (actual : List Ty) (code : List Instr) : Real × List Region :=
  let ρ := 0 :: (actual.flatMap Ty.regions).eraseDups.filter (· ≠ 0)
  let types := actual.map (Ty.map (ρ.idxOf ·))
  let fn : Fn := { sig := ⟨ρ.length, [], types.tail, types.headD .int⟩, locals := [], code }
  ({ fn, params := 0, sigs := [], own := [], facts := fn.splitFacts [fn] [], directions := fn.directions, nodes := #[] }, ρ)

/-- For people. -/
def show' : Ty → String
  | .int => "i32"
  | .box t => s!"Box<{show' t}>"
  | .ref r .shr t => s!"&'{r} {show' t}"
  | .ref r .mut t => s!"&'{r} mut {show' t}"
  | .pair t u => s!"({show' t}, {show' u})"
  | .sum t u => s!"<{show' t} | {show' u}>"
  | .named n _ _ => s!"?{n}"
  | .recur d i => s!"rec {i} of {show' d}"
  | .var i => s!"#{i}"

structure Instance where
  name : String
  known : Option Known
  real : Real
  args : List Ty
  φ : Filling
  /-- More than one function `drop_...` or `default_...` has this shape. -/
  unclear : Bool

def Instance.fn (I : Instance) : Fn := I.φ.fn I.real.generic

/-- All instances that the program needs. The first one is where it starts. -/
def link (all : List Known) (first : Known) : List Instance := Id.run do
  let mut out : Array Instance := #[⟨first.name, first, first.real, [], filling first [] 0, false⟩]
  for i in [0:1000] do
    let some I := out[i]? | break
    let some k := I.known | continue
    let G := I.real.generic
    let mut calls := []
    for (c, n) in G.fn.code.zipIdx do
      let .call _ f ρ _ _ _ := c | continue
      let some g := I.real.known f | continue
      let actual := ((g.at ρ).output :: (g.at ρ).inputs).map (I.φ.ty G)
      let name := k.calls[f - 1]?.getD ""
      let drop := name.startsWith "drop of "
      let byType := if drop then some "drop_" else if name = "std::default::Default::default" then some "default_" else none
      let called : List Known := if let some start := byType then all.filter fun c => (c.name.drop c.crate.length).startsWith start else
        ((all.find? (·.name = k.crate ++ name)) <|> all.find? (·.name = name)).toList
      match called.filterMap fun c => (solve c actual).map (c, ·) with
      | (c, ρ, args, new) :: others =>
        let j := (out.findIdx? fun J => J.name = c.name && J.args == args).getD out.size
        if j = out.size then out := out.push ⟨c.name, c, c.real, args, filling c args new, byType.isSome && others ≠ []⟩
        calls := (n, j, ρ) :: calls
      | [] =>
        let (r, ρ) := simple actual (if drop then [.drop ⟨1, []⟩ 1, .assign ⟨0, []⟩ (.make (.op (.const 0))) 2, .ret] else [.resume])
        let what := if drop then s!"drop without a destructor: {", ".intercalate (r.fn.sig.inputs.map show')}" else name ++ " (code not known: panics)"
        let j := (out.findIdx? (·.name = what)).getD out.size
        if j = out.size then out := out.push ⟨what, none, r, [], ⟨fun _ => .int, 0, fun _ => [], [], fun _ => (0, [])⟩, false⟩
        calls := (n, j, ρ) :: calls
    let calls' := calls
    out := out.modify i fun I => { I with φ := { I.φ with call := fun n => (calls'.lookup n).getD (0, []) } }
  return out.toList

/-- Runs the program: how many steps it took, how many functions went on after a panic in one that they had called, and how
it ended. -/
def run (K : Crate) (inputs : List Int) : Nat × Nat × String :=
  go 100000 (K.start inputs)
where
  go : Nat → Machine → Nat × Nat × String
    | 0, m => (0, 0, s!"still running (function, node: {((m.fn, m.config.node) :: m.callers.map fun c => (c.fn, c.node))})")
    | n + 1, m => match m.step K with
      | .error e => (0, 0, reprStr e)
      | .ok none => (0, 0, "end")
      | .ok (some t) =>
        let (steps, after, how) := go n t
        (steps + 1, if (K[m.fn]?.bind (·.code[m.config.node]?)) matches some .resume then after + 1 else after, how)

def readCrate (crate path : String) : IO (List Known) := do
  let lines (f : String) := return ((← IO.FS.readFile f).splitOn "\n").filter (· ≠ "")
  let opened ← lines (path ++ ".open")
  let mut out := []
  for line in ← lines (path ++ ".txt") do
    let name := field line "name"
    let some o := opened.find? (field · "name" = name) | continue
    let (some real, some o', params :: vars :: _) := (readFunction line, readFunction o, (field o "link").splitOn ";;")
      | IO.println s!"not translated: {name}: {field line "refused"}"
    let calls := ((field line "link").splitOn ";;").drop 2
    out := ⟨crate ++ name, crate, real, o'.written, ((params.splitOn " ").filter (· ≠ "")).map String.toNat?, vars.toNat!, calls.toArray⟩ :: out
  return out

def main : List String → IO UInt32
  | start :: crates => do
    let all := standard ++ (← crates.mapM fun c => do
      let [crate, path] := c.splitOn "=" | throw (.userError "PREFIX=PATH expected")
      readCrate crate path).flatten
    let some first := all.find? (·.name = start) | throw (.userError s!"no function {start}")
    let is := link all first
    let K : Crate := is.map Instance.fn
    let mut good := true
    let mut n := 0
    for I in is do
      let bad := [(I.real.passes, "the function does not pass"), (I.fn.valid K, "the instance is not valid"),
        (I.φ.fits I.real.generic K I.real.known, "does not fit"), (!I.unclear, "not clear for which type")].filterMap fun (b, s) => if b then none else some s
      if bad ≠ [] then good := false
      IO.println s!"{n}: {I.name}{if I.args = [] then "" else s!" for {", ".intercalate (I.args.map show')}"}{String.join (bad.map (" -- " ++ ·))}"
      n := n + 1
    IO.println s!"{K.length} functions, instances of {(is.map (·.name)).eraseDups.length}"
    if K.main.sig.inputs ≠ [] then IO.println s!"{first.name} has parameters"
    good := good && K.valid && K.main.sig.inputs = []
    IO.println s!"the conditions of the theorem: {if good then "met" else "NOT met"}"
    for inputs in [[], [1], [0, 1], [1, 0, 1, 1]] do
      let (steps, after, how) := run K inputs
      IO.println s!"run with inputs {inputs}: {how} after {steps} steps, a panic went on in {after} functions"
    return if good then 0 else 1
  | _ => throw (.userError "START PREFIX=PATH...")

end Safety.Testing

def main := Safety.Testing.main
