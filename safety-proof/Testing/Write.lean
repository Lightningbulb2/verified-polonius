/-
Writes random programs down as Rust code, more exactly as hand-written MIR. For the comparison of the facts and errors with those
of rustc (`Testing/Rustc.lean`), and for running the programs on a real machine (`Testing/Native.lean`).
-/
import Testing.Mutate

namespace Testing
open Safety

/-! ## The programs -/

def reachable (P : Ctx) (first : List Node := [0]) : List Node := Id.run do
  let mut seen := first
  for _ in P.code do
    seen := (seen ++ seen.flatMap fun n => ((P.code[n]?.map Instr.succs).getD [])).eraseDups
  return seen

/-- How structs and enums are written in Rust. -/
inductive Style
  /-- `(A, B)`, and `E<A, B>` for enums. Each lifetime in them is a different one. A type that contains itself has a name
  and a parameter for each of its lifetimes. -/
  | generic
  /-- Each has a name of its own and one lifetime parameter: `struct S3<'a>(&'a i32, Box<&'a mut i32>)`. -/
  | named
  deriving DecidableEq

/-- The type with new lifetimes from `n` on, and the first number that is not used after it. -/
def Ty.renumber (style : Style) : Ty → Nat → Ty × Nat
  | .int, n => (.int, n)
  | .box t, n => let (t, n) := Ty.renumber style t n; (.box t, n)
  | .ref _ m t, n => let (t, k) := Ty.renumber style t (n + 1); (.ref n m t, k)
  | .pair t u, n => match style with
    | .generic => let (t, n) := Ty.renumber style t n; let (u, n) := Ty.renumber style u n; (.pair t u, n)
    | .named => (.pair (all n t) (all n u), n + 1)
  | .sum t u, n => match style with
    | .generic => let (t, n) := Ty.renumber style t n; let (u, n) := Ty.renumber style u n; (.sum t u, n)
    | .named => (.sum (all n t) (all n u), n + 1)
  | .recur d i, n => match style with
    | .generic => let (d, n) := Ty.renumber style d n; (.recur d i, n)
    | .named => (.recur (all n d) i, n + 1)
  | t@(.named ..), n | t@(.var _), n => (t, n) -- random programs have no black boxes
where
  /-- The type with the lifetime `r` everywhere. -/
  all (r : Region) : Ty → Ty
    | .int => .int
    | .box t => .box (all r t)
    | .ref _ m t => .ref r m (all r t)
    | .pair t u => .pair (all r t) (all r u)
    | .sum t u => .sum (all r t) (all r u)
    | .recur d i => .recur (all r d) i
    | t@(.named ..) | t@(.var _) => t

/-- The type in a signature. A struct with a name has only one lifetime. -/
def Ty.collapse (style : Style) : Ty → Ty
  | .int => .int
  | .box t => .box (Ty.collapse style t)
  | .ref r m t => .ref r m (Ty.collapse style t)
  | .pair t u => match style, (Ty.pair t u).regions with
    | .named, r :: _ => .pair (Ty.renumber.all r t) (Ty.renumber.all r u)
    | _, _ => .pair (Ty.collapse style t) (Ty.collapse style u)
  | .sum t u => match style, (Ty.sum t u).regions with
    | .named, r :: _ => .sum (Ty.renumber.all r t) (Ty.renumber.all r u)
    | _, _ => .sum (Ty.collapse style t) (Ty.collapse style u)
  | .recur d i => match style, d.regions with
    | .named, r :: _ => .recur (Ty.renumber.all r d) i
    | _, _ => .recur (Ty.collapse style d) i
  | t@(.named ..) | t@(.var _) => t

def implications (g : Sig) : List (Region × Region) := ((g.output :: g.inputs).flatMap (implied [])).eraseDups

def separateSig (style : Style) (g : Sig) : Sig :=
  let g := { g with inputs := g.inputs.map (Ty.collapse style), output := Ty.collapse style g.output }
  { g with bounds := (g.bounds ++ implications g).eraseDups }

/-- The function as rustc sees it: all lifetimes are different, there is no code that cannot be reached (here: it
only jumps to itself), and a branch with two equal targets is a jump. -/
def separate (style : Style) (P : Ctx) : Fn := Id.run do
  let sig := separateSig style P.F.sig
  let mut next := sig.lifetimes
  let mut locals := []
  for t in P.F.locals do
    let (t, n) := Ty.renumber style t next
    locals := locals ++ [t]
    next := n
  let mut code := []
  let r := reachable P
  for (i, n) in P.code.zipIdx do
    let i := if !r.contains n then .goto n else i
    match i with
    | .assign p (.ref _ m q) n => code := code ++ [.assign p (.ref next m q) n]; next := next + 1
    | .call d f ρ args n u => code := code ++ [.call d f (List.range' next ρ.length) args n u]; next := next + ρ.length
    | .assign p (.make (.left a u)) n =>
      let (u, k) := Ty.renumber style (.pair u .int) next
      code := code ++ [.assign p (.make (.left a (match u with | .pair u _ => u | _ => .int))) n]
      next := k
    | .assign p (.make (.right t b)) n =>
      let (t, k) := Ty.renumber style (.pair t .int) next
      code := code ++ [.assign p (.make (.right (match t with | .pair t _ => t | _ => .int) b)) n]
      next := k
    | .switch o cases other => code := code ++ [if cases.all (·.2 = other) then .goto other else .switch o cases other]
    | i => code := code ++ [i]
  return { sig, locals, code }

/-- MIR has no instruction to look whether a value is there. rustc only adds such code later. -/
def withoutTests (F : Fn) : Fn := { F with code := F.code.map fun | .test _ yes _ => .goto yes | i => i }

def programs (seed count : Nat) : List (Crate × Style) := Id.run do
  let mut gen : Gen := { rng := mkStdGen seed, nested := false, takes := false }
  let mut l := []
  while l.length < count do
    let ((K, named), gen') := (do return (← anyCrate, ← rand 2) : G (Crate × Nat)).run gen
    let style := if named = 0 then .named else .generic
    gen := gen'
    let K : Crate := K.map withoutTests
    if K.valid then
      let K : Crate := K.map fun F => separate style { K, F }
      -- with one lifetime in each struct, some reborrows are no longer valid
      if K.valid then l := (K, style) :: l
  return l.reverse

/-- The types that need a definition, without their lifetimes. -/
def definitions (style : Style) (vars : List Ty) : List Ty :=
  (vars.flatMap fun t => parts [] 20 t.erase).eraseDups
where
  /-- `seen` are the definitions that are done already. -/
  parts (seen : List Ty) : Nat → Ty → List Ty
    | 0, _ => []
    | k + 1, t => match t with
      | .int | .named .. | .var _ => []
      | .box t | .ref _ _ t => parts seen k t
      | .pair a b | .sum a b => parts seen k a ++ parts seen k b ++ (if style = .named then [t] else [])
      | .recur d _ => if seen.contains d then [] else (List.range 4).flatMap fun j =>
        match (Ty.recur d j).unfold with
        | .pair a b | .sum a b => parts (d :: seen) k a ++ parts (d :: seen) k b ++ [.recur d j]
        | _ => []

/-- A function of the program with number `k`, for writing it down. Function `i` has the name `f<10 * k + i>`. -/
structure Writer where
  style : Style
  k : Nat
  P : Ctx
  defs : List Ty

namespace Writer
variable (W : Writer)

def name (t : Ty) : String := s!"S{W.k}x{(W.defs.findIdx? (· == t.erase)).getD 999}"

/-- A type. `life` says how the lifetimes are written. -/
def type (life : Region → String) : Ty → String
  | .int => "i32"
  | .box t => s!"Box<{type life t}>"
  | .ref r m t => s!"&{life r} {if m = .mut then "mut " else ""}{type life t}"
  | .pair t u => match W.style with
    | .generic => s!"({type life t}, {type life u})"
    | .named => W.name (.pair t u) ++ params (Ty.pair t u).regions
  | .sum t u => match W.style with
    | .generic => s!"E<{type life t}, {type life u}>"
    | .named => W.name (.sum t u) ++ params (Ty.sum t u).regions
  | .named n _ _ => s!"BlackBox{n}"
  | .recur d i => W.name (.recur d i) ++ params d.regions
  | .var _ => "?"
where params (l : List Region) : String :=
  if l.isEmpty then "" else
    let l := if W.style = .named then l.take 1 else l
    s!"<{", ".intercalate (l.map fun r => if life r = "" then "'_" else life r)}>"

def definition (t : Ty) : String :=
  let derive := if t.isCopy then "#[derive(Clone, Copy)] " else ""
  let t := (Ty.renumber W.style (.pair t .int) 0).1.at [.fst] |>.getD .int
  let life := fun r => s!"'a{r}"
  let param := if t.regions.isEmpty then "" else s!"<{", ".intercalate (t.regions.eraseDups.map life)}>"
  match t.unfold with
  | .pair a b => s!"{derive}pub struct {W.name t}{param}({W.type life a}, {W.type life b});"
  | .sum a b => s!"{derive}#[repr(i32)] pub enum {W.name t}{param} \{ L({W.type life a}), R({W.type life b}) }"
  | _ => ""

def var (x : Var) : String := if x = 0 then "RET" else s!"v{x}"

/-- The place `(x, π)`. -/
def path (x : Var) : List Proj → String
  | [] => var x
  | .deref :: π => s!"(*{path x π})"
  | .fst :: π => s!"{path x π}.0"
  | .snd :: π => s!"{path x π}.1"
  | σ :: π => s!"Field::<{W.type (fun _ => "") (((W.P.ty x).at (σ :: π)).getD .int)}>(Variant({path x π}, {if σ = .left then 0 else 1}), 0)"

def place (p : Place) : String :=
  if p.path.head?.any fun σ => σ == .left || σ == .right then s!"place!({W.path p.var p.path})" else W.path p.var p.path

/-- Numbers are arguments: rustc would turn a borrow of a constant into a static. -/
def operand : Operand → String
  | .const _ => "c"
  | .copy p => W.path p.var p.path
  | .move p => s!"Move({W.path p.var p.path})"

/-- An expression for a place of type `t`. -/
def expr (t : Ty) : Expr → String
  | .op o => W.operand o
  | .pair (.op a) (.op b) => s!"{if named then W.name t else ""}({W.operand a}, {W.operand b})"
  | .left (.op a) _ => s!"{if named then W.name t else "E"}::L({W.operand a})"
  | .right _ (.op a) => s!"{if named then W.name t else "E"}::R({W.operand a})"
  | _ => "nested"
where named : Bool := W.style = .named || t matches .recur ..

def instr : Instr → String
  | .assign p (.box o) n => s!"Call({W.place p} = Box::new({W.operand o}), ReturnTo(b{n}), UnwindUnreachable())"
  | .assign p e n => s!"{W.place p} = " ++ (match e with
      | .make e => W.expr ((p.ty W.P).getD .int) e
      | .box o => W.operand o
      | .ref _ .shr q => s!"&{W.place q}"
      | .ref _ .mut q => s!"&mut {W.place q}"
      | .compute (.pair (.op a) (.op b)) _ => s!"{W.operand a} + {W.operand b}"
      | .compute .. => "?" -- not in random programs
      | .tag q _ => s!"Discriminant({W.path q.var q.path})"
      | .input => "c") ++ s!"; Goto(b{n})"
  | .drop p n => s!"Drop({W.path p.var p.path}, ReturnTo(b{n}), UnwindUnreachable())"
  | .storageLive x n => s!"StorageLive({var x}); Goto(b{n})"
  | .storageDead x n => s!"StorageDead({var x}); Goto(b{n})"
  | .goto n => s!"Goto(b{n})"
  | .call d f _ args n u => s!"Call({var d} = f{10 * W.k + f}({", ".intercalate (args.map W.operand ++ ["c"])}), ReturnTo(b{n}), {
      match u with | some u => s!"UnwindCleanup(b{u})" | none => "UnwindUnreachable()"})"
  | .switch o cases other =>
    s!"match {W.operand o} \{ {String.join (cases.map fun (n, a) => s!"{n} => b{a}, ")}_ => b{other} }"
  | .test .. => "?" -- not in MIR, so not in these programs
  | .ret => "Return()"
  | .resume => "UnwindResume()"
  | .unreachable => "Unreachable()"

end Writer

/-- The first line of a function. Bounds that follow from the types are not written, so that rustc has to find them. `phase` says
which parts of the compiler the MIR has already behind it, and `more` are parameters that are not in the signature. -/
def Writer.head (W : Writer) (i : Nat) (phase : String := "dialect = \"built\"") (more : List String := ["c: i32"]) : String :=
  let g := W.P.F.sig
  let life := fun (r : Region) => s!"'a{r}"
  let lives := if g.lifetimes = 0 then "" else s!"<{", ".intercalate ((List.range g.lifetimes).map life)}>"
  let bounds := (g.bounds.filter fun b => !(implications g).contains b).map fun (a, b) => s!"{life a}: {life b}"
  let params := g.inputs.zipIdx.map (fun (t, x) => s!"v{x + 1}: {W.type life t}") ++ more
  s!"#[custom_mir({phase})] pub fn f{10 * W.k + i}{lives}({", ".intercalate params}) -> {W.type life g.output}" ++
    (if bounds.isEmpty then "" else s!" where {", ".intercalate bounds}") ++ " { mir! {\n" ++
    s!"  type RET = {W.type life g.output};"

def emit (K : Crate) (style : Style) (k : Nat) : String :=
  let defs := definitions style (K.flatMap Fn.vars)
  let line (l : List String) := String.intercalate "\n" l ++ "\n"
  let W (F : Fn) : Writer := { style, k, P := { K, F }, defs }
  line (defs.map (W default).definition) ++
  String.join (K.zipIdx.map fun (F, i) =>
    let W := W F
    if isPanic F then s!"pub fn f{10 * k + i}(c: i32) -> i32 \{ panic!() }\n" else
    -- rustc wants to know which part of the code runs after a panic
    let after := reachable W.P (F.code.flatMap fun | .call _ _ _ _ _ (some u) => [u] | _ => [])
    line ([W.head i] ++
      ((F.vars.zipIdx.drop (F.sig.inputs.length + 1)).map fun (t, x) => s!"  let v{x}: {W.type (fun _ => "") t};") ++
      (List.range F.code.length).map (fun n => s!"  let m{n}: i32;") ++ ["  { Goto(b0) }"] ++
      (F.code.zipIdx.map fun (i, n) => s!"  b{n}{if after.contains n then " (cleanup)" else ""} = \{ m{n} = c; {W.instr i} }") ++ ["}}"]))

end Testing
