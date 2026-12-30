/-
# The language, and what its programs do

A small core of rustc's MIR: functions with integers, `Box`, `&`, `&mut`, structs and enums, which call each other.
Every node of the control flow graph of a function holds one instruction. This file says when a program is well typed
and what it does when it runs. It mentions neither loans nor borrow checking.

Memory consists of blocks, one for each variable and each `Box`. A block is never used again after it was freed,
so any access to a freed block is noticed: the program then stops with `Err.freed`. If a reference leads to a
part of a block that is not there any more, the program stops with `Err.gone`. That neither ever happens is the
theorem (`Safety/Main.lean`).
-/
namespace Safety

/-! Variables, lifetimes, nodes of the control flow graph and blocks of memory are numbers. -/
notation "Var" => Nat
notation "Region" => Nat
notation "Node" => Nat
notation "Block" => Nat

/-! ## Syntax -/

inductive Mut
  | shr
  | mut
  deriving DecidableEq, Repr

/-- Structs and enums are written without their names: `struct S<'a> { x: &'a i32, y: Box<i32> }` with `'a = 7`
is `.pair (.ref 7 .shr .int) (.box .int)`. For more than two fields or variants, take a pair in a pair or a sum in
a sum. -/
inductive Ty
  /-- `i32`. It also stands for all other types without pointers. -/
  | int
  | box (t : Ty)
  /-- `&'r T` and `&'r mut T` -/
  | ref (r : Region) (m : Mut) (t : Ty)
  /-- A struct or tuple with two fields. -/
  | pair (t u : Ty)
  /-- An enum with two variants, each of which holds one value. -/
  | sum (t u : Ty)
  /-- A black box: a type parameter, or a type of a library. Only its name is known, and the lifetimes in it. Those in `inv`
  may be behind a `&mut` or in a cell, those in `co` are not. It has no values: before a program runs, there is another type
  in place of each black box (`Safety/Generic.lean`). -/
  | named (name : Nat) (co inv : List Region)
  /-- A type that contains itself, like a list: number `i` of the definitions `defs`, which are written one after the other as
  `.pair t₀ (.pair t₁ …)`. They contain each other as `.var`. `enum List { Nil, Cons(i32, Box<List>) }` is
  `.recur (.pair (.sum .int (.pair .int (.box (.var 0)))) .int) 0`. -/
  | recur (defs : Ty) (i : Nat)
  /-- Within such definitions: the one with this number. -/
  | var (i : Nat)
  deriving DecidableEq, Repr

/-- One step from a place to what it points to, to a field, or to what an enum holds in one of its variants. -/
inductive Proj
  | deref
  | fst
  | snd
  | left
  | right
  deriving DecidableEq, Repr

/-- A variable, and the steps from there. The last step comes first: `*x.0` is `⟨x, [.deref, .fst]⟩`. -/
structure Place where
  var : Var
  path : List Proj
  deriving DecidableEq, Repr

inductive Operand
  | const (n : Int)
  | copy (p : Place)
  | move (p : Place)
  deriving DecidableEq, Repr

/-- A value that is put together from operands. In MIR this is one expression (`Aggregate`), however many fields a
struct has. -/
inductive Expr
  | op (o : Operand)
  | pair (a b : Expr)
  /-- An enum in its first variant. `other` is the type of what the second one would hold. -/
  | left (a : Expr) (other : Ty)
  | right (other : Ty) (b : Expr)
  deriving DecidableEq, Repr

inductive Rvalue
  | make (e : Expr)
  /-- `&'r p` or `&'r mut p` -/
  | ref (r : Region) (m : Mut) (p : Place)
  /-- `Box::new(o)` -/
  | box (o : Operand)
  /-- Stands for all arithmetic and comparisons: uses the operands of `e`, and gives a number that the program does not
  know in advance, or a pair of two such numbers. (In Rust `a + b` first gives a pair, the sum and if it was too large.) -/
  | compute (e : Expr) (two : Bool)
  /-- The number of the variant in which the enum in `p` is. `values` lists these numbers. If there are more than two, the
  type is `.sum A (.sum B C)` and so on. -/
  | tag (p : Place) (values : List Int)
  /-- A number the program does not know in advance. -/
  | input
  deriving DecidableEq, Repr

/-- The last arguments are the nodes where the program goes on. -/
inductive Instr
  | assign (p : Place) (e : Rvalue) (next : Node)
  /-- Drops the value in `p`, if there is one. As in MIR, an assignment does not do that by itself. -/
  | drop (p : Place) (next : Node)
  | storageLive (x : Var) (next : Node)
  | storageDead (x : Var) (next : Node)
  | goto (next : Node)
  /-- Goes on where `cases` says for the number in `o`, or else to `other`. -/
  | switch (o : Operand) (cases : List (Int × Node)) (other : Node)
  /-- Goes on at `yes` if there is a value in `p`, or else at `no`. rustc puts this in after borrow checking, where it writes
  drops out: it keeps track of what has been moved away in variables of its own (drop flags). -/
  | test (p : Place) (yes no : Node)
  /-- `d = f::<ρ>(args)`: a call of the function with number `f`. `ρ` lists the lifetimes of the caller that stand for
  the lifetime parameters of `f`. In MIR from rustc the result of a call always goes to a whole variable. After a panic in
  `f` the program goes on at `unwind`, or ends if there is no such node. -/
  | call (d : Var) (f : Nat) (ρ : List Region) (args : List Operand) (next : Node) (unwind : Option Node)
  /-- The end of the function. Its result is what variable 0 holds. -/
  | ret
  /-- The end of the function after a panic. There is no result. -/
  | resume
  /-- rustc puts this where control never gets, as behind a `match` that has a case for every variant. -/
  | unreachable
  deriving DecidableEq, Repr

/-- What the callers of a function know about it. Its lifetime parameters are the numbers below `lifetimes`. -/
structure Sig where
  lifetimes : Nat
  /-- `(a, b)` stands for `'a: 'b`, which is declared, or follows from the types. -/
  bounds : List (Region × Region)
  inputs : List Ty
  output : Ty
  deriving DecidableEq, Repr

/-- A function. Variable 0 is for the result, then come the parameters, then `locals`. Node 0 is the first. -/
structure Fn where
  sig : Sig
  locals : List Ty
  code : List Instr
  deriving DecidableEq, Repr

def Fn.vars (F : Fn) : List Ty := F.sig.output :: F.sig.inputs ++ F.locals

/-- The functions of a program. The first one is `main`. -/
abbrev Crate := List Fn

/-- A function as the definitions below see it: the type of each variable, the instruction at each node, and the
signatures of the functions that it can call. -/
structure Program where
  ty : Var → Ty
  code : Node → Option Instr
  sigs : Nat → Option Sig

def Fn.program (K : Crate) (F : Fn) : Program where
  ty x := F.vars[x]?.getD .int
  code n := F.code[n]?
  sigs f := K[f]?.map Fn.sig

/-! ## Types -/

/-- Definition number `i`. -/
def Ty.nth : Ty → Nat → Ty
  | .pair t _, 0 => t
  | .pair _ u, i + 1 => u.nth i
  | _, _ => .int

/-- Puts the types themselves in place of `.var`. A type within that contains itself has its own definitions. -/
def Ty.close (t defs : Ty) : Ty :=
  match t with
  | .var i => .recur defs i
  | .box t => .box (t.close defs)
  | .ref r m t => .ref r m (t.close defs)
  | .pair t u => .pair (t.close defs) (u.close defs)
  | .sum t u => .sum (t.close defs) (u.close defs)
  | t => t

/-- What a type that contains itself is defined as. This has to be a struct or an enum. -/
def Ty.unfold : Ty → Ty
  | .recur defs i => match (defs.nth i).close defs with
    | .pair t u => .pair t u
    | .sum t u => .sum t u
    | _ => .recur defs i
  | t => t

/-- The type after one step. A type that contains itself has the fields or variants of its definition. -/
def Ty.proj (t : Ty) : Proj → Option Ty
  | .deref => match t with
    | .box u | .ref _ _ u => some u
    | _ => none
  | .fst => match t.unfold with
    | .pair u _ => some u
    | _ => none
  | .snd => match t.unfold with
    | .pair _ u => some u
    | _ => none
  | .left => match t.unfold with
    | .sum u _ => some u
    | _ => none
  | .right => match t.unfold with
    | .sum _ u => some u
    | _ => none

/-- The type at the end of a path. -/
def Ty.at (t : Ty) : List Proj → Option Ty
  | [] => some t
  | σ :: π => (t.at π).bind (·.proj σ)

/-- The path goes through no reference: what is there belongs to the variable. -/
def Ty.owned (t : Ty) : List Proj → Bool
  | [] => true
  | _ :: π => t.owned π && match t.at π with
    | some (.ref _ _ _) => false
    | _ => true

/-- The path goes through no shared reference: what is there may be changed. -/
def Ty.mutable (t : Ty) : List Proj → Bool
  | [] => true
  | _ :: π => t.mutable π && match t.at π with
    | some (.ref _ .shr _) => false
    | _ => true

/-- The type without its lifetimes. -/
def Ty.erase : Ty → Ty
  | .int => .int
  | .box t => .box t.erase
  | .ref _ m t => .ref 0 m t.erase
  | .pair t u => .pair t.erase u.erase
  | .sum t u => .sum t.erase u.erase
  | .named n co inv => .named n (co.map fun _ => 0) (inv.map fun _ => 0)
  | .recur defs i => .recur defs.erase i
  | .var i => .var i

/-- The type with other lifetimes. -/
def Ty.map (ρ : Region → Region) : Ty → Ty
  | .int => .int
  | .box t => .box (t.map ρ)
  | .ref r m t => .ref (ρ r) m (t.map ρ)
  | .pair t u => .pair (t.map ρ) (u.map ρ)
  | .sum t u => .sum (t.map ρ) (u.map ρ)
  | .named n co inv => .named n (co.map ρ) (inv.map ρ)
  | .recur defs i => .recur (defs.map ρ) i
  | .var i => .var i

/-- The lifetime of the caller for a lifetime parameter. -/
def inst (ρ : List Region) (u : Region) : Region := ρ[u]?.getD 0

def Ty.isCopy : Ty → Bool
  | .int | .ref _ .shr _ | .named .. | .var _ => true
  | .box _ | .ref _ .mut _ => false
  | .pair t u | .sum t u => t.isCopy && u.isCopy
  | .recur defs _ => defs.isCopy

variable (P : Program)

def Place.ty (p : Place) : Option Ty := (P.ty p.var).at p.path
def Place.owned (p : Place) : Bool := (P.ty p.var).owned p.path
def Place.mutable (p : Place) : Bool := (P.ty p.var).mutable p.path

/-- `none` if the operand is not allowed: only what consists of numbers and shared references is copied, and
nothing is moved out of a reference (but see `Rvalue.taken`). -/
def Operand.ty : Operand → Option Ty
  | .const _ => some .int
  | .copy p => (p.ty P).filter Ty.isCopy
  | .move p => if p.owned P then p.ty P else none

/-- An enum with so many more variants. -/
def Ty.hasVariants : Ty → List Int → Bool
  | .sum _ u, _ :: n :: ns => u.hasVariants (n :: ns)
  | _, [_] => true
  | _, _ => false

def Expr.ty : Expr → Option Ty
  | .op o => o.ty P
  | .pair a b => do some (.pair (← a.ty) (← b.ty))
  | .left a u => do some (.sum (← a.ty) u)
  | .right t b => do some (.sum t (← b.ty))

def Place.overlaps (p q : Place) : Bool :=
  p.var == q.var && (p.path.isSuffixOf q.path || q.path.isSuffixOf p.path)

/-- The place behind a reference that `e` moves a value out of, as `mem::replace` does. -/
def Rvalue.taken : Rvalue → Option Place
  | .make (.op (.move p)) => if p.owned P then none else some p
  | _ => none

/-- `none` if the expression is not allowed: only what may be changed is borrowed mutably, or moved to another place. -/
def Rvalue.ty : Rvalue → Option Ty
  | .make (.op (.move p)) => if p.mutable P then p.ty P else none
  | .make e => e.ty P
  | .ref r .shr p => (p.ty P).map (.ref r .shr)
  | .ref r .mut p => if p.mutable P then (p.ty P).map (.ref r .mut) else none
  | .box o => (o.ty P).map .box
  | .compute e two => (e.ty P).map fun _ => if two then .pair .int (.pair .int .int) else .int
  | .tag p values => if (p.ty P).any (·.unfold.hasVariants values) then some .int else none
  | .input => some .int

/-- The type that a value must have for a place of type `t`. A new struct or enum is made as the definition of `t` says. -/
def Rvalue.goal (t : Ty) : Rvalue → Ty
  | .make (.pair ..) | .make (.left ..) | .make (.right ..) => t.unfold
  | _ => t

/-- A borrow of `p`, or of something that `p` is a part of or behind. -/
def Rvalue.around (p : Place) : Rvalue → Bool
  | .ref _ _ q => q.var == p.var && q.path.isSuffixOf p.path
  | _ => false

/-- The expression copies nothing. -/
def Expr.moves : Expr → Bool
  | .op (.copy _) => false
  | .op _ => true
  | .pair a b => a.moves && b.moves
  | .left a _ | .right _ a => a.moves

/-- The instruction at `n` moves a new value into `p`. -/
def Program.filled (p : Place) (n : Node) : Bool :=
  match P.code n with
  | some (.assign q (.make e) _) => q = p && e.moves
  | _ => false

/-- What rustc's type checker makes sure of, and two properties of the MIR that it makes. A place behind a
reference is only dropped to put a new value there at once (`*r = b` becomes `drop(*r); *r = move b`), and a value is
only moved out of it for the same reason. rustc never does the latter, but `mem::replace` consists of it. And a new
reference is not stored in what it points to, as in `x.0 = &x`: rustc takes another variable for it first. The
lifetimes in the types of both sides of an assignment are not compared here: that is the task of the borrow
checker. -/
def Instr.wellTyped : Instr → Bool
  | .assign p e n => p.mutable P && (p.ty P).isSome && !e.around p &&
      (e.ty P).map Ty.erase == (p.ty P).map (Ty.erase ∘ e.goal) &&
      (e.taken P).all fun q => !p.overlaps q && Program.filled P q n
  | .drop p n => p.mutable P && (p.ty P).isSome && (p.owned P || Program.filled P p n)
  | .switch o _ _ => o.ty P == some .int
  | .test p _ _ => p.owned P && (p.ty P).isSome
  | .call d f ρ args _ _ => match P.sigs f with
    | none => false
    | some g => ρ.length == g.lifetimes && args.map (fun o => (o.ty P).map Ty.erase) == g.inputs.map (some ·.erase) &&
      g.output.erase == (P.ty d).erase
  | _ => true

/-- As in MIR from rustc: the result and the parameters have their storage all the time, and the variable for the
result is never borrowed. -/
def Instr.regular (F : Fn) : Instr → Bool
  | .storageLive x _ | .storageDead x _ => F.sig.inputs.length < x
  | .assign _ (.ref _ _ p) _ => p.var != 0
  | _ => true

def Fn.wellTyped (K : Crate) (F : Fn) : Bool := F.code.all fun i => i.wellTyped (F.program K) && i.regular F

/-! ## Values -/

/-- A block, and the way to a part of what is in it, again with the last step first. There is no `deref` in this
path. -/
structure Addr where
  block : Block
  path : List Proj
  deriving DecidableEq, Repr

/-- What is in a block, or in a part of one. -/
inductive Val
  /-- Nothing yet, or not any more. -/
  | uninit
  | int (n : Int)
  | box (b : Block)
  | ref (a : Addr)
  | pair (v w : Val)
  /-- An enum in its first variant. -/
  | left (v : Val)
  | right (w : Val)
  deriving DecidableEq, Repr

def Val.part : Val → Proj → Option Val
  | .pair v _, .fst | .left v, .left => some v
  | .pair _ w, .snd | .right w, .right => some w
  | _, _ => none

/-- The part at the end of the path, if it is there. -/
def Val.at (v : Val) : List Proj → Option Val
  | [] => some v
  | σ :: π => (v.at π).bind (·.part σ)

def Val.setPart : Val → Proj → Val → Val
  | .pair _ w, .fst, v => .pair v w
  | .pair v _, .snd, w => .pair v w
  | .left _, .left, v => .left v
  | .right _, .right, w => .right w
  | u, _, _ => u

/-- Replaces the part at the end of the path, if it is there. -/
def Val.set (v : Val) : List Proj → Val → Val
  | [], w => w
  | σ :: π, w => match v.at π with
    | some u => v.set π (u.setPart σ w)
    | none => v

/-! ## Running a program -/

/-- Why a program stops early. -/
inductive Err
  /-- It accessed a block that has been freed, or freed it again. -/
  | freed
  /-- It followed a reference to something that is not there any more: it was moved away or dropped, or the enum
  that it was a part of is in another variant now. In a real machine the old bytes may still be there or not, so
  to use them can also mean to access freed memory. -/
  | gone
  /-- It used a variable, or something that a variable owns, that has no value. This is the program's own
  mistake and not one of references. The rules of Polonius say nothing about it, but the check in `Safety/Gaps.lean`
  does. -/
  | uninit
  /-- It looked into a variant in which the enum is not. rustc makes programs that always test this first, and the check in
  `Safety/Variants.lean` looks whether it is so. -/
  | variant
  /-- It followed more boxes one after the other than there are blocks. So memory would lead back to itself. -/
  | loop
  /-- It is ill typed, `storageLive` came twice, or it came to `Instr.unreachable`. Valid programs are well typed, and the
  check in `Safety/Variants.lean` excludes the other two. -/
  | invalid
  deriving DecidableEq, Repr

structure State where
  /-- The block of each variable that has one. -/
  env : Var → Option Block
  /-- `none`: not allocated yet, or freed. -/
  mem : Block → Option Val
  /-- No block from here on has been used so far. -/
  next : Block
  /-- What `Rvalue.input` will return. -/
  inputs : List Int

namespace State

def read (s : State) (a : Addr) : Except Err Val :=
  match s.mem a.block with
  | none => .error .freed
  | some v => match v.at a.path with
    | none => .error .gone
    | some w => .ok w

def write (s : State) (a : Addr) (w : Val) : Except Err State :=
  match s.mem a.block with
  | none => .error .freed
  | some v => match v.at a.path with
    | none => .error .gone
    | some _ => .ok { s with mem := fun b => if b = a.block then some (v.set a.path w) else s.mem b }

def free (s : State) (a : Block) : Except Err State :=
  match s.mem a with
  | none => .error .freed
  | some _ => .ok { s with mem := fun b => if b = a then none else s.mem b }

end State

/-- What is wrong if the program uses the place `p`, but there is no value. -/
def Place.missing (p : Place) : Err := if p.owned P then .uninit else .gone

namespace State

/-- Where a place is. -/
def addr (s : State) (x : Var) : List Proj → Except Err Addr
  | [] => match s.env x with
    | none => .error .uninit
    | some b => .ok ⟨b, []⟩
  | σ :: π => do
    let a ← s.addr x π
    match σ, ← s.read a with
    | _, .uninit => .error (Place.missing P ⟨x, π⟩)
    | .deref, .box b => .ok ⟨b, []⟩
    | .deref, .ref b => .ok b
    | .fst, .pair _ _ | .snd, .pair _ _ | .left, .left _ | .right, .right _ => .ok ⟨a.block, σ :: a.path⟩
    | .left, .right _ | .right, .left _ => .error .variant
    | _, _ => .error .invalid

/-- Checks that the value is complete, also in every `Box` that it owns. If not, the error is `e`. It goes through at most `n`
boxes one after the other. Below, `n` is the number of all blocks so far. -/
def check (s : State) (e : Err) : Nat → Val → Except Err Unit
  | _, .uninit => .error e
  | _, .int _ | _, .ref _ => .ok ()
  | 0, .box _ => .error .loop
  | n + 1, .box b => do s.check e n (← s.read ⟨b, []⟩)
  | n, .pair v w => do s.check e n v; s.check e n w
  | n, .left v | n, .right v => s.check e n v
termination_by n v => (n, v)

/-- The address of a place and the value there. Only a complete value can be copied, moved or borrowed. -/
def load (s : State) (p : Place) : Except Err (Addr × Val) := do
  let a ← s.addr P p.var p.path
  let v ← s.read a
  s.check (p.missing P) s.next v
  .ok (a, v)

/-- After a move, the place has no value. -/
def operand (s : State) : Operand → Except Err (Val × State)
  | .const n => .ok (.int n, s)
  | .copy p => do
    let (_, v) ← s.load P p
    .ok (v, s)
  | .move p => do
    let (a, v) ← s.load P p
    .ok (v, ← s.write a .uninit)

def expr (s : State) : Expr → Except Err (Val × State)
  | .op o => s.operand P o
  | .pair a b => do
    let (v, s) ← s.expr a
    let (w, s) ← s.expr b
    .ok (.pair v w, s)
  | .left a _ => do
    let (v, s) ← s.expr a
    .ok (.left v, s)
  | .right _ b => do
    let (w, s) ← s.expr b
    .ok (.right w, s)

/-- Finds out in which variant the enum in `p` is, and gives the number for it. -/
def tag (s : State) (p : Place) : List Int → Except Err Int
  | [] => .error .invalid
  | [n] => .ok n
  | n :: ns => do
    match ← s.read (← s.addr P p.var p.path) with
    | .left _ => .ok n
    | .right _ => s.tag ⟨p.var, .right :: p.path⟩ ns
    | .uninit => .error (p.missing P)
    | _ => .error .invalid

/-- If there is a value in `p`: nothing on the way there was moved away, and each enum on the way is in the right variant. -/
def holds (s : State) (p : Place) : Except Err Bool :=
  match s.addr P p.var p.path with
  | .ok a => do .ok ((← s.read a) != .uninit)
  | .error .uninit | .error .variant => .ok false
  | .error e => .error e

/-- The next number that the program does not know in advance. -/
def number (s : State) : Val := .int (s.inputs.headD 0)

def rvalue (s : State) : Rvalue → Except Err (Val × State)
  | .make e => s.expr P e
  | .ref _ _ p => do
    let (a, _) ← s.load P p
    .ok (.ref a, s)
  | .box o => do
    let (v, s) ← s.operand P o
    .ok (.box s.next,
      { s with mem := fun b => if b = s.next then some v else s.mem b, next := s.next + 1 })
  | .compute e two => do
    let (_, s) ← s.expr P e
    let t := { s with inputs := s.inputs.tail }
    .ok (if two then .pair s.number (.pair t.number (.int 0)) else s.number, { t with inputs := t.inputs.tail })
  | .tag p values => do .ok (.int (← s.tag P p values), s)
  | .input => .ok (s.number, { s with inputs := s.inputs.tail })

/-- Drops a value: a `Box` drops what it holds and frees its block. What has no value is skipped, as in rustc, which finds
out what has been moved away. For `n` see `check`. -/
def dropVal (s : State) : Nat → Val → Except Err State
  | 0, .box _ => .error .loop
  | n + 1, .box b => do
    let s ← s.dropVal n (← s.read ⟨b, []⟩)
    s.free b
  | n, .pair v w => do
    let s ← s.dropVal n v
    s.dropVal n w
  | n, .left v | n, .right v => s.dropVal n v
  | _, _ => .ok s
termination_by n v => (n, v)

end State

/-- Where a `switch` goes on. -/
def target (cases : List (Int × Node)) (other : Node) (n : Int) : Node := (cases.lookup n).getD other

structure Config where
  node : Node
  st : State

/-- Gives the variable a block, without a value. -/
def State.alloc (s : State) (x : Var) : State :=
  { s with
    env := fun y => if y = x then some s.next else s.env y
    mem := fun b => if b = s.next then some .uninit else s.mem b
    next := s.next + 1 }

/-- One step inside of a function. `none`: it has ended, or calls another one. -/
def step (c : Config) : Except Err (Option Config) :=
  let s := c.st
  match P.code c.node with
  | none | some .ret | some (.call ..) | some .resume => .ok none
  | some .unreachable => .error .invalid
  | some (.goto n) => .ok (some ⟨n, s⟩)
  | some (.assign p e n) => do
    let (v, s) ← s.rvalue P e
    let a ← s.addr P p.var p.path
    let s ← s.write a v
    .ok (some ⟨n, s⟩)
  | some (.drop p n) => do
    let a ← s.addr P p.var p.path
    let v ← s.read a
    -- What a variable owns may be missing, what is behind a reference may not.
    if p.owned P then .ok () else s.check .gone s.next v
    let s ← s.dropVal s.next v
    let s ← s.write a .uninit
    .ok (some ⟨n, s⟩)
  | some (.storageLive x n) =>
    match s.env x with
    | some _ => .error .invalid
    | none => .ok (some ⟨n, s.alloc x⟩)
  | some (.storageDead x n) =>
    match s.env x with
    | none => .ok (some ⟨n, s⟩)
    | some b => do
      let s ← s.free b
      .ok (some ⟨n, { s with env := fun y => if y = x then none else s.env y }⟩)
  | some (.switch o cases other) => do
    let (v, s) ← s.operand P o
    match v with
    | .int n => .ok (some ⟨target cases other n, s⟩)
    | _ => .error .invalid
  | some (.test p yes no) => do .ok (some ⟨if ← s.holds P p then yes else no, s⟩)

/-! ## Calls -/

/-- These variables have a block from the start, as in MIR if there is no `StorageLive` or `StorageDead`. -/
def Fn.alwaysLive (F : Fn) : List Var :=
  (List.range F.vars.length).filter fun x => F.code.all fun
    | .storageLive y _ | .storageDead y _ => y != x
    | _ => true

/-- The function begins: it sees only its own variables. -/
def Fn.enter (F : Fn) (s : State) : State := F.alwaysLive.foldl State.alloc { s with env := fun _ => none }

/-- Moves or copies the arguments to the parameters `x`, `x + 1`, … The caller has the variables `env`, and `s` those of
the function that begins. -/
def State.pass (env : Var → Option Block) (s : State) : List Operand → Var → Except Err State
  | [], _ => .ok s
  | o :: os, x => do
    let (v, t) ← { s with env }.operand P o
    match s.env x with
    | none => .error .uninit
    | some b => State.pass env { (← t.write ⟨b, []⟩ v) with env := s.env } os (x + 1)

/-- Frees the blocks of the variables. -/
def State.leave (s : State) : List Var → Except Err State
  | [] => .ok s
  | x :: xs => do
    match s.env x with
    | none => s.leave xs
    | some b => State.leave { (← s.free b) with env := fun y => if y = x then none else s.env y } xs

/-- A function that waits for the end of a call. -/
structure Frame where
  fn : Nat
  /-- The node with the call. -/
  node : Node
  env : Var → Option Block

/-- A running program. -/
structure Machine where
  fn : Nat
  config : Config
  /-- The one that waits for the running function comes first. -/
  callers : List Frame

/-- One step of the whole program. `none`: it has ended. -/
def Machine.step (K : Crate) (m : Machine) : Except Err (Option Machine) :=
  let s := m.config.st
  match K[m.fn]? with
  | none => .error .invalid
  | some F =>
    match F.code[m.config.node]? with
    | some (.call _ f _ args _ _) => match K[f]? with
      | none => .error .invalid
      | some G => do
        let t ← (G.enter s).pass (F.program K) s.env args 1
        .ok (some ⟨f, ⟨0, t⟩, ⟨m.fn, m.config.node, s.env⟩ :: m.callers⟩)
    | none => .error .invalid
    | some .ret => match m.callers with
      | [] => .ok none
      | w :: ws => match K[w.fn]?.bind (·.code[w.node]?) with
        | some (.call d _ _ _ next _) => do
          let (v, s) ← s.operand (F.program K) (.move ⟨0, []⟩)
          match w.env d with
          | none => .error .uninit
          | some b => do
            let s ← (← s.write ⟨b, []⟩ v).leave (List.range F.vars.length)
            .ok (some ⟨w.fn, ⟨next, { s with env := w.env }⟩, ws⟩)
        | _ => .error .invalid
    -- After a panic the variable for the result has no value.
    | some .resume => match m.callers with
      | [] => .ok none
      | w :: ws => match K[w.fn]?.bind (·.code[w.node]?) with
        | some (.call _ _ _ _ _ none) => .ok none
        | some (.call d _ _ _ _ (some unwind)) => match w.env d with
          | none => .error .uninit
          | some b => do
            let s ← (← s.write ⟨b, []⟩ .uninit).leave (List.range F.vars.length)
            .ok (some ⟨w.fn, ⟨unwind, { s with env := w.env }⟩, ws⟩)
        | _ => .error .invalid
    | some _ => do
      match ← Safety.step (F.program K) m.config with
      | none => .ok none
      | some c => .ok (some { m with config := c })

def Crate.main (K : Crate) : Fn := K[0]?.getD { sig := ⟨0, [], [], .int⟩, locals := [], code := [] }

/-- `main` begins. Memory is empty. (`main` should have no parameters: they would not get a value.) -/
def Crate.start (K : Crate) (inputs : List Int) : Machine where
  fn := 0
  config := ⟨0, K.main.enter { env := fun _ => none, mem := fun _ => none, next := 0, inputs }⟩
  callers := []

/-- `Reaches K c d`: the program gets from `c` to `d` in some number of steps. -/
inductive Reaches (K : Crate) : Machine → Machine → Prop
  | refl {c} : Reaches K c c
  | step {c d e} : Reaches K c d → d.step K = .ok (some e) → Reaches K c e

end Safety
