/-
Random programs for the tests, and wrong versions of the facts to test the tests. Not part of the proof.
-/
import Safety.Facts
import VP.AlphaCheck

namespace Testing
open Safety

structure Gen where
  rng : StdGen
  region : Nat := 0
  /-- Expressions like `(a, (b, c))` are made in one instruction. rustc needs two for this if both are tuples. -/
  nested : Bool := true
  /-- Values are moved out from behind a reference, as `mem::replace` does it. rustc only allows this in `unsafe` code. -/
  takes : Bool := true
  /-- Then a new value is put there. Only a wrong version does not do it. -/
  refill : Bool := true
abbrev G := StateM Gen
instance : Inhabited Ty := ⟨.int⟩
instance : Inhabited Operand := ⟨.const 0⟩
instance : Inhabited Fn := ⟨⟨⟨0, [], [], .int⟩, [], []⟩⟩

/-- A function together with the program that it belongs to. -/
structure Ctx where
  K : Crate
  F : Fn
  /-- The number of the function, if it matters. -/
  index : Nat := 0
  /-- For the facts as rustc makes them (`Fn.splitFacts`). -/
  own : List (Region × Region) := []
  /-- What is in a variant of an enum is only used after a `match`. -/
  certain : Bool := false
  deriving Inhabited

namespace Ctx
variable (C : Ctx)
def vars : List Ty := C.F.vars
def code : List Instr := C.F.code
def nodes : List (Node × Instr) := C.F.nodes
def loans : List (Node × Loan) := C.F.loans C.K
/-- Without `own` this is `C.F.facts C.K`. -/
def facts : VP.Facts := C.F.splitFacts C.K C.own
def directions : VP.Directions := C.F.directions
def loan (n : Node) : Option Loan := (C.F.program C.K).loan n
def ty (x : Var) : Ty := (C.F.program C.K).ty x
def valid : Bool := C.F.valid C.K
def withCode (code : List Instr) : Ctx := { C with F := { C.F with code } }
def push (i : Instr) : Ctx := C.withCode (C.code ++ [i])
end Ctx
instance : Coe Ctx Program := ⟨fun C => C.F.program C.K⟩

/-- A program without calls. Its variables are numbered from 0 here, but in a function 0 is for the result. -/
structure Single where
  vars : List Ty
  code : List Instr
  deriving Inhabited

namespace Single
def place (p : Place) : Place := { p with var := p.var + 1 }
def operand : Operand → Operand
  | .const n => .const n
  | .copy p => .copy (place p)
  | .move p => .move (place p)
def expr : Expr → Expr
  | .op o => .op (operand o)
  | .pair a b => .pair (expr a) (expr b)
  | .left a t => .left (expr a) t
  | .right t b => .right t (expr b)
def rvalue : Rvalue → Rvalue
  | .make e => .make (expr e)
  | .ref r m p => .ref r m (place p)
  | .box o => .box (operand o)
  | .compute e two => .compute (expr e) two
  | .tag p values => .tag (place p) values
  | .input => .input
def instr : Instr → Instr
  | .assign p e n => .assign (place p) (rvalue e) n
  | .drop p n => .drop (place p) n
  | .storageLive x n => .storageLive (x + 1) n
  | .storageDead x n => .storageDead (x + 1) n
  | .switch o cases other => .switch (operand o) cases other
  | .test p yes no => .test (place p) yes no
  | .call d f ρ args n u => .call (d + 1) f ρ (args.map operand) n u
  | .goto n => .goto n
  | .ret => .ret
  | .resume => .resume
  | .unreachable => .unreachable
def main (P : Single) : Fn := { sig := ⟨0, [], [], .int⟩, locals := P.vars, code := P.code.map instr }
def crate (P : Single) : Crate := [P.main]
end Single

@[match_pattern] abbrev use (o : Operand) : Rvalue := .make (.op o)

def rand (n : Nat) : G Nat := modifyGet fun g => let (v, r) := randNat g.rng 0 (n - 1); (v, { g with rng := r })
def pick {α : Type} [Inhabited α] (l : List α) : G α := return l[← rand l.length]?.getD default
def pick? {α : Type} (l : List α) : G (Option α) := return l[← rand l.length]?
def fresh : G Region := modifyGet fun g => (g.region, { g with region := g.region + 1 })

def randTy : Nat → G Ty
  | 0 => return .int
  | d + 1 => do
    match ← rand 11 with
    | 0 => return .int
    | 1 | 2 => return .box (← randTy d)
    | 3 | 4 => return .ref (← fresh) .shr (← randTy d)
    | 5 | 6 | 7 => return .ref (← fresh) .mut (← randTy d)
    | 8 | 9 => return .pair (← randTy d) (← randTy d)
    | _ => return .sum (← randTy d) (← randTy d)

/-- Another type of the same shape, now and then with a lifetime that is used elsewhere. -/
def rename : Ty → G Ty
  | .int => return .int
  | .box t => return .box (← rename t)
  | .ref _ m t => do
    let n := (← get).region
    let r ← if n > 0 ∧ (← rand 12) = 0 then rand n else fresh
    return .ref r m (← rename t)
  | .pair t u => return .pair (← rename t) (← rename u)
  | .sum t u => return .sum (← rename t) (← rename u)
  | .named n co inv => return .named n (← co.mapM fun _ => fresh) (← inv.mapM fun _ => fresh)
  | .recur d i => return .recur (← rename d) i
  | .var i => return .var i

/-- A type that contains itself: a list, a tree or something like that, with values of the type `t` in it. -/
def randRecur (t : Ty) : G Ty := do
  let next (i : Nat) : G Ty := do
    match ← rand 5 with
    | 0 | 1 => return .box (.var i)
    | 2 | 3 => return .ref (← fresh) .mut (.var i)
    | _ => return .ref (← fresh) .shr (.var i)
  match ← rand 7 with
  | 0 | 1 => return .recur (.pair (.sum .int (.pair t (← next 0))) .int) 0
  | 2 => return .recur (.pair (.pair t (.sum .int (← next 0))) .int) 0
  | 3 | 4 => return .recur (.pair (.sum t (← next 0)) .int) 0
  | 5 => return .recur (.pair (.sum .int (.pair (← next 0) (← next 0))) .int) 0
  | _ => return .recur (.pair (.sum .int (← next 1)) (.pair (.pair t (.var 0)) .int)) (← rand 2)

/-- All paths up to this length that exist in the type. -/
def paths (t : Ty) : Nat → List (List Proj)
  | 0 => [[]]
  | k + 1 => [] :: (paths t k).flatMap fun π =>
    (([.deref, .fst, .snd, .left, .right] : List Proj).map (· :: π)).filter fun π => (t.at π).isSome

def places (vars : List Ty) : List Place :=
  vars.zipIdx.flatMap fun (t, x) => (paths t 5).map (⟨x, ·⟩)

def Ctx.places (P : Ctx) : List Place :=
  (Testing.places P.vars).filter fun p => !P.certain || !p.path.any (· matches .left | .right)

/-- To drop such a value frees something. -/
def hasBox : Ty → Bool
  | .int | .ref .. | .named .. | .var _ => false
  | .box _ => true
  | .recur d _ => hasBox d
  | .pair t u | .sum t u => hasBox t || hasBox u

/-- The operands of the shape `t` with variables in `init`. -/
def operands (P : Ctx) (init : List Var) (t : Ty) : List Operand :=
  (P.places.filter fun p => init.contains p.var && (p.ty P).map Ty.erase == some t.erase).flatMap fun p =>
    ([.copy p, .move p] : List Operand).filter fun o => (o.ty P).isSome

def randExpr (P : Ctx) (init : List Var) : Nat → Ty → G (Option Expr)
  | 0, t => return (← pick? (operands P init t ++ if t == .int then [.const 0, .const 1] else [])).map .op
  | k + 1, t => do
    let ops := operands P init t ++ if t == .int then [.const 0, .const 1] else []
    let plain := return (← pick? ops).map .op
    if !ops.isEmpty && (← rand 3) = 0 then return ← plain
    match t with
    | .pair t u =>
      let (some a, some b) := (← randExpr P init k t, ← randExpr P init k u) | plain
      return some (.pair a b)
    | .sum t u =>
      let a ← randExpr P init k t
      let b ← randExpr P init k u
      let left ← rand 4
      match a, b with
      | some a, none => return some (.left a (← rename u))
      | none, some b => return some (.right (← rename t) b)
      | some a, some b => if left ≠ 0 then return some (.left a (← rename u)) else return some (.right (← rename t) b)
      | none, none => plain
    | _ => plain

/-- A way to make a value of the shape `t` from the variables in `init`. -/
def randRvalue (P : Ctx) (init : List Var) (t : Ty) (often : Nat := 3) : G (Option Rvalue) := do
  let depth := if (← get).nested then 3 else 1
  let made := do
    if t matches .recur .. then
      -- a new struct or enum has the type of the definition
      if let some e ← randExpr P init depth t.unfold then
        if !(e matches .op _) then return some (.make e)
    return (← randExpr P init depth t).map .make
  if (← rand often) = 0 then return ← made
  let ps := P.places.filter fun p => init.contains p.var
  match t with
  | .int =>
    match ← rand 4 with
    | 0 => return some .input
    | 1 =>
      let some p ← pick? (ps.filter fun p => (p.ty P).map Ty.unfold matches some (.sum _ _)) | made
      return some (.tag p [0, 1])
    | 2 =>
      let some a ← pick? (operands P init .int) | made
      return some (.compute (.pair (.op a) (.op (← pick (operands P init .int ++ [.const 1])))) false)
    | _ => made
  | .box u =>
    let some o ← pick? (operands P init u ++ if u == .int then [.const 7] else []) | made
    return some (.box o)
  | .ref _ m u =>
    let some p ← pick? (ps.filter fun p => p.var ≠ 0 && (m == .shr || p.mutable P) && (p.ty P).map Ty.erase == some u.erase) | made
    return some (.ref (← fresh) m p)
  | _ => made

/-- The variables that are moved, or a part of them. -/
def moved : Rvalue → List Var
  | .make e => go e
  | .box o => go (.op o)
  | .compute e _ => go e
  | _ => []
where go : Expr → List Var
  | .op (.move p) => [p.var]
  | .op _ => []
  | .pair a b => go a ++ go b
  | .left a _ | .right _ a => go a

/-- The function `panic!()`: a run ends in it, or goes on in a caller that has something to do after a panic. -/
def panic : Fn := { sig := ⟨0, [], [], .int⟩, locals := [], code := [.resume] }
def isPanic (F : Fn) : Bool := F.code = [.resume]

/-- The same instruction, which goes on elsewhere. -/
def _root_.Safety.Instr.retarget (to : Node → Node) : Instr → Instr
  | .assign p e n => .assign p e (to n)
  | .drop p n => .drop p (to n)
  | .storageLive x n => .storageLive x (to n)
  | .storageDead x n => .storageDead x (to n)
  | .goto n => .goto (to n)
  | .switch o cases other => .switch o (cases.map fun (k, n) => (k, to n)) (to other)
  | .test p yes no => .test p (to yes) (to no)
  | .call d f ρ args n u => .call d f ρ args (to n) (u.map to)
  | .ret => .ret
  | .resume => .resume
  | .unreachable => .unreachable

/-- A call of one of the other functions, or of the function itself, and the variables that have a value after it. -/
def randCall (P : Ctx) (init : List Var) (next : Node) : G (Option (Instr × List Var)) := do
  if P.K.length < 2 then return none
  -- mostly a later function: otherwise most programs would call each other without end
  let first := if (← rand 10) = 0 then 1 else P.index + 1
  if P.K.length ≤ first then return none
  let mut f := first + (← rand (P.K.length - first))
  -- not too many that only panic, above all not in `main`
  if (P.K[f]?.any isPanic) ∧ (← rand (if P.index = 0 then 8 else 2)) ≠ 0 then f := first + (← rand (P.K.length - first))
  let some G := P.K[f]? | return none
  let mut args := []
  let mut init := init
  for t in G.sig.inputs do
    let some o ← pick? (operands P init t ++ if t == .int then [.const 0, .const 1] else []) | return none
    args := args ++ [o]
    init := init.filter (!(moved (use o)).contains ·)
  let some d ← pick? ((List.range P.vars.length).filter fun x => (P.ty x).erase == G.sig.output.erase) | return none
  let mut ρ := []
  for _ in List.range G.sig.lifetimes do ρ := ρ ++ [← fresh]
  return some (.call d f ρ args next none, d :: init.filter (· != d))

/-- Uses one of these places. -/
def randUse (P : Ctx) (init : List Var) (ps : List Place) (next : Node) : G (Option (Instr × List Var)) := do
  let some p ← pick? ps | return none
  let some t := p.ty P | return none
  let to := (List.range P.vars.length).filter fun x => x ≠ p.var && (P.ty x).erase == t.erase
  match ← rand 4 with
  | 0 => if hasBox t then return some (.drop p next, init) else return none
  | 1 =>
    if !p.mutable P then return none
    let some e ← randRvalue P init t | return none
    return some (.assign p e next, init.filter (!(moved e).contains ·))
  | 2 =>
    let refs := (P.vars.zipIdx.filterMap fun (v, x) => match v with
      | .ref _ m s => if s.erase == t.erase then some (x, m) else none
      | _ => none)
    let some (x, m) ← pick? refs | return none
    return some (.assign ⟨x, []⟩ (.ref (← fresh) m p) next, x :: init)
  | _ =>
    let some x ← pick? to | return none
    let o := if (Operand.copy p).ty P |>.isSome then Operand.copy p else .move p
    return some (.assign ⟨x, []⟩ (use o) next, x :: init)

/-- Uses a part of a variable that can be used without the lifetimes in the rest of it. -/
def randPart (P : Ctx) (init : List Var) (next : Node) : G (Option (Instr × List Var)) := do
  let u := P.F.sig.lifetimes
  randUse P init (P.places.filter fun p =>
    init.contains p.var && p.plain P u && (P.ty p.var).regions.any (u ≤ ·)) next

/-- A random instruction for node `n`, and the variables that probably have a value after it. With `branchy` there
are many branches: only then do the two rule sets differ now and then. -/
def randInstr (branchy gives : Bool) (P : Ctx) (stack init : List Var) (n len : Nat) : G (Instr × List Var) := do
  let next ← if (← rand (if branchy then 9 else 30)) = 0 then rand len else pure (n + 1)
  -- with `gives`: towards the end something that was borrowed is given up, and what has the reference is used without it
  if (P.code.getLast?.any fun i => i matches .drop .. | .storageDead ..) && (← rand 3) ≠ 0 then
    if let some r ← randPart P init next then return r
  if gives && len < n + 7 && (← rand 2) = 0 then
    let borrowed := P.code.filterMap fun
      | .assign _ (.ref _ _ q) _ => if q.owned P && init.contains q.var then some q.var else none
      | _ => none
    if let some x ← pick? borrowed then
      if stack.contains x then return (.storageDead x (n + 1), init.filter (· != x))
      if hasBox (P.ty x) then return (.drop ⟨x, []⟩ (n + 1), init.filter (· != x))
  if (← rand 4) = 0 then
    if let some r ← randCall P init next then return r
  let ps := P.places.filter fun p => p.mutable P && (p.path = [] || init.contains p.var)
  match ← rand (if branchy then 32 else 24) with
  | 0 | 1 | 2 =>
    let some x ← pick? stack | return (.goto next, init)
    match P.code.getLast? with
    | some (.storageDead y _) => return (.storageLive y next, init)
    | _ => return (.storageDead x next, init.filter (· != x))
  | 3 | 4 | 5 =>
    let some p ← pick? (ps.filter fun p => init.contains p.var && (p.ty P).any hasBox) | return (.goto next, init)
    return (.drop p next, if p.path = [] then init.filter (· != p.var) else init)
  | 7 | 8 =>
    -- mostly for a variable that can be empty here: one of those that were given a value, or a part of it
    let ps := P.places.filter fun p => p.owned P && (p.path = [] || init.contains p.var)
    let some p ← pick? (ps.filter fun p => (p.ty P).any hasBox) | return (.goto next, init)
    if (← rand 2) = 0 then return (.test p next (← rand len), init) else return (.test p (← rand len) next, init)
  | 6 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    let some o ← pick? (operands P init .int ++ [.const 0, .const 1]) | return (.goto next, init)
    return (.switch o [(0, next)] (← rand len), init)
  | _ =>
    let some p ← pick? ps | return (.goto next, init)
    let some t := p.ty P | return (.goto next, init)
    let some e ← randRvalue P init t | return (.goto next, init)
    let init := init.filter (!(moved e).contains ·)
    return (.assign p e next, if p.path = [] then p.var :: init else init)

/-- A `match`: the number of a variant, a `switch`, and some code for each variant, which often uses what is in it. Some of the
other instructions are between these. The code begins at node `n`. -/
def randMatch (P : Ctx) (stack init : List Var) (n len : Nat) : G (List Instr) := do
  let sum := fun (p : Place) => (p.ty P).map Ty.unfold matches some (.sum _ _)
  let ps := P.places.filter fun p => init.contains p.var && sum p
  -- mostly one that is not in a variant of another enum
  let plain := ps.filter fun p => !p.path.any (· matches .left | .right)
  let some p ← pick? (if !plain.isEmpty && (← rand 5) ≠ 0 then plain else ps) | return []
  let some t ← pick? ((List.range P.vars.length).filter fun x => P.ty x == .int && x ≠ p.var) | return []
  let last : Place := ⟨p.var, .right :: p.path⟩
  -- the third variant is in the second one
  let three := sum last && (← rand 2) = 0
  let ways : List Place := if three then [⟨p.var, .left :: p.path⟩, ⟨p.var, .left :: last.path⟩, ⟨p.var, .right :: last.path⟩]
    else [⟨p.var, .left :: p.path⟩, last]
  let other : G Instr := do
    if (← rand 3) = 0 then return (← randInstr false false P stack init n len).1
    -- the enum, or something around it, gets a new value or is borrowed
    let some q ← pick? (P.places.filter fun q => q.var = p.var && q.path.isSuffixOf p.path && q.mutable P) | return .goto n
    let some t := q.ty P | return .goto n
    let refs := P.vars.zipIdx.filter fun (v, x) => x ≠ p.var && match v with | .ref _ .mut s => s.erase == t.erase | _ => false
    if (← rand 3) = 0 then
      if let some (_, x) ← pick? refs then return .assign ⟨x, []⟩ (.ref (← fresh) .mut q) n
    return ((← randRvalue P init t).map (.assign q · n)).getD (.goto n)
  let mut code := [.assign ⟨t, []⟩ (.tag p (List.range ways.length |>.map Int.ofNat)) (n + 1)]
  if (← rand 4) = 0 then code := code ++ [(← other).retarget fun _ => n + 2]
  let switch := code.length
  -- where the code for each variant is, and what comes after it
  let size := 1 + (← rand 3)
  let start := fun (j : Nat) => n + switch + 2 + j * size
  let stop := start ways.length
  let mut to := []
  for j in List.range ways.length do to := to ++ [((j : Int), start (← if (← rand 6) = 0 then rand ways.length else pure j))]
  -- mostly a case for each variant, and nothing else can happen
  let drop ← rand (ways.length * 3)
  let mut rest := n + switch + 1
  if let some (_, m) := to[drop]? then
    to := to.eraseIdx drop
    if (← rand 5) ≠ 0 then rest := m
  code := code ++ [.switch (.copy ⟨t, []⟩) to rest, .unreachable]
  for (w, j) in ways.zipIdx do
    for k in List.range size do
      let next := if k + 1 = size then stop else start j + k + 1
      -- now and then it looks into another variant
      let any ← pick? ways
      let w := if (← rand 5) = 0 then any.getD w else w
      let within := (places P.vars).filter fun q => q.var = w.var && w.path.isSuffixOf q.path
      let i ← if (← rand 3) = 0 then other else pure (((← randUse P init within next).map (·.1)).getD (.goto next))
      code := code ++ [i.retarget fun _ => next]
  return code

/-- The types of the parts of a value, up to the next pointers. -/
def parts : Nat → Ty → List Ty
  | 0, t => [t]
  | k + 1, t => match t.unfold with
    | .pair u v | .sum u v => parts k u ++ parts k v ++ [t]
    | _ => [t]

/-- A type, and what is needed to make values of it: variables of the types it points to or consists of. -/
def family (t : Ty) : Nat → G (List Ty)
  | 0 => return [t]
  | k + 1 => match t with
    | .int | .named .. | .var _ => return [t]
    | .recur .. => return (← ((parts 4 t).filter (· ≠ .int)).mapM rename) ++ [t]
    | .box u | .ref _ _ u => do
      let l ← family (← rename u) k
      if (← rand 3) = 0 then return l ++ [t, ← rename t] else return l ++ [t]
    | .pair u v => do
      let part (u : Ty) : G (List Ty) := do if u == .int then return [] else family (← rename u) k
      return (← part u) ++ (← part v) ++ [t]
    | .sum u v => do
      let part (u : Ty) : G (List Ty) := do if u == .int then return [] else family (← rename u) k
      if (← rand 2) = 0 then return (← part u) ++ [t] else return (← part u) ++ (← part v) ++ [t]

/-- One or two pointers to a box, sometimes with a struct or an enum on the way. -/
def boxTy : G Ty := do
  let wrap (t : Ty) : G Ty := do
    match ← rand 7 with
    | 0 | 1 => return .pair t .int
    | 2 => return .pair t (← rename t)
    | 3 | 4 => return .sum t .int
    | 5 => return .sum t (← rename t)
    | _ => return .pair .int t
  let mut t := .box .int
  if (← rand 6) = 0 then t ← randRecur (← pick [.int, t])
  if (← rand 2) = 0 then t ← wrap t
  for _ in List.range (1 + (← rand 2)) do
    t ← match ← rand 4 with
      | 0 => pure (.box t)
      | 1 => pure (.ref (← fresh) .shr t)
      | _ => pure (.ref (← fresh) .mut t)
    if (← rand 4) = 0 then t ← wrap t
  return t

/-- Moves a value out from behind a reference, and puts another one there. This one can also come from behind a reference, so there
is `mem::replace` and `mem::swap`. The code begins at node `n`. The second result: the variables that probably have a value after
it. -/
def randTakes (P : Ctx) (init : List Var) (n : Node) : G (List Instr × List Var) := do
  let behind := P.places.filter fun p => p.mutable P && !p.owned P
  -- mostly with variables that nothing refers to: otherwise most of these programs would be wrong
  let free := fun (x : Var) => !P.code.any fun | .assign _ (.ref _ _ q) _ => q.var == x | _ => false
  let careful := (← rand 6) ≠ 0
  let same := fun (p q : Place) => (p.ty P).map Ty.erase == (q.ty P).map Ty.erase && !p.overlaps q
  let boxes := behind.filter fun p => init.contains p.var && (p.ty P).any fun t => t != .int
  let some p ← pick? boxes | return ([], init)
  -- first a place for the value
  let some d ← pick? (P.places.filter fun d => d.mutable P && same d p && (d.path = [] || init.contains d.var) &&
    (!careful || !d.owned P || free d.var)) | return ([], init)
  let mut code : List (Place × Expr) := [(d, .op (.move p))]
  let mut init := if d.path = [] then d.var :: init else init
  let mut p := p
  for _ in List.range (← rand 3) do
    if let some q ← pick? (behind.filter fun q => init.contains q.var && same p q) then
      code := code ++ [(p, .op (.move q))]
      p := q
  if (← get).refill then
    let mut found := none
    for _ in List.range 4 do
      if !found.any Expr.moves then found ← randExpr P (init.filter fun x => !careful || free x) (if (← get).nested then 3 else 1) ((p.ty P).getD .int)
    let some e := found.filter Expr.moves | return ([], init)
    code := code ++ [(p, e)]
    init := init.filter (!(moved (.make e)).contains ·)
  return (code.zipIdx.map fun ((p, e), j) => .assign p (.make e) (n + j + 1), init)

/-- Code for a function with this signature and these variables. With `swaps` it is mostly about moving values out from behind
references. -/
def randBody (P₀ : Ctx) (swaps : Bool := false) : G Fn := do
  let mut P₀ := P₀
  -- variables for what is behind a reference
  if (← get).takes ∧ (← rand 2) = 0 then
    if let some p ← pick? (P₀.places.filter fun p => p.mutable P₀ && !p.owned P₀ && (p.ty P₀).any fun t => t != .int) then
      let t := (p.ty P₀).getD .int
      P₀ := { P₀ with F := { P₀.F with locals := P₀.F.locals ++ [← rename t, ← rename t] } }
  let params := P₀.F.sig.inputs.length
  let mut stack := []
  for x in List.range P₀.vars.length do
    if x > params ∧ (← rand 3) = 0 then stack := x :: stack
  let branchy := !swaps ∧ (← rand 2) = 0
  let gives := (← rand 3) = 0
  let extra := (if P₀.K.length < 2 then 5 else 2) + (← rand (if branchy then 16 else 8))
  let len := stack.length + (P₀.vars.length - params) + 3 + extra + 2
  -- the nodes with calls, and the variables that have a value if they panic
  let mut calls := []
  let mut P := P₀.withCode (stack.zipIdx.map fun (x, n) => .storageLive x (n + 1))
  let mut init := List.range' 1 params
  -- first give most variables a value
  for (t, x) in P.vars.zipIdx do
    if 1 ≤ x ∧ x ≤ params then continue
    let e ← if (← rand 8) = 0 then pure none else randRvalue P init t 12
    match e with
    | some e =>
      P := P.push (.assign ⟨x, []⟩ e (P.code.length + 1))
      init := x :: init.filter (!(moved e).contains ·)
    | none => P := P.push (.goto (P.code.length + 1))
  -- calls
  for _ in List.range 2 do
    if P.F.sig.lifetimes = 0 ∨ (← rand 4) = 0 then
      match ← randCall P init (P.code.length + 1) with
      | some (i, init') =>
        calls := (P.code.length, init'.filter (!i.defs.contains ·)) :: calls
        P := P.push i; init := init'
      | none => P := P.push (.goto (P.code.length + 1))
    else P := P.push (.goto (P.code.length + 1))
  -- a function may leave a reference in what its parameters point to
  let mut stored : Instr := .goto (P.code.length + 1)
  if params > 0 ∧ (← rand 2) = 0 then
    let ps := P.places.filter fun p => 1 ≤ p.var && p.var ≤ params && p.path != [] && p.mutable P && init.contains p.var
    if let some p ← pick? (ps.filter fun p => (p.ty P).any fun t => !t.regions.isEmpty) then
      if let some e ← randRvalue P init ((p.ty P).getD .int) then
        init := init.filter (!(moved e).contains ·)
        stored := .assign p e (P.code.length + 1)
  P := P.push stored
  let mut pending := []
  for n in List.range' P.code.length extra do
    if let i :: rest := pending then
      P := P.push i
      pending := rest
      continue
    if (← rand 6) = 0 then
      if let i :: rest ← randMatch P stack init n len then
        if n + rest.length + 3 < len then
          P := P.push i
          pending := rest
          continue
    if (← get).takes ∧ (← rand (if swaps then 2 else 5)) = 0 then
      let (code, init') ← randTakes P init n
      if let i :: rest := code then
        if n + rest.length + 3 < len then
          P := P.push i
          pending := rest
          init := init'
          continue
    let mut (i, init') ← randInstr branchy gives P stack init n len
    -- something behind a reference is only dropped if the next instruction puts a new value there
    if let .drop p next := i then
      if !p.owned P then
        i := .goto next
        for _ in List.range 4 do
          if pending.isEmpty then
            if let some e ← randExpr P init (if (← get).nested then 3 else 1) ((p.ty P).getD .int) then
              if e.moves ∧ n + 3 < len then
                i := .drop p (n + 1)
                pending := [.assign p (.make e) (if next = n + 1 then n + 2 else next)]
                init' := init'.filter (!(moved (.make e)).contains ·)
    init := init'
    if i matches .call .. then calls := (n, init.filter (!i.defs.contains ·)) :: calls
    P := P.push i
  -- most functions return something
  let mut e := none
  if P₀.K.length ≥ 2 ∧ !(init.contains 0 ∧ (← rand 3) = 0) then
    for _ in List.range 4 do
      if e.isNone then e ← randRvalue P init P.F.sig.output 2
  P := P.push (match e with
    | some e => .assign ⟨0, []⟩ e (len - 1)
    | none => .goto (len - 1))
  P := P.push .ret
  -- what happens after a panic: jumps stay in this part, and calls in it have no such part of their own
  for (call, valued) in calls do
    if (← rand 4) = 0 then continue
    let first := P.code.length
    let count := 1 + (← rand 5)
    init := valued
    for n in List.range' first count do
      let (i, init') ← randInstr false false P stack init n (first + count + 1)
      let i := match i with
        | .drop p next => if p.owned P then i else .goto next
        | _ => i
      P := P.push (i.retarget fun m => if m = n + 1 then m else first + m % (count + 1))
      init := init'
    P := (P.push .resume).withCode ((P.push .resume).code.modify call fun
      | .call d f ρ args next _ => .call d f ρ args next (some first)
      | i => i)
  return P.F

/-- The type with lifetimes below `n`. -/
def within (n : Nat) : Ty → G Ty
  | .int => return .int
  | .box t => return .box (← within n t)
  | .ref _ m t => return .ref (← rand n) m (← within n t)
  | .pair t u => return .pair (← within n t) (← within n u)
  | .sum t u => return .sum (← within n t) (← within n u)
  | .named k co inv => return .named k (← co.mapM fun _ => rand n) (← inv.mapM fun _ => rand n)
  | .recur d i => return .recur (← within n d) i
  | .var i => return .var i

/-- The lifetimes in a type, if those of the definitions around it are `all`. -/
def inside (all : List Region) : Ty → List Region
  | .var _ => all
  | .box t => inside all t
  | .ref r _ t => r :: inside all t
  | .pair t u | .sum t u => inside all t ++ inside all u
  | t => t.regions

/-- What a type says about its lifetimes: `&'a &'b T` only exists if `'b: 'a`. A type that contains itself behind a `&'a` has
only lifetimes that are at least `'a`. -/
def implied (all : List Region) : Ty → List (Region × Region)
  | .int | .named .. | .var _ => []
  | .box t => implied all t
  | .recur t _ => implied t.regions t
  | .ref r _ t => ((inside all t).filter (· != r)).map (·, r) ++ implied all t
  | .pair t u | .sum t u => implied all t ++ implied all u

def randSig : G Sig := do
  let n := 1 + (← rand 3)
  let base ← if (← rand 4) = 0 then randTy 2 else boxTy
  let l ← family base 2
  let output ← if (← rand 5) = 0 then pure .int else pick (base :: l)
  let mut inputs := []
  if !base.regions.isEmpty ∧ (← rand 3) = 0 then
    inputs := [← within n (.ref 0 .mut base), ← within n base]
  for _ in List.range ((if inputs.isEmpty then 1 else 0) + (← rand 3)) do inputs := inputs ++ [← within n (← pick (base :: l))]
  let output ← within n output
  return { lifetimes := n, inputs, output, bounds := ((output :: inputs).flatMap (implied [])).eraseDups }

/-- Now and then a variable that has a reference of one of these types beside something without lifetimes. -/
def withPart (vars : List Ty) : G (List Ty) := do
  if (← rand 3) ≠ 0 then return []
  let some t ← pick? (vars.filter fun t => t matches .ref ..) | return []
  let t ← rename t
  match ← rand 4 with
  | 0 => return [.int, .pair t .int]
  | 1 => return [.int, .pair .int (.pair t .int)]
  | _ => return [.box .int, .pair t (.box .int)]

/-- Variables with which a result can be made, and those for a call. -/
def randLocals (K : Crate) (sig : Sig) : G (List Ty) := do
  let mut l := []
  if let some G ← pick? (K.drop 1) then
    if K.length < 2 ∨ sig.lifetimes = 0 ∨ (← rand 3) = 0 then
      l := l ++ [← rename G.sig.output]
      for t in G.sig.inputs do l := l ++ (← family (← rename t) 2)
  if sig.lifetimes > 0 then l := l ++ (← family (← rename sig.output) 2)
  l := l.take 10
  return l ++ (← withPart (sig.inputs ++ l))

/-- Declares most relations between lifetimes that the functions need. -/
def declare (K : Crate) : G Crate := do
  let mut K := K
  for _ in List.range 3 do
    for i in List.range K.length do
      let some F := K[i]? | continue
      let some o := VP.check (F.facts K) | continue
      let missing := (o.subsetErrors.toList.map fun (a, b, _) => (a, b)).eraseDups
      K := K.set i { F with sig := { F.sig with bounds := F.sig.bounds ++ missing } }
  return K

/-- How the run ends, and the functions and nodes on the way. -/
def run (K : Crate) : Nat → Machine → List (Nat × Node) → (String × List (Nat × Node))
  | 0, _, tr => ("steps", tr.reverse)
  | k + 1, m, tr =>
    let tr := (m.fn, m.config.node) :: tr
    match m.step K with
    | .error .freed => ("FREED", tr.reverse)
    | .error .gone => ("GONE", tr.reverse)
    | .error .loop => ("LOOP", tr.reverse)
    | .error .uninit => ("uninit", tr.reverse)
    | .error .variant => ("variant", tr.reverse)
    | .error .invalid => ("invalid", tr.reverse)
    | .ok none => ("end", tr.reverse)
    | .ok (some m) => run K k m tr

/-- Runs the program, and where an instruction has nothing to work on, a jump takes its place. -/
def repair (K : Crate) (inputs : List Int) : Nat → Crate
  | 0 => K
  | k + 1 =>
    let (r, tr) := run K 150 (K.start inputs) []
    if r != "uninit" && r != "variant" && r != "invalid" then K else
      match tr.getLast? with
      | none => K
      | some (f, n) => match K[f]? with
        | none => K
        | some F => match (F.code[n]?.map Instr.succs).bind List.head? with
          | none => K
          | some m => repair (K.set f { F with code := F.code.set n (.goto m) }) inputs k

/-- One function that is mostly about moving values out from behind references. It has a few values of the same type, and references
to some of them. -/
def randSwaps : G Crate := do
  modify fun g => { g with region := 1 }
  let t ← match ← rand 6 with
    | 0 | 1 => pure (.box .int)
    | 2 => pure (.sum .int (.pair (.box .int) .int))
    | 3 => pure (.ref (← fresh) .shr (.box .int))
    | _ => boxTy
  let r : Ty := .ref (← fresh) .mut (← rename t)
  let mut more : List Ty := []
  if (← rand 3) = 0 then more := [.ref (← fresh) .mut (← rename r)]
  let vars := [.int, .box .int, .box .int, t, ← rename t, ← rename t, r, ← rename r, ← rename t, ← rename t] ++ more
  return [← randBody (swaps := true) { K := [], F := { sig := ⟨0, [], [], .int⟩, locals := vars, code := [] }, certain := (← rand 2) = 0 }]

/-- One function as in the earlier stages, or `main` and one or two others. -/
def randCrate : G Crate := do
  let main : Sig := ⟨0, [], [], .int⟩
  let certain := (← rand 2) = 0
  if (← rand 5) = 0 then
    modify fun g => { g with region := 1 }
    let mut vars ← family (← if (← rand 3) = 0 then randTy 3 else boxTy) 3
    if vars.length < 4 then vars := vars ++ (← family (← randTy 3) 3)
    vars := vars ++ (← withPart vars)
    return [← randBody { K := [], F := { sig := main, locals := vars, code := [] }, certain }]
  let mut K : Crate := [⟨main, [], []⟩]
  for _ in List.range (1 + (← rand 2)) do K := K ++ [⟨← randSig, [], []⟩]
  if (← rand 3) ≠ 0 then K := K ++ [panic]
  for i in List.range K.length do
    let some F := K[i]? | continue
    if isPanic F then continue
    modify fun g => { g with region := F.sig.lifetimes }
    let F := { F with locals := ← randLocals K F.sig }
    K := K.set i (← randBody { K, F, index := i, certain })
  if (← rand 5) = 0 then return K else declare K

/-- The instruction moves a value out from behind a reference. -/
def takes (P : Ctx) : Instr → Bool
  | .assign _ (.make (.op (.move p))) _ => !p.owned P
  | _ => false

/-- With 35, the program is still called valid if nothing is put in the place of such a value. -/
def validWrong (kind : Nat) (K : Crate) : Bool :=
  if kind ≠ 35 then K.valid else K.all fun F =>
    let P : Ctx := { K, F }
    F.sig.closed && F.inRange K && F.code.all fun i => i.regular F && match i with
      | .assign d (.make (.op (.move p))) _ => if !takes P i then i.wellTyped P else
        d.mutable P && p.mutable P && (d.ty P).isSome && (d.ty P).map Ty.erase == (p.ty P).map Ty.erase && !d.overlaps p
      | i => i.wellTyped P

/-- Two instructions that are the same as `d = mem::replace(&mut p, e)`: the first one, at node `n`, moves the value out of `p`,
and the second one, to which the program only gets from there, stores `e`. The result must not change `e`. So `d` is a variable:
with `*d` it could be in what `e` moves. -/
def replaces (P : Ctx) (n : Node) : Option (Place × Place × Expr) := do
  let some (.assign d (.make (.op (.move p))) m) := P.code[n]? | none
  let some (.assign _ (.make e) next) := P.code[m]? | none
  guard (!p.owned P && !takes P (.assign p (.make e) next) && m ≠ 0 && (P.code.filter (·.succs.contains m)).length = 1)
  guard (d.path = [] && e.places.all (·.var ≠ d.var))
  return (d, p, e)

open VP.Sanity
/-- This version is not wrong: to use a part of a variable is to use all of it, as in rustc. -/
def wholeUses : Nat := 100

/-- The facts with one part wrong. -/
def broken (P : Ctx) (f : VP.Facts) : Nat → VP.Facts
  | 1 => -- no reborrow constraints
    subsets (Ty.sub false) fun _ _ => []
  | 2 => -- `&mut T` treated like `&T`: one direction only
    subsets oneWay fun r q => (P.ty q.var).reborrow r q.path
  | 3 => inval fun | .storageDead .. => [] | i => i.accesses
  | 4 => inval fun | .drop .. => [] | i => i.accesses
  | 5 => -- drops do not reach into a box
    inval fun | .drop p _ => [⟨p, .shallow, true⟩] | i => i.accesses
  | 6 => -- reads are shallow
    inval fun i => i.accesses.map fun a => { a with depth := if a.write then a.depth else .shallow }
  | 7 => -- reads invalidate nothing
    inval fun i => i.accesses.filter (·.write)
  | 8 => -- a move is only a read
    inval fun
      | .assign p e _ => (match e with
        | .ref .. => e.accesses
        | _ => e.accesses.map fun a => { a with write := false }) ++ [⟨p, e.writeDepth, true⟩]
      | i => i.accesses
  | 9 => -- `&mut p` is only a read
    inval fun
      | .assign p (.ref _ _ q) _ => [⟨q, .deep, false⟩, ⟨p, .shallow, true⟩]
      | i => i.accesses
  | 10 => -- a reborrow stops at the first `&mut`, too
    subsets (Ty.sub false) fun r q => ((P.ty q.var).reborrow r q.path).take 1
  | 11 => -- an assignment invalidates nothing
    inval fun
      | .assign _ e _ => e.accesses
      | i => i.accesses
  | 19 => -- the arguments of a call need not fit to the parameters
    calls fun g d ρ _ => (g.output.map (inst ρ)).sub false (P.ty d) ++ g.bounds.map fun (a, b) => (inst ρ a, inst ρ b)
  | 20 => -- the result of a call has nothing to do with its variable
    calls fun g d ρ args => ({ g with output := .int } : Sig).subsets P d ρ args
  | 21 => -- what a function declares about its lifetimes is not required from its callers
    calls fun g d ρ args => ({ g with bounds := [] } : Sig).subsets P d ρ args
  | 22 => -- relations between lifetimes of the signature need not be declared
    { f with known_placeholder_subset := tab2 ((List.range P.F.sig.lifetimes).flatMap fun a =>
      (List.range P.F.sig.lifetimes).map (a, ·)) }
  | 23 => -- a call does not write to the variable for its result
    inval fun | .call _ _ _ args _ _ => args.flatMap Operand.accesses | i => i.accesses
  | 24 => -- the arguments of a call are not accessed
    inval fun | .call d _ _ _ _ _ => [⟨⟨d, []⟩, .deep, true⟩] | i => i.accesses
  | 25 => -- the end of a function invalidates nothing
    inval Instr.accesses fun _ => false
  | 26 => -- the lifetimes of the signature are not live everywhere
    { f with universal_region := tab1 [], known_placeholder_subset := tab2 [] }
  | 27 => -- a call does not end the loans of the variable for its result
    { f with loan_killed_at := tab2 ((P.F.nodes.filter fun (_, i) => !(i matches .call ..)).flatMap fun (n, i) =>
      (P.loans.filter fun (_, l) => i.kills.any (·.overlaps l.place)).map fun (k, _) => (k, mid n)) }
  | 28 => -- after a panic nothing happens in the calling function
    { f with cfg_edge := tab2 (P.F.nodes.flatMap fun (n, i) => (start n, mid n) :: (match i with
      | .call _ _ _ _ m _ => [(mid n, start m)]
      | i => i.succs.map fun m => (mid n, start m))) }
  | 29 => -- the end of a function after a panic invalidates nothing
    inval Instr.accesses (· matches .ret)
  | 30 => -- a value that is looked for is always found
    { f with cfg_edge := tab2 (P.F.nodes.flatMap fun (n, i) => (start n, mid n) :: (match i with
      | .test _ yes _ => [(mid n, start yes)]
      | i => i.succs.map fun m => (mid n, start m))) }
  | 31 => -- a part can be used without the rest, whatever lifetimes are in its type
    uses fun p => p.path ≠ [] && p.owned P
  | 32 => -- the same if it is behind a reference
    uses fun p => p.path ≠ [] && (p.ty P).any (·.regions.all (· < P.F.sig.lifetimes))
  /- A type contains itself behind a `&mut`, and its lifetimes are not related in both directions. No program is known that goes
  wrong because of this: with `&'a mut T<'a>` in `T<'a>`, the loan of whatever such a reference leads to is in the type of that
  thing itself, so nobody else can use it any more. But rustc has these relations, and the proof needs them. -/
  | 33 =>
    subsets (loose false) fun r q => (P.ty q.var).reborrow r q.path
  | 100 => uses fun _ => false
  | 13 => -- an assignment to one field ends the loans of all others, too
    { f with loan_killed_at := tab2 (P.nodes.flatMap fun (n, i) =>
      (P.loans.filter fun (_, l) => i.kills.any (·.var == l.place.var)).map fun (k, _) => (k, mid n)) }
  | 14 => -- an access to a struct or an enum does not conflict with loans of its parts
    { f with loan_invalidated_at := tab2 (P.nodes.flatMap fun (n, i) =>
      (P.loans.filter fun (_, l) => i.accesses.any fun a => a.conflicts P l &&
        (l.place.path.isSuffixOf a.place.path || .deref ∈ l.place.path.take (l.place.path.length - a.place.path.length)) ||
          (i matches .ret | .resume) && .deref ∉ l.place.path).map
          fun (k, _) => (start n, k)) }
  | 15 => -- the lifetimes of second fields and variants are not compared
    subsets first fun r q => (P.ty q.var).reborrow r q.path
  | 16 => -- the lifetimes of second fields and variants are not used
    { f with use_of_var_derefs_origin := tab2 (P.vars.zipIdx.flatMap fun (t, x) => (firsts t).map fun r => (x, r)) }
  | 17 => -- a drop does not reach into structs and enums
    { f with loan_invalidated_at := tab2 (P.nodes.flatMap fun (n, i) =>
      (P.loans.filter fun (_, l) => i.accesses.any fun a => a.conflicts P l && match a.depth with
        | .drop => (l.place.path.take (l.place.path.length - a.place.path.length)).all (· == .deref)
        | _ => true).map fun (k, _) => (start n, k)) }
  | _ => f
where
  uses (plain : Place → Bool) : VP.Facts :=
    { f with var_used_at := tab2 (Rows.varAt P.F fun i => (i.places.filter (!plain ·)).map (·.var)) }
  subsets (sub : Ty → Ty → List (Region × Region)) (reborrow : Region → Place → List (Region × Region)) : VP.Facts :=
    { f with subset_base := tab3 (P.nodes.flatMap fun (n, i) => ((match i with
      | .assign p e _ => (match e.ty P, p.ty P with | some s, some t => sub s (e.goal t) | _, _ => []) ++
        (match e with | .ref r _ q => reborrow r q | _ => [])
      | i => i.subsets P).map fun (a, b) => (a, b, mid n))) }
  calls (sub : Sig → Var → List Region → List Operand → List (Region × Region)) : VP.Facts :=
    { f with subset_base := tab3 (P.nodes.flatMap fun (n, i) => ((match i with
      | .call d g ρ args _ _ => (P.K[g]?.map fun (G : Fn) => sub G.sig d ρ args).getD []
      | i => i.subsets P).map fun (a, b) => (a, b, mid n))) }
  inval (acc : Instr → List Access) (atEnd : Instr → Bool := (· matches .ret | .resume)) : VP.Facts :=
    { f with loan_invalidated_at := tab2 (P.nodes.flatMap fun (n, i) =>
      (P.loans.filter fun (_, l) => (acc i).any (·.conflicts P l) || atEnd i && .deref ∉ l.place.path).map
        fun (k, _) => (start n, k)) }
  loose (inv : Bool) : Ty → Ty → List (Region × Region)
    | .box s, .box t => loose inv s t
    | .ref a m s, .ref b _ t => (a, b) :: ((if inv then [(b, a)] else []) ++ loose (inv || m == .mut) s t)
    | .pair s s', .pair t t' | .sum s s', .sum t t' => loose inv s t ++ loose inv s' t'
    | .recur s _, .recur t _ => loose inv s t
    | _, _ => []
  oneWay : Ty → Ty → List (Region × Region)
    | .box s, .box t => oneWay s t
    | .ref a _ s, .ref b _ t => (a, b) :: oneWay s t
    | .pair s s', .pair t t' | .sum s s', .sum t t' => oneWay s t ++ oneWay s' t'
    | .recur s _, .recur t _ => oneWay s t
    | _, _ => []
  first : Ty → Ty → List (Region × Region)
    | .box s, .box t => first s t
    | .ref a .shr s, .ref b _ t => (a, b) :: first s t
    | .ref a .mut s, .ref b _ t => (a, b) :: s.sub true t
    | .pair s _, .pair t _ | .sum s _, .sum t _ | .recur s _, .recur t _ => first s t
    | _, _ => []
  firsts : Ty → List Region
    | .int | .var _ => []
    | .box t | .pair t _ | .sum t _ | .recur t _ => firsts t
    | .ref r _ t => r :: firsts t
    | .named _ co inv => co ++ inv

/-- The facts, or a wrong version of them, with three rules of rustc that ask for more. The theorem does not need them. To use a
part of a variable is to use all of it (`wholeUses`). For each call the types of the parameters have to make sense, as in
`implied`. `Facts.lean` has this for our own functions, but for rustc `Box::new` is a call, too. And what comes out of
`mem::replace` has the type of the place, in which there is already the new value. -/
def likeRustc (P : Ctx) (kind : Nat := 0) : VP.Facts :=
  let f := broken P (broken P P.facts wholeUses) kind
  let boxes := P.nodes.flatMap fun (n, i) => match i with
    | .assign p (.box o) _ => (match o.ty P, p.ty P with
      | some s, some (.box t) => (within [] s t).map fun (a, b) => (a, b, mid n)
      | _, _ => [])
    | _ => []
  let replaced := P.nodes.flatMap fun (n, _) => match replaces P n with
    | some (d, p, e) => (match (Rvalue.make e).ty P, p.ty P, d.ty P with
      | some s, some t, some u => (s.sub false t ++ t.sub false u).map fun (a, b) => (a, b, mid n)
      | _, _, _ => [])
    | none => []
  { f with subset_base := tab3 (f.subset_base.toList ++ boxes ++ replaced) }
where
  /-- `s` is the type of the argument, `t` the one in the new box. The type of the parameter is between them. -/
  within (all : List Region) : Ty → Ty → List (Region × Region)
    | .box s, .box t => within all s t
    | .ref _ _ s, .ref b _ t => ((inside all s).filter (· != b)).map (·, b) ++ within all s t
    | .pair s s', .pair t t' | .sum s s', .sum t t' => within all s t ++ within all s' t'
    | .recur s _, .recur t _ => within s.regions s t
    | _, _ => []

/-- The directions, and wrong versions of them. -/
def brokenDirections (P : Ctx) : Nat → VP.Directions
  | 12 => { P.directions with forward_only := tab1 (P.vars.flatMap Ty.regions) }
  | 18 => -- a `&mut` in a struct or an enum is overlooked
    { P.directions with
      forward_only := tab1 ((P.vars.flatMap Ty.regions).filter fun r => !(P.vars.flatMap top).contains r) }
  | 34 => -- a type contains itself behind a `&mut`, and this is overlooked
    { P.directions with
      forward_only := tab1 ((P.vars.flatMap Ty.regions).filter fun r => !(P.vars.flatMap loose).contains r) }
  | _ => P.directions
where
  loose : Ty → List Region
    | .int | .var _ => []
    | .box t | .ref _ .shr t | .recur t _ => loose t
    | .ref _ .mut t => t.regions
    | .pair t u | .sum t u => loose t ++ loose u
    | .named _ _ inv => inv
  top : Ty → List Region
  | .int | .pair .. | .sum .. | .recur .. | .var _ => []
  | .box t | .ref _ .shr t => top t
  | .ref _ .mut t => t.regions
  | .named _ _ inv => inv

/-- The errors in a function: according to the official rules, to `VP/Alpha.lean`, those that are both, and the
relations between lifetimes of its signature that it does not declare. -/
structure Verdict where
  official : Array (Nat × Nat)
  next : Array (Nat × Nat)
  both : Array (Nat × Nat)
  undeclared : Array (Nat × Nat × Nat)

/-- Testing/Native.lean writes the drop of a place `p` behind a reference as a call with `&mut p`. This needs all of `p`, but
the drop itself leaves alone what is behind a reference in `p`. -/
def dropsByCall (P : Ctx) (f : VP.Facts) : VP.Facts :=
  { f with loan_invalidated_at := tab2 (f.loan_invalidated_at.toList ++ P.nodes.flatMap fun (n, i) => match i with
      | .drop p _ => if p.owned P then [] else
          (P.loans.filter fun (_, l) => (⟨p, .deep, true⟩ : Access).conflicts P l).map fun (l, _) => (start n, l)
      | _ => []) }

/-- `rustcs`: with the facts of rustc, where they ask for more. `calls`: for the program as Testing/Native.lean writes it. -/
def verdict (P : Ctx) (kind : Nat := 0) (rustcs : Bool := false) (calls : Bool := false) : Option Verdict := do
  let f := if rustcs then likeRustc P kind else broken P P.facts kind
  let f := if calls then dropsByCall P f else f
  let d := brokenDirections P kind
  let all := (P.nodes.flatMap fun (n, _) => P.loans.map fun (l, _) => (l, start n)).toArray
  let official ← VP.check f
  return ⟨official.loanErrors, ← VP.Alpha.keep? f d all, (← VP.Alpha.checkBoth f d).loanErrors, official.subsetErrors⟩

def verdicts (K : Crate) (kind : Nat := 0) : Option (List Verdict) := K.mapM fun F => verdict { K, F } kind

/-- What the theorem asks of the verdicts. -/
def Verdict.accepts (v : Verdict) : Bool := v.both.isEmpty && v.undeclared.isEmpty

end Testing
