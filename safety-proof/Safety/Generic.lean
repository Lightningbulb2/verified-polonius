/-
# Black boxes

A generic function is checked once, for all types that `T` can stand for. In the same way, a function that uses `Vec<&'a i32>`
is checked without a look at what is inside of a `Vec`. Such types are black boxes here (`Ty.named`), and of the functions that
it calls the check knows only the signature.

When a program runs, there is a type in place of each black box and a function in place of each signature. This file says how
such an *instance* of a function looks. A program consists of instances only. The theorem (`rustc_safe` in
`Safety/Main.lean`) says that it is enough to check each function once, with the black boxes.

`T: 'a` is written as a relation between lifetimes: a function has one more lifetime `'t` for each type parameter `T`, which
stands for all lifetimes in that type, and which occurs in no type. Then `T: 'a` is `'t: 'a`.
-/
import Safety.Facts

namespace Safety

/-- A function with black boxes. The last `params` lifetimes of its signature stand for type parameters, as described
above. The ones before are ordinary, and 0 is `'static`. -/
structure Generic where
  fn : Fn
  params : Nat

/-- The number of ordinary lifetimes in the signature. -/
def Generic.ordinary (G : Generic) : Nat := G.fn.sig.lifetimes - G.params

/-- What takes the place of the black boxes in one instance of a function. -/
structure Filling where
  /-- For each name a type. The numbers of its lifetimes are places in a list: first come the lifetimes that the black box
  has (`co`, then `inv`), then the new ones of this instance. Every number after those is `'static`. -/
  type : Nat → Ty
  /-- How many lifetimes are new in this instance, because they come in with the types. In the signature their numbers come
  after the ordinary ones. In the fields below they are 0, 1, … -/
  new : Nat
  /-- The new lifetimes in the type for each type parameter. -/
  parts : Nat → List Nat
  /-- Relations between new lifetimes: with `T = &'x &'y i32` there is `'y: 'x`. -/
  bounds : List (Nat × Nat)
  /-- For each call, by the number of its node: the function in the program, and the lifetimes that stand for its lifetime
  parameters. -/
  call : Node → Nat × List Region

/-- Puts `type n` in place of each black box with name `n`, and `σ r` in place of each lifetime `r`. -/
def Ty.fill (type : Nat → Ty) (σ : Region → Region) (new : List Region) : Ty → Ty
  | .int => .int
  | .box t => .box (t.fill type σ new)
  | .ref r m t => .ref (σ r) m (t.fill type σ new)
  | .pair t u => .pair (t.fill type σ new) (u.fill type σ new)
  | .sum t u => .sum (t.fill type σ new) (u.fill type σ new)
  | .named n co inv => (type n).map (inst ((co ++ inv).map σ ++ new))
  | .recur defs i => .recur (defs.fill type σ new) i
  | .var i => .var i

/-- There is no `.var` outside of the definitions that it belongs to. -/
def Ty.closed : Ty → Bool
  | .var _ => false
  | .box t | .ref _ _ t => t.closed
  | .pair t u | .sum t u => t.closed && u.closed
  | _ => true

/-- What is called covariant in a black box may not be behind a `&mut` in the type that takes its place. -/
def Ty.fits (type : Nat → Ty) : Ty → Bool
  | .int | .var _ => true
  | .box t | .ref _ _ t | .recur t _ => t.fits type
  | .pair t u | .sum t u => t.fits type && u.fits type
  | .named n co _ => (type n).closed && (type n).mutRegions.all (co.length ≤ ·)

/-- A signature with the lifetimes of a call in place of its parameters. -/
def Sig.at (g : Sig) (ρ : List Region) : Sig where
  lifetimes := g.lifetimes
  bounds := g.bounds.map fun (a, b) => (inst ρ a, inst ρ b)
  inputs := g.inputs.map (Ty.map (inst ρ))
  output := g.output.map (inst ρ)

namespace Filling
variable (φ : Filling) (G : Generic)

/-- The number of a lifetime in the instance. The new ones take the place of those for type parameters. -/
def region (r : Region) : Region := if r < G.ordinary then r else r - G.params + φ.new

/-- The new lifetimes. -/
def news : List Region := (List.range φ.new).map (G.ordinary + ·)

def ty : Ty → Ty := Ty.fill φ.type (φ.region G) (φ.news G)

/-- The lifetimes in the instance for one of the function. It is one, but for the type parameters. -/
def stands (a : Region) : List Region :=
  if G.ordinary ≤ a ∧ a < G.fn.sig.lifetimes then
    ((φ.parts (a - G.ordinary)).filter (· < φ.new)).map (G.ordinary + ·)
  else [φ.region G a]

def relations (bounds : List (Region × Region)) : List (Region × Region) :=
  bounds.flatMap fun (a, b) => (φ.stands G a).map (·, φ.region G b)

/-- All relations are declared that the function declares, and those of the new lifetimes. -/
def sig : Sig where
  lifetimes := G.ordinary + φ.new
  bounds := φ.relations G G.fn.sig.bounds ++ (φ.news G).map (0, ·) ++
    φ.bounds.map fun (a, b) => (G.ordinary + a, G.ordinary + b)
  inputs := G.fn.sig.inputs.map (φ.ty G)
  output := φ.ty G G.fn.sig.output

def expr : Expr → Expr
  | .op o => .op o
  | .pair a b => .pair (expr a) (expr b)
  | .left a u => .left (expr a) (φ.ty G u)
  | .right t b => .right (φ.ty G t) (expr b)

def rvalue : Rvalue → Rvalue
  | .make e => .make (φ.expr G e)
  | .ref r m p => .ref (φ.region G r) m p
  | .compute e two => .compute (φ.expr G e) two
  | e => e

def instr (n : Node) : Instr → Instr
  | .assign p e next => .assign p (φ.rvalue G e) next
  | .call d _ _ args next unwind => .call d (φ.call n).1 (φ.call n).2 args next unwind
  | i => i

/-- The instance. -/
def fn : Fn where
  sig := φ.sig G
  locals := G.fn.locals.map (φ.ty G)
  code := G.fn.code.zipIdx.map fun (i, n) => φ.instr G n i

/-- `g` is the signature that the check knows, and `g'` the one of the function that is really called, both with the lifetimes of
the call. They have the same types. What `g'` declares about lifetimes is also declared by `g`, or it is about new lifetimes
and declared by the instance itself, or it says that `'static` outlives a new one. -/
def fitsSig (g g' : Sig) : Bool :=
  g'.inputs == g.inputs.map (φ.ty G) && g'.output == φ.ty G g.output &&
  g'.bounds.all fun (a, b) => a == b || (φ.relations G g.bounds).contains (a, b) ||
    (φ.news G).contains b && (a == 0 || (φ.news G).contains a && (φ.sig G).bounds.contains (a, b))

/-- The instance is one in the program `K`: each function that it calls is there, with a signature that fits to the one in
`sigs`, with which the check was done. -/
def fits (K : Crate) (sigs : Nat → Option Sig) : Bool :=
  G.fn.vars.all (Ty.fits φ.type) &&
  G.fn.code.zipIdx.all fun
    | (.call _ f ρ _ _ _, n) => match sigs f, K[(φ.call n).1]? with
      | some g, some F => φ.fitsSig G (g.at ρ) (F.sig.at (φ.call n).2)
      | _, _ => false
    | _ => true

end Filling

/-! ## Lifetimes for type parameters are used as described -/

def Expr.regions : Expr → List Region
  | .op _ => []
  | .pair a b => a.regions ++ b.regions
  | .left a u => a.regions ++ u.regions
  | .right t b => t.regions ++ b.regions

def Rvalue.regions : Rvalue → List Region
  | .make e | .compute e _ => e.regions
  | .ref r _ _ => [r]
  | _ => []

/-- A lifetime for a type parameter occurs in no type, and nothing outlives it (rustc has no relation `'a: T`). Where a
called function wants `T: 'a`, it also has `'static: 'a`, which is always true. `sigs` has the signatures. -/
def Generic.clean (G : Generic) (sigs : Nat → Option Sig) : Bool :=
  let ordinary := fun r => decide (r < G.ordinary ∨ G.fn.sig.lifetimes ≤ r)
  decide (0 < G.ordinary) &&
  G.fn.vars.all (·.regions.all ordinary) &&
  G.fn.sig.bounds.all (fun (_, b) => ordinary b) &&
  G.fn.code.all fun
    | .assign _ e _ => e.regions.all ordinary
    | .call _ f ρ _ _ _ => match sigs f with
      | some g => ((g.at ρ).output :: (g.at ρ).inputs).all (·.regions.all ordinary) &&
        (g.at ρ).bounds.all fun (a, b) => ordinary b && (ordinary a || b == 0 || (g.at ρ).bounds.contains (0, b))
      | none => false
    | _ => true

end Safety
