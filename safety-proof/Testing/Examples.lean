/-
# Examples

Each program is given as Rust code and in the language of `Safety/Lang.lean`. The lines with `#guard` are
evaluated when this file is compiled. `scripts/examples.sh` checks the Rust code (`Testing/examples.rs`) with
the real compiler. Nothing here is part of the proof.
-/
import Safety.Library
import Testing.Random
import Testing.Gaps
import Testing.Variants

namespace Testing.Examples
open Safety

instance : Coe Single Crate := ⟨Single.crate⟩

/-- The checker finds no access that both rule sets call illegal, and every relation between lifetimes of a signature
is declared, so the theorem applies. -/
def accepted (K : Crate) : Bool := K.valid && (verdicts K).any (·.all (·.accepts))
def rejected (K : Crate) : Bool := K.valid && (verdicts K).any (·.any (!·.accepts))
/-- The official rules find nothing. -/
def official (K : Crate) : Bool := K.valid && (verdicts K).any (·.all (·.official.isEmpty))
/-- The rules of `-Zpolonius=next` find nothing. -/
def next (K : Crate) : Bool := K.valid && (verdicts K).any (·.all (·.next.isEmpty))

/-- How a run ends: at the end of `main`, or with an error. `none`: it still runs after `fuel` steps. -/
def run (K : Crate) (inputs : List Int) (fuel : Nat := 100) : Option (Except Err Unit) :=
  go fuel (K.start inputs)
where
  go : Nat → Machine → Option (Except Err Unit)
    | 0, _ => none
    | k + 1, m => match m.step K with
      | .error e => some (.error e)
      | .ok none => some (.ok ())
      | .ok (some m) => go k m

def ends (K : Crate) (inputs : List Int := []) : Bool := run K inputs matches some (.ok ())
/-- One of the errors that the rules of Polonius exclude. -/
def goesWrong (K : Crate) (inputs : List Int := []) : Bool :=
  run K inputs matches some (.error .freed) | some (.error .gone) | some (.error .loop)

/-- A box is changed through a reference and then dropped.
```
let mut b = Box::new(1);  let r = &mut b;  **r = 2;  drop(b);
``` -/
def inOrder : Single where
  vars := [.box .int, .ref 0 .mut (.box .int)]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.ref 1 .mut ⟨0, []⟩) 2,
    .assign ⟨1, [.deref, .deref]⟩ (use (.const 2)) 3,
    .drop ⟨0, []⟩ 4,
    .ret]
#guard accepted inOrder && ends inOrder

/-- The same in the wrong order: the reference is used after the drop. -/
def dangling : Single := { inOrder with
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.ref 1 .mut ⟨0, []⟩) 2,
    .drop ⟨0, []⟩ 3,
    .assign ⟨1, [.deref, .deref]⟩ (use (.const 2)) 4,
    .ret] }
#guard rejected dangling && goesWrong dangling

/-- A reference to a variable that goes out of scope.
```
let r;  { let x = 1;  r = &x; }  let _y = *r;
``` -/
def outOfScope : Single where
  vars := [.ref 0 .shr .int, .int, .int]
  code := [
    .storageLive 1 1,
    .assign ⟨1, []⟩ (use (.const 1)) 2,
    .assign ⟨0, []⟩ (.ref 1 .shr ⟨1, []⟩) 3,
    .storageDead 1 4,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.deref]⟩)) 5,
    .ret]
#guard rejected outOfScope && goesWrong outOfScope

/-- `q` puts a reference to `y` into `p`. So the lifetime of `p` has to know the loan of `y`, although `p` is not
mentioned: this is what the relation in both directions behind `&mut` is for.
```
let mut x = Box::new(1);  let mut y = Box::new(2);  let mut p = &mut x;
let q = &mut p;  *q = &mut y;  drop(y);  **p = 3;
``` -/
def throughMut : Single where
  vars := [.box .int, .box .int, .ref 0 .mut (.box .int), .ref 1 .mut (.ref 2 .mut (.box .int))]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.ref 3 .mut ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (.ref 4 .mut ⟨2, []⟩) 4,
    .assign ⟨3, [.deref]⟩ (.ref 5 .mut ⟨1, []⟩) 5,
    .drop ⟨1, []⟩ 6,
    .assign ⟨2, [.deref, .deref]⟩ (use (.const 3)) 7,
    .ret]
#guard rejected throughMut && goesWrong throughMut

/-- `r` was borrowed through two references. Dropping what the inner one points to makes `r` dangling. The loan
that this violates is the one of `x`, so the lifetime of `r` has to contain it. (`*x = ...` drops the old value.)
```
let mut b = Box::new(1);  let mut x = &mut b;  let p = &mut x;
let r = &***p;  *x = Box::new(2);  let _y = *r;
``` -/
def twoLevels : Single where
  vars := [.box .int, .ref 0 .mut (.box .int), .ref 1 .mut (.ref 2 .mut (.box .int)), .ref 3 .shr .int, .box .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.ref 4 .mut ⟨0, []⟩) 2,
    .assign ⟨2, []⟩ (.ref 5 .mut ⟨1, []⟩) 3,
    .assign ⟨3, []⟩ (.ref 6 .shr ⟨2, [.deref, .deref, .deref]⟩) 4,
    .assign ⟨4, []⟩ (.box (.const 2)) 5,
    .drop ⟨1, [.deref]⟩ 6,
    .assign ⟨1, [.deref]⟩ (use (.move ⟨4, []⟩)) 7,
    .assign ⟨5, []⟩ (use (.copy ⟨3, [.deref]⟩)) 8,
    .ret]
#guard rejected twoLevels && goesWrong twoLevels

/-- In every round `r` is dangling between the drop of the old box and `r = &b`. That is fine: nobody uses it
there. So "there are never dangling references" would be false, and the theorem speaks about accesses.
```
let mut b = Box::new(0);  let mut r = &b;
while c() { let _y = **r;  b = Box::new(1);  r = &b; }
``` -/
def loop : Single where
  vars := [.box .int, .ref 0 .shr (.box .int), .int, .int, .box .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 0)) 1,
    .assign ⟨1, []⟩ (.ref 1 .shr ⟨0, []⟩) 2,
    .assign ⟨2, []⟩ .input 3,
    .switch (.copy ⟨2, []⟩) [(0, 9)] 4,
    .assign ⟨3, []⟩ (use (.copy ⟨1, [.deref, .deref]⟩)) 5,
    .assign ⟨4, []⟩ (.box (.const 1)) 6,
    .drop ⟨0, []⟩ 7,
    .assign ⟨0, []⟩ (use (.move ⟨4, []⟩)) 8,
    .assign ⟨1, []⟩ (.ref 2 .shr ⟨0, []⟩) 2,
    .ret]
#guard accepted loop && ends loop [1, 1, 1, 0]

/-- Only Polonius accepts this. `q` borrows from `x` for a moment in one branch, but at `drop(x)` it never does.
Today's borrow checker asks for a lifetime of `q` that is the same everywhere, and rejects it.
```
let x = Box::new(1);  let y = Box::new(2);  let p = &x;  let mut q = &y;
if c() { q = p;  let _z = **q;  q = &y; }
drop(x);  let _z = **q;
``` -/
def onlyPolonius : Single where
  vars := [.box .int, .box .int, .ref 0 .shr (.box .int), .ref 1 .shr (.box .int), .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.ref 2 .shr ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (.ref 3 .shr ⟨1, []⟩) 4,
    .assign ⟨4, []⟩ .input 5,
    .switch (.copy ⟨4, []⟩) [(0, 9)] 6,
    .assign ⟨3, []⟩ (use (.copy ⟨2, []⟩)) 7,
    .assign ⟨5, []⟩ (use (.copy ⟨3, [.deref, .deref]⟩)) 8,
    .assign ⟨3, []⟩ (.ref 4 .shr ⟨1, []⟩) 9,
    .drop ⟨0, []⟩ 10,
    .assign ⟨5, []⟩ (use (.copy ⟨3, [.deref, .deref]⟩)) 11,
    .ret]
#guard official onlyPolonius && next onlyPolonius && ends onlyPolonius [0] && ends onlyPolonius [1]

/-! ## Structs and enums -/

/-- One field is changed through a reference while the other one is dropped.
```
let mut p = (Box::new(1), Box::new(2));  let a = &mut p.0;  drop(p.1);  **a = 3;
``` -/
def otherField : Single where
  vars := [.box .int, .box .int, .pair (.box .int) (.box .int), .ref 0 .mut (.box .int)]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.make (.pair (.op (.move ⟨0, []⟩)) (.op (.move ⟨1, []⟩)))) 3,
    .assign ⟨3, []⟩ (.ref 1 .mut ⟨2, [.fst]⟩) 4,
    .drop ⟨2, [.snd]⟩ 5,
    .assign ⟨3, [.deref, .deref]⟩ (use (.const 3)) 6,
    .ret]
#guard accepted otherField && ends otherField

/-- The same, but the whole struct is dropped: `drop(p)` instead of `drop(p.1)`. -/
def wholeStruct : Single := { otherField with code := otherField.code.set 4 (.drop ⟨2, []⟩ 5) }
#guard rejected wholeStruct && goesWrong wholeStruct

/-- A struct with a reference in it, that is, with a lifetime parameter.
```
struct S<'a> { b: &'a Box<i32>, n: i32 }
let b = Box::new(1);  let s = S { b: &b, n: 2 };  drop(b);  let _y = **s.b;
``` -/
def inStruct : Single where
  vars := [.box .int, .ref 0 .shr (.box .int), .pair (.ref 1 .shr (.box .int)) .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.ref 2 .shr ⟨0, []⟩) 2,
    .assign ⟨2, []⟩ (.make (.pair (.op (.copy ⟨1, []⟩)) (.op (.const 2)))) 3,
    .drop ⟨0, []⟩ 4,
    .assign ⟨3, []⟩ (use (.copy ⟨2, [.deref, .deref, .fst]⟩)) 5,
    .ret]
#guard rejected inStruct && goesWrong inStruct

/-- What an enum holds is borrowed, and then the enum gets another variant. A real machine would take the number 5
for a pointer.
```
enum E { Ptr(Box<i32>), Num(i32) }
let mut e = E::Ptr(Box::new(1));
if let E::Ptr(ref mut b) = e { e = E::Num(5);  **b = 2; }
``` -/
def variantReplaced : Single where
  vars := [.box .int, .sum (.box .int) .int, .int, .ref 0 .mut (.box .int), .sum (.box .int) .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.make (.left (.op (.move ⟨0, []⟩)) .int)) 2,
    .assign ⟨2, []⟩ (.tag ⟨1, []⟩ [0, 1]) 3,
    .switch (.copy ⟨2, []⟩) [(0, 4)] 8,
    .assign ⟨3, []⟩ (.ref 1 .mut ⟨1, [.left]⟩) 5,
    .drop ⟨1, []⟩ 6,
    .assign ⟨1, []⟩ (.make (.right (.box .int) (.op (.const 5)))) 7,
    .assign ⟨3, [.deref, .deref]⟩ (use (.const 2)) 8,
    .ret]
#guard rejected variantReplaced && goesWrong variantReplaced
-- also without the drop: then the reference leads to a part that is not there any more
#guard let P : Single := { variantReplaced with code := variantReplaced.code.set 5 (.goto 6) }
  rejected P && run P [] matches some (.error .gone)

/-- Taking what an enum holds, or replacing it if there is nothing to take. `c()` decides about the variant.
```
let e = if c() { E::Num(3) } else { E::Ptr(Box::new(1)) };
match e { E::Ptr(b) => drop(b), E::Num(_) => {} }
``` -/
def variantTaken : Single where
  vars := [.box .int, .sum (.box .int) .int, .int, .box .int, .int]
  code := [
    .assign ⟨4, []⟩ .input 1,
    .switch (.copy ⟨4, []⟩) [(0, 2)] 4,
    .assign ⟨0, []⟩ (.box (.const 1)) 3,
    .assign ⟨1, []⟩ (.make (.left (.op (.move ⟨0, []⟩)) .int)) 5,
    .assign ⟨1, []⟩ (.make (.right (.box .int) (.op (.const 3)))) 5,
    .assign ⟨2, []⟩ (.tag ⟨1, []⟩ [0, 1]) 6,
    .switch (.copy ⟨2, []⟩) [(0, 7)] 9,
    .assign ⟨3, []⟩ (use (.move ⟨1, [.left]⟩)) 8,
    .drop ⟨3, []⟩ 9,
    .drop ⟨1, []⟩ 10,
    .ret]
#guard accepted variantTaken && ends variantTaken [0] && ends variantTaken [1]

/-- An assignment to a field ends the loans of what was behind it: `r` still points to the box of `a`.
```
let mut a = Box::new(1);  let mut b = Box::new(2);  let mut s = (&mut a, 0);
let r = &mut **s.0;  s.0 = &mut b;  **s.0 = 3;  *r = 4;
``` -/
def fieldAssigned : Single where
  vars := [.box .int, .box .int, .pair (.ref 0 .mut (.box .int)) .int, .ref 1 .mut .int, .ref 2 .mut (.box .int)]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨4, []⟩ (.ref 3 .mut ⟨0, []⟩) 3,
    .assign ⟨2, []⟩ (.make (.pair (.op (.move ⟨4, []⟩)) (.op (.const 0)))) 4,
    .assign ⟨3, []⟩ (.ref 4 .mut ⟨2, [.deref, .deref, .fst]⟩) 5,
    .assign ⟨2, [.fst]⟩ (.ref 5 .mut ⟨1, []⟩) 6,
    .assign ⟨2, [.deref, .deref, .fst]⟩ (use (.const 3)) 7,
    .assign ⟨3, [.deref]⟩ (use (.const 4)) 8,
    .ret]
#guard accepted fieldAssigned && ends fieldAssigned

/-! ## Types that contain themselves -/

/-- `enum List { Nil, Cons(i32, Box<List>) }` -/
def list : Ty := .recur (.pair (.sum .int (.pair .int (.box (.var 0)))) .int) 0
def nil : Rvalue := .make (.left (.op (.const 0)) (.pair .int (.box list)))
def cons (n : Int) (rest : Operand) : Rvalue := .make (.right .int (.pair (.op (.const n)) (.op rest)))

/-- Goes along a list to its end, and puts another element there.
```
let mut l = Cons(1, Box::new(Nil));  let mut at = &mut l;
while let Cons(_, rest) = at { at = rest }
*at = Cons(2, Box::new(Nil));  drop(l);
``` -/
def append : Single where
  vars := [list, .box list, list, .ref 0 .mut list, .int, .ref 1 .mut list]
  code := [
    .assign ⟨0, []⟩ nil 1,
    .assign ⟨1, []⟩ (.box (.move ⟨0, []⟩)) 2,
    .assign ⟨2, []⟩ (cons 1 (.move ⟨1, []⟩)) 3,
    .assign ⟨3, []⟩ (.ref 2 .mut ⟨2, []⟩) 4,
    .assign ⟨4, []⟩ (.tag ⟨3, [.deref]⟩ [0, 1]) 5,
    .switch (.copy ⟨4, []⟩) [(1, 6)] 8,
    .assign ⟨5, []⟩ (.ref 3 .mut ⟨3, [.deref, .snd, .right, .deref]⟩) 7,
    .assign ⟨3, []⟩ (use (.move ⟨5, []⟩)) 4,
    .assign ⟨0, []⟩ nil 9,
    .assign ⟨1, []⟩ (.box (.move ⟨0, []⟩)) 10,
    .assign ⟨3, [.deref]⟩ (cons 2 (.move ⟨1, []⟩)) 11,
    .drop ⟨2, []⟩ 12,
    .ret]
#guard accepted append && ends append

/-- A reference to the second element, which is used after the list was dropped. -/
def elementOfDropped : Single where
  vars := [list, .box list, list, .ref 0 .mut list]
  code := [
    .assign ⟨0, []⟩ nil 1,
    .assign ⟨1, []⟩ (.box (.move ⟨0, []⟩)) 2,
    .assign ⟨2, []⟩ (cons 1 (.move ⟨1, []⟩)) 3,
    .assign ⟨3, []⟩ (.ref 1 .mut ⟨2, [.deref, .snd, .right]⟩) 4,
    .drop ⟨2, []⟩ 5,
    .assign ⟨3, [.deref]⟩ nil 6,
    .ret]
#guard rejected elementOfDropped && goesWrong elementOfDropped

/-- `enum Chain<'a> { End, More(&'a mut Chain<'a>) }` -/
def chain (r : Region) : Ty := .recur (.pair (.sum .int (.ref r .mut (.var 0))) .int) 0

/-- The proof needs that memory never leads back to itself. This is the shortest way to try it.
```
let mut c = End;  let r = &mut c;  c = More(r);
``` -/
def circle : Single where
  vars := [chain 0, .ref 1 .mut (chain 1)]
  code := [
    .assign ⟨0, []⟩ (.make (.left (.op (.const 0)) (.ref 2 .mut (chain 2)))) 1,
    .assign ⟨1, []⟩ (.ref 3 .mut ⟨0, []⟩) 2,
    .assign ⟨0, []⟩ (.make (.right .int (.op (.move ⟨1, []⟩)))) 3,
    .ret]
#guard rejected circle

/-- `(c as More).0 = &mut c` is not even an instruction of the language. In MIR there is always another variable between. -/
def circleAtOnce : Single := { circle with
  code := [
    .assign ⟨0, []⟩ (.make (.left (.op (.const 0)) (.ref 2 .mut (chain 2)))) 1,
    .assign ⟨0, [.right]⟩ (.ref 3 .mut ⟨0, []⟩) 2,
    .ret] }
#guard !(circleAtOnce : Crate).valid

/-! ## Where the two rule sets differ -/

/-- Only the official rules find an error. `b` was copied from `a`, so they keep in mind that `b` has the loans of `a`.
In the branch `a` gets the loan of `y`, and when both ways meet, they believe that `b` has it, too.
```
let x = Box::new(1);  let y = Box::new(2);  let mut a = &x;  let b = a;
if c() { a = &y; }
let _z = **a;  drop(y);  let _z = **b;
``` -/
def copiedBefore : Single where
  vars := [.box .int, .box .int, .ref 0 .shr (.box .int), .ref 1 .shr (.box .int), .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.ref 2 .shr ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (use (.copy ⟨2, []⟩)) 4,
    .assign ⟨4, []⟩ .input 5,
    .switch (.copy ⟨4, []⟩) [(0, 7)] 6,
    .assign ⟨2, []⟩ (.ref 3 .shr ⟨1, []⟩) 7,
    .assign ⟨5, []⟩ (use (.copy ⟨2, [.deref, .deref]⟩)) 8,
    .drop ⟨1, []⟩ 9,
    .assign ⟨5, []⟩ (use (.copy ⟨3, [.deref, .deref]⟩)) 10,
    .ret]
#guard accepted copiedBefore && !official copiedBefore && next copiedBefore
#guard ends copiedBefore [0] && ends copiedBefore [1]

/-- Only `-Zpolonius=next` finds an error, at `**p = 1`. In one branch `b` gets the loan of `**p`, but then `p`
points elsewhere. In the other one `p` stays, but `b` does not get the loan. The rules do not see that these are
different ways. (In rustc this needs a use of `a` right before the ways meet, which Rust code does not have.)
```
let mut u = Box::new(1);  let mut v = Box::new(2);  let mut p = &mut u;  let q = &mut v;
let a = &mut **p;  let mut d = 0;  let mut b = &mut d;
if c() { b = a;  p = q; } else { *a = 3; }
**p = 1;  *b = 4;
``` -/
def killedOnOneWay : Single where
  vars := [.box .int, .box .int, .ref 0 .mut (.box .int), .ref 1 .mut (.box .int), .ref 2 .mut .int, .int,
    .ref 3 .mut .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.ref 4 .mut ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (.ref 5 .mut ⟨1, []⟩) 4,
    .assign ⟨4, []⟩ (.ref 6 .mut ⟨2, [.deref, .deref]⟩) 5,
    .assign ⟨5, []⟩ (use (.const 0)) 6,
    .assign ⟨6, []⟩ (.ref 7 .mut ⟨5, []⟩) 7,
    .assign ⟨7, []⟩ .input 8,
    .switch (.copy ⟨7, []⟩) [(0, 11)] 9,
    .assign ⟨6, []⟩ (use (.move ⟨4, []⟩)) 10,
    .assign ⟨2, []⟩ (use (.move ⟨3, []⟩)) 12,
    .assign ⟨4, [.deref]⟩ (use (.const 3)) 12,
    .assign ⟨2, [.deref, .deref]⟩ (use (.const 1)) 13,
    .assign ⟨6, [.deref]⟩ (use (.const 4)) 14,
    .ret]
#guard accepted killedOnOneWay && official killedOnOneWay && !next killedOnOneWay
#guard ends killedOnOneWay [0] && ends killedOnOneWay [1]

/-- First `P`, then `Q` with other variables. -/
def andThen (P Q : Single) : Single :=
  let v := P.vars.length
  let n := P.code.length
  let r := bound (P.main.regions [])
  let rec ty : Ty → Ty
    | .int => .int
    | .box t => .box (ty t)
    | .ref a m t => .ref (a + r) m (ty t)
    | .pair t u => .pair (ty t) (ty u)
    | .sum t u => .sum (ty t) (ty u)
    | .named n co inv => .named n (co.map (· + r)) (inv.map (· + r))
    | .recur d i => .recur (ty d) i
    | .var i => .var i
  let place (p : Place) : Place := ⟨p.var + v, p.path⟩
  let operand : Operand → Operand
    | .const c => .const c
    | .copy p => .copy (place p)
    | .move p => .move (place p)
  let rec expr : Expr → Expr
    | .op o => .op (operand o)
    | .pair a b => .pair (expr a) (expr b)
    | .left a u => .left (expr a) (ty u)
    | .right t b => .right (ty t) (expr b)
  let rvalue : Rvalue → Rvalue
    | .make e => .make (expr e)
    | .box o => .box (operand o)
    | .compute e two => .compute (expr e) two
    | .ref a m p => .ref (a + r) m (place p)
    | .tag p values => .tag (place p) values
    | .input => .input
  { vars := P.vars ++ Q.vars.map ty
    code := P.code.map (fun | .ret => .goto n | i => i) ++ Q.code.map fun
      | .assign p e m => .assign (place p) (rvalue e) (m + n)
      | .drop p m => .drop (place p) (m + n)
      | .storageLive x m => .storageLive (x + v) (m + n)
      | .storageDead x m => .storageDead (x + v) (m + n)
      | .goto m => .goto (m + n)
      | .switch o cases other => .switch (operand o) (cases.map fun (k, a) => (k, a + n)) (other + n)
      | .test p yes no => .test (place p) (yes + n) (no + n)
      | .call d f ρ args m u => .call (d + v) f (ρ.map (· + r)) (args.map operand) (m + n) (u.map (· + n))
      | .ret => .ret
      | .resume => .resume
      | .unreachable => .unreachable }

/-- Each rule set finds an error, but not the same one. This is accepted, too. -/
def noneInCommon : Single := andThen copiedBefore killedOnOneWay
#guard accepted noneInCommon && !official noneInCommon && !next noneInCommon
#guard [[0, 0], [0, 1], [1, 0], [1, 1]].all (ends noneInCommon ·)

/-- Rejected although nothing bad happens: the theorem goes in one direction only.
```
let mut b = Box::new(1);  let r = &mut b;  let _y = *b;  **r = 2;
``` -/
def harmless : Single := { inOrder with
  vars := [.box .int, .ref 0 .mut (.box .int), .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.ref 1 .mut ⟨0, []⟩) 2,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.deref]⟩)) 3,
    .assign ⟨1, [.deref, .deref]⟩ (use (.const 2)) 4,
    .ret] }
#guard rejected harmless && ends harmless

/-- Why the theorem asks that a new value directly follows the drop of something behind a reference. Here nothing
follows. The rules find no error, because the place is dropped through the only reference to it, but then the box
is used again. rustc never makes such MIR: Rust has no way to say "drop what `r` points to and leave it empty".
```
let mut b = Box::new(1);  let r = &mut b;  drop(*r);  **r = 2;
``` -/
def hole : Single := { inOrder with
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.ref 1 .mut ⟨0, []⟩) 2,
    .drop ⟨1, [.deref]⟩ 3,
    .assign ⟨1, [.deref, .deref]⟩ (use (.const 2)) 4,
    .ret] }
#guard !hole.crate.valid && (verdicts hole.crate).any (·.all (·.accepts)) && goesWrong hole

/-! ## Values that are moved out from behind a reference

This is what `mem::swap`, `mem::replace` and `Option::take` do (`Safety/Library.lean`). -/

/-- The two steps of `mem::replace`: the old value is moved away, and the new one takes its place.
```
let mut b = Box::new(1);  let c = Box::new(2);  let r = &mut b;  let old = mem::replace(r, c);  **r = 3;  drop(old);  drop(b);
``` -/
def valueReplaced : Single where
  vars := [.box .int, .box .int, .ref 0 .mut (.box .int), .box .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.ref 1 .mut ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (use (.move ⟨2, [.deref]⟩)) 4,
    .assign ⟨2, [.deref]⟩ (use (.move ⟨1, []⟩)) 5,
    .assign ⟨2, [.deref, .deref]⟩ (use (.const 3)) 6,
    .drop ⟨3, []⟩ 7,
    .drop ⟨0, []⟩ 8,
    .ret]
#guard accepted valueReplaced && ends valueReplaced

/-- Why the new value has to come at once. Here there is none. The rules find no error, but `b` has no value any more.
```
let mut b = Box::new(1);  let r = &mut b;  let old = /* move */ *r;  drop(old);  *b = 2;
``` -/
def nothingThere : Single := { valueReplaced with
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.ref 1 .mut ⟨0, []⟩) 2,
    .assign ⟨3, []⟩ (use (.move ⟨2, [.deref]⟩)) 3,
    .drop ⟨3, []⟩ 4,
    .assign ⟨0, [.deref]⟩ (use (.const 2)) 5,
    .ret] }
#guard !nothingThere.crate.valid && (verdicts nothingThere.crate).any (·.all (·.accepts)) &&
  run nothingThere.crate [] matches some (.error .uninit)

/-- A new value in another place does not help. -/
def anotherPlace : Single := { valueReplaced with code := valueReplaced.code.set 4 (.assign ⟨0, []⟩ (use (.move ⟨1, []⟩)) 5) }
#guard !anotherPlace.crate.valid

/-- To move a value away is an access to everything in it. `x` refers to something in the old box.
```
let mut b = Box::new(1);  let c = Box::new(2);  let r = &mut b;  let x = &**r;  let old = mem::replace(r, c);  drop(old);  let _y = *x;
``` -/
def referenceInside : Single where
  vars := [.box .int, .box .int, .ref 0 .mut (.box .int), .box .int, .ref 1 .shr .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.ref 2 .mut ⟨0, []⟩) 3,
    .assign ⟨4, []⟩ (.ref 3 .shr ⟨2, [.deref, .deref]⟩) 4,
    .assign ⟨3, []⟩ (use (.move ⟨2, [.deref]⟩)) 5,
    .assign ⟨2, [.deref]⟩ (use (.move ⟨1, []⟩)) 6,
    .drop ⟨3, []⟩ 7,
    .assign ⟨5, []⟩ (use (.copy ⟨4, [.deref]⟩)) 8,
    .ret]
#guard rejected referenceInside && goesWrong referenceInside
-- If `x` is used before, it is fine.
#guard let P := { referenceInside with code := (referenceInside.code.eraseIdx 7).insertIdx 4 (.assign ⟨5, []⟩ (use (.copy ⟨4, [.deref]⟩)) 5) }
  let P : Single := { P with code := P.code.zipIdx.map fun (i, n) => i.retarget fun _ => n + 1 }
  accepted P && ends P

/-! ## Drop flags

rustc writes the code at the end of a scope for every variable, and finds out later where a variable has been moved away. If this
depends on the path, the program remembers it: `test` stands for such a drop flag. -/

/-- `b` is dropped at the end if it is still there. What is moved out of it is skipped.
```
let b = Box::new(Box::new(1));  let c;  if input() { c = b } else { let _d = *b }
``` -/
def dropFlag : Single where
  vars := [.box (.box .int), .box (.box .int), .box .int, .int]
  code := [
    .assign ⟨2, []⟩ (.box (.const 1)) 1,
    .assign ⟨0, []⟩ (.box (.move ⟨2, []⟩)) 2,
    .assign ⟨3, []⟩ .input 3,
    .switch (.copy ⟨3, []⟩) [(0, 5)] 4,
    .assign ⟨1, []⟩ (use (.move ⟨0, []⟩)) 6,
    .assign ⟨2, []⟩ (use (.move ⟨0, [.deref]⟩)) 6,
    .test ⟨0, []⟩ 7 11,
    -- the box is there, but not what was in it
    .test ⟨0, [.deref]⟩ 8 9,
    .unreachable,
    .drop ⟨0, []⟩ 10,
    .test ⟨0, []⟩ 8 11,
    .ret]
#guard accepted dropFlag && ends dropFlag [0] && ends dropFlag [1]

/-- The reference is used where `b` is gone.
```
let b = Box::new(1);  let r = &b;  drop(b);  if /* b is not there */ { let _y = **r; }
``` -/
def usedIfGone : Single where
  vars := [.box .int, .ref 0 .shr (.box .int), .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.ref 1 .shr ⟨0, []⟩) 2,
    .drop ⟨0, []⟩ 3,
    .test ⟨0, []⟩ 5 4,
    .assign ⟨2, []⟩ (use (.copy ⟨1, [.deref, .deref]⟩)) 5,
    .ret]
#guard rejected usedIfGone && goesWrong usedIfGone

/-- Why the theorem allows `test` only for what a variable owns: the facts say nothing about it. Here it looks into a box that is
gone. rustc has drop flags only for variables and their parts. -/
def looksBehind : Single where
  vars := [.ref 0 .shr .int, .int]
  code := [
    .storageLive 1 1,
    .assign ⟨1, []⟩ (use (.const 1)) 2,
    .assign ⟨0, []⟩ (.ref 1 .shr ⟨1, []⟩) 3,
    .storageDead 1 4,
    .test ⟨0, [.deref]⟩ 5 5,
    .ret]
#guard !looksBehind.crate.valid && (verdicts looksBehind.crate).any (·.all (·.accepts)) && goesWrong looksBehind

/-! ## A part without the rest

To use a part of a variable is not to use the lifetimes in its other parts. The compiler is stricter: for code that people write
it counts as a use of the whole variable. But it writes such code itself, for drops. -/

/-- The box in `x` is dropped where the reference beside it leads to nothing.
```
let x;  { let a = 1;  x = (&a, Box::new(2)); }
``` -/
def besideDangling : Single where
  vars := [.int, .pair (.ref 0 .shr .int) (.box .int), .ref 1 .shr .int, .box .int, .box .int]
  code := [
    .storageLive 0 1,
    .assign ⟨0, []⟩ (use (.const 1)) 2,
    .assign ⟨2, []⟩ (.ref 2 .shr ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (.box (.const 2)) 4,
    .assign ⟨1, []⟩ (.make (.pair (.op (.copy ⟨2, []⟩)) (.op (.move ⟨3, []⟩)))) 5,
    .storageDead 0 6,
    .assign ⟨4, []⟩ (use (.move ⟨1, [.snd]⟩)) 7,
    .drop ⟨4, []⟩ 8,
    .ret]
#guard accepted besideDangling && ends besideDangling
#guard (verdicts besideDangling.crate wholeUses).any (·.any (!·.accepts))

/-- Here it is the reference that is used.
```
let x;  { let a = 1;  x = (&a, Box::new(2)); }  let r = x.0;  let _y = *r;
``` -/
def danglingPart : Single where
  vars := [.int, .pair (.ref 0 .shr .int) (.box .int), .ref 1 .shr .int, .box .int, .int]
  code := [
    .storageLive 0 1,
    .assign ⟨0, []⟩ (use (.const 1)) 2,
    .assign ⟨2, []⟩ (.ref 2 .shr ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (.box (.const 2)) 4,
    .assign ⟨1, []⟩ (.make (.pair (.op (.copy ⟨2, []⟩)) (.op (.move ⟨3, []⟩)))) 5,
    .storageDead 0 6,
    .assign ⟨2, []⟩ (use (.copy ⟨1, [.fst]⟩)) 7,
    .assign ⟨4, []⟩ (use (.copy ⟨2, [.deref]⟩)) 8,
    .ret]
#guard rejected danglingPart && goesWrong danglingPart

/-! ## Function calls -/

/-- A program whose `main` has these variables, from 1 on. It can call the functions `fs` with the numbers 1, 2, … -/
def withMain (fs : List Fn) (vars : List Ty) (code : List Instr) : Crate := ⟨⟨0, [], [], .int⟩, vars, code⟩ :: fs

abbrev shrBox (r : Region) : Ty := .ref r .shr (.box .int)
abbrev mutBox (r : Region) : Ty := .ref r .mut (.box .int)

/-- One of two references comes back.
```
fn pick<'a>(x: &'a Box<i32>, y: &'a Box<i32>) -> &'a Box<i32> { if c() { x } else { y } }
``` -/
def pick : Fn where
  sig := { lifetimes := 1, bounds := [], inputs := [shrBox 0, shrBox 0], output := shrBox 0 }
  locals := [.int]
  code := [
    .assign ⟨3, []⟩ .input 1,
    .switch (.copy ⟨3, []⟩) [(0, 3)] 2,
    .assign ⟨0, []⟩ (use (.copy ⟨1, []⟩)) 4,
    .assign ⟨0, []⟩ (use (.copy ⟨2, []⟩)) 4,
    .ret]

/-- `main` calls a function that takes two references and returns one. Then come the instructions `rest`, from node 5
on. The result is variable 5, and the boxes are variables 1 and 2. `ρ` has the lifetimes for the call.
```
let a = Box::new(1);  let b = Box::new(2);  let r = f(&a, &b);  …
``` -/
def twoArguments (f : Fn) (ρ : List Region) (rest : List Instr) : Crate :=
  withMain [f] [.box .int, .box .int, shrBox 0, shrBox 1, shrBox 2, .int] ([
    .assign ⟨1, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.box (.const 2)) 2,
    .assign ⟨3, []⟩ (.ref 3 .shr ⟨1, []⟩) 3,
    .assign ⟨4, []⟩ (.ref 4 .shr ⟨2, []⟩) 4,
    .call 5 1 ρ [.move ⟨3, []⟩, .move ⟨4, []⟩] 5 none] ++ rest)

/-- `let _y = **r;  drop(b);` -/
def readThenDrop : List Instr :=
  [.assign ⟨6, []⟩ (use (.copy ⟨5, [.deref, .deref]⟩)) 6, .drop ⟨2, []⟩ 7, .ret]
/-- `drop(b);  let _y = **r;` -/
def dropThenRead : List Instr :=
  [.drop ⟨2, []⟩ 6, .assign ⟨6, []⟩ (use (.copy ⟨5, [.deref, .deref]⟩)) 7, .ret]

#guard accepted (twoArguments pick [5] readThenDrop)
#guard [[0], [1]].all (ends (twoArguments pick [5] readThenDrop) ·)
-- The wrong order is a mistake if `pick` returns its second argument.
#guard rejected (twoArguments pick [5] dropThenRead)
#guard ends (twoArguments pick [5] dropThenRead) [1] && goesWrong (twoArguments pick [5] dropThenRead) [0]

/-- The signature promises that the result has nothing to do with `y`. The error is in this function (`SubsetError`),
and none of its callers has one: without this error, `main` would be accepted and go wrong.
```
fn wrong_signature<'a, 'b>(x: &'a Box<i32>, y: &'b Box<i32>) -> &'a Box<i32> { if c() { x } else { y } }
``` -/
def wrongSignature : Fn := { pick with sig := { pick.sig with lifetimes := 2, inputs := [shrBox 0, shrBox 1] } }
#guard let K := twoArguments wrongSignature [5, 6] dropThenRead
  rejected K && official K && next K && goesWrong K [0]

/-- With `where 'b: 'a` the function is right, and the error is in `main`. -/
def withBound : Fn := { wrongSignature with sig := { wrongSignature.sig with bounds := [(1, 0)] } }
#guard accepted (twoArguments withBound [5, 6] readThenDrop)
#guard let K := twoArguments withBound [5, 6] dropThenRead
  rejected K && goesWrong K [0]

/-- The caller of a function knows its signature only. So this is rejected, although nothing bad happens.
```
fn first<'a>(x: &'a Box<i32>, _y: &'a Box<i32>) -> &'a Box<i32> { x }
``` -/
def first : Fn := { pick with locals := [], code := [.assign ⟨0, []⟩ (use (.copy ⟨1, []⟩)) 1, .ret] }
#guard rejected (twoArguments first [5] dropThenRead) && ends (twoArguments first [5] dropThenRead)
-- With a better signature it is accepted.
#guard let first := { first with sig := wrongSignature.sig }
  accepted (twoArguments first [5, 6] dropThenRead) && ends (twoArguments first [5, 6] dropThenRead)

/-- A function writes a reference through another one. `'a: 's` follows from the type of `slot`.
```
fn put<'a, 's>(slot: &'s mut &'a mut Box<i32>, b: &'a mut Box<i32>) { *slot = b; }
let mut x = Box::new(1);  let mut y = Box::new(2);  let mut p = &mut x;  put(&mut p, &mut y);  drop(y);  **p = 3;
``` -/
def put : Fn where
  sig := { lifetimes := 2, bounds := [(0, 1)], inputs := [.ref 1 .mut (mutBox 0), mutBox 0], output := .int }
  locals := []
  code := [.assign ⟨1, [.deref]⟩ (use (.move ⟨2, []⟩)) 1, .assign ⟨0, []⟩ (use (.const 0)) 2, .ret]
/-- Drops one of the two boxes before the last access. -/
def putThenDrop (box : Var) : Crate :=
  withMain [put] [.box .int, .box .int, mutBox 0, .ref 1 .mut (mutBox 2), mutBox 3, .int] [
    .assign ⟨1, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.box (.const 2)) 2,
    .assign ⟨3, []⟩ (.ref 4 .mut ⟨1, []⟩) 3,
    .assign ⟨4, []⟩ (.ref 5 .mut ⟨3, []⟩) 4,
    .assign ⟨5, []⟩ (.ref 6 .mut ⟨2, []⟩) 5,
    .call 6 1 [7, 8] [.move ⟨4, []⟩, .move ⟨5, []⟩] 6 none,
    .drop ⟨box, []⟩ 7,
    .assign ⟨3, [.deref, .deref]⟩ (use (.const 3)) 8,
    .ret]
#guard rejected (putThenDrop 2) && goesWrong (putThenDrop 2)
-- `drop(x)` is an error, too: `main` does not know that `put` always replaces the reference.
#guard rejected (putThenDrop 1) && ends (putThenDrop 1)

/-- `mem::swap::<&'x Box<i32>>`. -/
def swapReferences : Fn :=
  { type := fun _ => shrBox 0, new := 1, parts := fun _ => [0], bounds := [], call := fun _ => (0, []) : Filling }.fn Library.swap.generic
/-- Two references are swapped, and then one of the boxes is dropped before `q` is used.
```
let a = Box::new(1);  let b = Box::new(2);  let (mut p, mut q) = (&a, &b);  mem::swap(&mut p, &mut q);  drop(a);  let _y = **q;
``` -/
def swapThenDrop (box : Var) : Crate :=
  withMain [swapReferences] [.box .int, .box .int, shrBox 0, shrBox 1, .ref 2 .mut (shrBox 3), .ref 4 .mut (shrBox 5), .int] [
    .assign ⟨1, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.box (.const 2)) 2,
    .assign ⟨3, []⟩ (.ref 6 .shr ⟨1, []⟩) 3,
    .assign ⟨4, []⟩ (.ref 7 .shr ⟨2, []⟩) 4,
    .assign ⟨5, []⟩ (.ref 8 .mut ⟨3, []⟩) 5,
    .assign ⟨6, []⟩ (.ref 9 .mut ⟨4, []⟩) 6,
    .call 7 1 [10, 11, 12, 13] [.move ⟨5, []⟩, .move ⟨6, []⟩] 7 none,
    .drop ⟨box, []⟩ 8,
    .assign ⟨7, []⟩ (use (.copy ⟨4, [.deref, .deref]⟩)) 9,
    .ret]
#guard rejected (swapThenDrop 1) && goesWrong (swapThenDrop 1)
-- `drop(b)` is an error, too: `main` does not know that `swap` always changes the two.
#guard rejected (swapThenDrop 2) && ends (swapThenDrop 2)
-- With no box dropped it is fine, and `q` refers to the first one.
#guard let K := (swapThenDrop 1).modifyHead fun F => { F with code := F.code.set 7 (.goto 8) }
  accepted K && ends K

/-- Recursion: every call borrows from the reference of the one before.
```
fn down<'a>(r: &'a mut Box<i32>) -> &'a mut Box<i32> { if c() { **r = 1; down(r) } else { r } }
let mut b = Box::new(0);  let r = down(&mut b);  **r = 2;  drop(b);
``` -/
def down : Fn where
  sig := { lifetimes := 1, bounds := [], inputs := [mutBox 0], output := mutBox 0 }
  locals := [.int, mutBox 1]
  code := [
    .assign ⟨2, []⟩ .input 1,
    .switch (.copy ⟨2, []⟩) [(0, 5)] 2,
    .assign ⟨1, [.deref, .deref]⟩ (use (.const 1)) 3,
    .assign ⟨3, []⟩ (.ref 2 .mut ⟨1, [.deref]⟩) 4,
    .call 0 1 [3] [.move ⟨3, []⟩] 6 none,
    .assign ⟨0, []⟩ (use (.move ⟨1, []⟩)) 6,
    .ret]
def recursion (rest : List Instr) : Crate :=
  withMain [down] [.box .int, mutBox 0, mutBox 1] ([
    .assign ⟨1, []⟩ (.box (.const 0)) 1,
    .assign ⟨2, []⟩ (.ref 2 .mut ⟨1, []⟩) 2,
    .call 3 1 [3] [.move ⟨2, []⟩] 3 none] ++ rest)
def recursionInOrder : Crate :=
  recursion [.assign ⟨3, [.deref, .deref]⟩ (use (.const 2)) 4, .drop ⟨1, []⟩ 5, .ret]
def recursionWrong : Crate :=
  recursion [.drop ⟨1, []⟩ 4, .assign ⟨3, [.deref, .deref]⟩ (use (.const 2)) 5, .ret]
#guard accepted recursionInOrder && ends recursionInOrder [1, 1, 1, 0]
#guard rejected recursionWrong && goesWrong recursionWrong [1, 1, 1, 0]

/-- The example for which Polonius was made. `find` borrows something in the map (here only a box), and it is returned
if it is there. Otherwise nothing is borrowed any more, and the map can be changed. Today's borrow checker rejects
this: for it, the borrow lasts until the end of the function, because it does so in one of the branches.
```
fn find<'a>(m: &'a mut Box<i32>) -> Result<&'a mut i32, i32> { if c() { Ok(&mut **m) } else { Err(0) } }
fn find_or_set<'a>(m: &'a mut Box<i32>) -> &'a mut i32 {
    match find(&mut *m) { Ok(r) => return r, Err(_) => {} }
    *m = Box::new(1);
    &mut **m
}
let mut b = Box::new(0);  let r = find_or_set(&mut b);  *r = 2;  drop(b);
``` -/
def find : Fn where
  sig := { lifetimes := 1, bounds := [], inputs := [mutBox 0], output := .sum (.ref 0 .mut .int) .int }
  locals := [.int, .ref 1 .mut .int]
  code := [
    .assign ⟨2, []⟩ .input 1,
    .switch (.copy ⟨2, []⟩) [(0, 4)] 2,
    .assign ⟨3, []⟩ (.ref 2 .mut ⟨1, [.deref, .deref]⟩) 3,
    .assign ⟨0, []⟩ (.make (.left (.op (.move ⟨3, []⟩)) .int)) 5,
    .assign ⟨0, []⟩ (.make (.right (.ref 0 .mut .int) (.op (.const 0)))) 5,
    .ret]
def findOrSet : Fn where
  sig := { lifetimes := 1, bounds := [], inputs := [mutBox 0], output := .ref 0 .mut .int }
  locals := [mutBox 1, .sum (.ref 2 .mut .int) .int, .int, .box .int, .ref 3 .mut .int]
  code := [
    .assign ⟨2, []⟩ (.ref 4 .mut ⟨1, [.deref]⟩) 1,
    .call 3 2 [5] [.move ⟨2, []⟩] 2 none,
    .assign ⟨4, []⟩ (.tag ⟨3, []⟩ [0, 1]) 3,
    .switch (.copy ⟨4, []⟩) [(0, 4)] 6,
    .assign ⟨6, []⟩ (use (.move ⟨3, [.left]⟩)) 5,
    .assign ⟨0, []⟩ (use (.move ⟨6, []⟩)) 10,
    .assign ⟨5, []⟩ (.box (.const 1)) 7,
    .drop ⟨1, [.deref]⟩ 8,
    .assign ⟨1, [.deref]⟩ (use (.move ⟨5, []⟩)) 9,
    .assign ⟨0, []⟩ (.ref 6 .mut ⟨1, [.deref, .deref]⟩) 10,
    .ret]
def problemCase (findOrSet : Fn) : Crate :=
  withMain [findOrSet, find] [.box .int, mutBox 0, .ref 1 .mut .int] [
    .assign ⟨1, []⟩ (.box (.const 0)) 1,
    .assign ⟨2, []⟩ (.ref 2 .mut ⟨1, []⟩) 2,
    .call 3 1 [3] [.move ⟨2, []⟩] 3 none,
    .assign ⟨3, [.deref]⟩ (use (.const 2)) 4,
    .drop ⟨1, []⟩ 5,
    .ret]
#guard let K := problemCase findOrSet
  official K && next K && accepted K && ends K [0] && ends K [1]

/-- The theorem says more than these two runs: whatever the inputs are, no step of this program goes wrong. -/
example (inputs : List Int) {m : Machine}
    (reached : Reaches (problemCase findOrSet) ((problemCase findOrSet).start inputs) m) :
    m.step (problemCase findOrSet) ≠ .error .freed ∧ m.step (problemCase findOrSet) ≠ .error .gone ∧
      m.step (problemCase findOrSet) ≠ .error .loop := by
  refine checked_safe (by native_decide) (fun F hF => ?_) inputs reached
  have : ∀ F ∈ problemCase findOrSet, (VP.Alpha.checkBoth (F.facts (problemCase findOrSet)) F.directions).any
      (fun out => out.loanErrors = #[] ∧ out.subsetErrors = #[]) = true := by native_decide
  simpa [Option.any_eq_true] using this F hF

/-- If the map is changed first, then what `find` found is not there any more. -/
def findOrSetWrong : Fn := { findOrSet with
  code := (findOrSet.code.set 3 (.goto 6)).set 8 (.assign ⟨1, [.deref]⟩ (use (.move ⟨5, []⟩)) 4) }
#guard rejected (problemCase findOrSetWrong) && goesWrong (problemCase findOrSetWrong) [1]

/-- Only the last `p` is stored, and nothing borrows from `**a` after that.
```
fn store_last<'a>(a: &'a mut &'a mut i32, slot: &'a mut &'a mut i32) {
    loop { let p = &mut **a;  if c() { *slot = p; return; }  *p = 1; }
}
``` -/
def storeLast : Fn where
  sig := { lifetimes := 1, bounds := [], output := .int
           inputs := [.ref 0 .mut (.ref 0 .mut .int), .ref 0 .mut (.ref 0 .mut .int)] }
  locals := [.ref 1 .mut .int, .int]
  code := [
    .assign ⟨0, []⟩ (use (.const 0)) 1,
    .assign ⟨3, []⟩ (.ref 2 .mut ⟨1, [.deref, .deref]⟩) 2,
    .assign ⟨4, []⟩ .input 3,
    .switch (.copy ⟨4, []⟩) [(0, 4)] 6,
    .assign ⟨2, [.deref]⟩ (use (.move ⟨3, []⟩)) 5,
    .ret,
    .assign ⟨3, [.deref]⟩ (use (.const 1)) 1]
#guard official [storeLast] && next [storeLast]

/-- The same as rustc sees it: the types of `a` and `slot` have lifetimes of their own, which are equal to `'a` at all
points (`Fn.splitFacts`). Now the rules of `-Zpolonius=next` find an error, and so does the compiler. The loan gets into
the lifetime in the type of `slot` at the end. From there it moves back into the loop, because this lifetime is behind a
`&mut`. Along `'a` itself loans never move back. The official rules find nothing, and so `split_safe` still applies. -/
def storeLast' : Fn := { storeLast with
  sig := { storeLast.sig with inputs := [.ref 3 .mut (.ref 4 .mut .int), .ref 5 .mut (.ref 6 .mut .int)] } }
#guard let own := [(3, 0), (4, 0), (5, 0), (6, 0)]
  storeLast'.splits [storeLast] own && storeLast'.map (declaredAs own) = storeLast &&
    (verdict { K := [storeLast], F := storeLast', own }).any fun v =>
      v.official.isEmpty && v.next = #[(1, start 1)] && v.both.isEmpty && v.undeclared.isEmpty

/-- A statement that uses and assigns the same variable. The facts have this use, so both rule sets find the error. But
`-Zpolonius=next` itself and today's borrow checker overlook it and accept this program, if it is written by hand as MIR
(`moved_to_itself` in `Testing/hand_written.rs`). rustc never makes such a statement from Rust code.
```
r = &mut b;  r = move r;  drop(b);  **r = 1;
``` -/
def movedToItself : Crate := withMain [] [.box .int, mutBox 0] [
  .assign ⟨1, []⟩ (.box (.const 0)) 1,
  .assign ⟨2, []⟩ (.ref 1 .mut ⟨1, []⟩) 2,
  .assign ⟨2, []⟩ (use (.move ⟨2, []⟩)) 3,
  .drop ⟨1, []⟩ 4,
  .assign ⟨2, [.deref, .deref]⟩ (use (.const 1)) 5,
  .ret]
#guard rejected movedToItself && !official movedToItself && !next movedToItself && goesWrong movedToItself

/-- Why the theorem asks that the result of a function is never borrowed. Here one part of the result borrows from
another one. The rules find no error, because the loan is behind a box, and the caller sees two parts that have nothing
to do with each other. rustc never makes such MIR: a function puts its result together only at the end.
```
fn f<'a>(r: &'a i32, b: Box<i32>) -> (Box<i32>, &'a i32) { result = (b, r);  result.1 = &*result.0; }
let x = 1;  let b = Box::new(2);  let p = f(&x, b);  drop(p.0);  let _y = *p.1;
``` -/
def resultBorrowed : Crate :=
  withMain [{
      sig := { lifetimes := 1, bounds := [], inputs := [.ref 0 .shr .int, .box .int],
               output := .pair (.box .int) (.ref 0 .shr .int) }
      locals := []
      code := [
        .assign ⟨0, []⟩ (.make (.pair (.op (.move ⟨2, []⟩)) (.op (.copy ⟨1, []⟩)))) 1,
        .assign ⟨0, [.snd]⟩ (.ref 1 .shr ⟨0, [.deref, .fst]⟩) 2,
        .ret] }]
    [.int, .box .int, .ref 0 .shr .int, .pair (.box .int) (.ref 1 .shr .int), .int] [
    .assign ⟨1, []⟩ (use (.const 1)) 1,
    .assign ⟨2, []⟩ (.box (.const 2)) 2,
    .assign ⟨3, []⟩ (.ref 2 .shr ⟨1, []⟩) 3,
    .call 4 1 [3] [.copy ⟨3, []⟩, .move ⟨2, []⟩] 4 none,
    .drop ⟨4, [.fst]⟩ 5,
    .assign ⟨5, []⟩ (use (.copy ⟨4, [.deref, .snd]⟩)) 6,
    .ret]
#guard !resultBorrowed.valid && (verdicts resultBorrowed).any (·.all (·.accepts)) && goesWrong resultBorrowed

/-! ## Every part of the facts is needed

`Testing/Random.lean` has 34 wrong versions of the facts. 1 to 32 accept a program that goes wrong, except for number 27, and
`fuzz SEED COUNT VERSION` finds one, except for 29. These are programs for some of them that are easy to read, or that random
programs hardly find. Number 27 rejects too much: only the comparison with rustc finds it. For 33 and 34 no program is known
that goes wrong (see the README). -/

def fooled (K : Crate) (version : Nat) (inputs : List Int := []) : Bool :=
  K.valid && (verdicts K version).any (·.all (·.accepts)) && goesWrong K inputs && rejected K

-- If a reborrow only had to respect the first `&mut` on the way.
#guard fooled twoLevels 10
-- If loans moved only forward along with the lifetimes behind `&mut`, in the rules of `-Zpolonius=next`.
#guard fooled throughMut 12

/-- If an assignment to a field ended the loans of the other fields, too.
```
let mut x = (1, Box::new(2));  let r = &mut *x.1;  x.0 = 5;  drop(x.1);  *r = 3;
``` -/
def fieldKills : Single where
  vars := [.box .int, .pair .int (.box .int), .ref 0 .mut .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 2)) 1,
    .assign ⟨1, []⟩ (.make (.pair (.op (.const 1)) (.op (.move ⟨0, []⟩)))) 2,
    .assign ⟨2, []⟩ (.ref 1 .mut ⟨1, [.deref, .snd]⟩) 3,
    .assign ⟨1, [.fst]⟩ (use (.const 5)) 4,
    .drop ⟨1, [.snd]⟩ 5,
    .assign ⟨2, [.deref]⟩ (use (.const 3)) 6,
    .ret]
#guard fooled fieldKills 13

/-- If a `&mut` in a struct were overlooked where the rules of `-Zpolonius=next` ask how loans move along with a
lifetime. This is `throughMut` with `q` in a struct.
```
let mut x = Box::new(1);  let mut y = Box::new(2);  let mut p = &mut x;
let q = (&mut p, 0);  *q.0 = &mut y;  drop(y);  **p = 3;
``` -/
def throughStruct : Single where
  vars := [.box .int, .box .int, .ref 0 .mut (.box .int), .ref 1 .mut (.ref 2 .mut (.box .int)),
    .pair (.ref 6 .mut (.ref 7 .mut (.box .int))) .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.ref 3 .mut ⟨0, []⟩) 3,
    .assign ⟨3, []⟩ (.ref 4 .mut ⟨2, []⟩) 4,
    .assign ⟨4, []⟩ (.make (.pair (.op (.move ⟨3, []⟩)) (.op (.const 0)))) 5,
    .assign ⟨4, [.deref, .fst]⟩ (.ref 5 .mut ⟨1, []⟩) 6,
    .drop ⟨1, []⟩ 7,
    .assign ⟨2, [.deref, .deref]⟩ (use (.const 3)) 8,
    .ret]
#guard fooled throughStruct 18

/-- `b` is a box in a box. First come two borrows of parts of it, at nodes 2 and 3. Then the inner box is replaced
through `w`, and the old number is read through `r`. -/
def replaced (first second : Rvalue) (w r : Var) (tw tr : Ty) : Single where
  vars := [.box .int, .box (.box .int), tw, tr, .box .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.move ⟨0, []⟩)) 2,
    .assign ⟨if first matches .ref _ .mut _ then w else r, []⟩ first 3,
    .assign ⟨if first matches .ref _ .mut _ then r else w, []⟩ second 4,
    .assign ⟨4, []⟩ (.box (.const 2)) 5,
    .drop ⟨w, [.deref]⟩ 6,
    .assign ⟨w, [.deref]⟩ (use (.move ⟨4, []⟩)) 7,
    .assign ⟨5, []⟩ (use (.copy ⟨r, [.deref]⟩)) 8,
    .ret]

/-- If reading invalidated nothing: `w = &mut *b; r = &**b;`. -/
def readAfterMut : Single :=
  replaced (.ref 5 .mut ⟨1, [.deref]⟩) (.ref 6 .shr ⟨1, [.deref, .deref]⟩) 2 3 (.ref 0 .mut (.box .int)) (.ref 1 .shr .int)
#guard fooled readAfterMut 7

/-- If a mutable borrow only counted as reading: `r = &**b; w = &mut *b;`. -/
def mutAfterShared : Single :=
  replaced (.ref 5 .shr ⟨1, [.deref, .deref]⟩) (.ref 6 .mut ⟨1, [.deref]⟩) 2 3 (.ref 0 .mut (.box .int)) (.ref 1 .shr .int)
#guard fooled mutAfterShared 9

/-- If borrowing `b` did not read what is in it: `w = &mut *b; q = &b; r = &***q;`, then as above. -/
def readDeep : Single where
  vars := [.box .int, .box (.box .int), .ref 0 .mut (.box .int), .ref 1 .shr (.box (.box .int)), .ref 2 .shr .int,
    .box .int, .int]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.move ⟨0, []⟩)) 2,
    .assign ⟨2, []⟩ (.ref 5 .mut ⟨1, [.deref]⟩) 3,
    .assign ⟨3, []⟩ (.ref 6 .shr ⟨1, []⟩) 4,
    .assign ⟨4, []⟩ (.ref 7 .shr ⟨3, [.deref, .deref, .deref]⟩) 5,
    .assign ⟨5, []⟩ (.box (.const 2)) 6,
    .drop ⟨2, [.deref]⟩ 7,
    .assign ⟨2, [.deref]⟩ (use (.move ⟨5, []⟩)) 8,
    .assign ⟨6, []⟩ (use (.copy ⟨4, [.deref]⟩)) 9,
    .ret]
#guard fooled readDeep 6

-- If the arguments of a call did not have to fit to the parameters, or the result to its variable.
#guard fooled (twoArguments pick [5] dropThenRead) 19 [0]
#guard fooled (twoArguments pick [5] dropThenRead) 20 [0]
-- If a caller did not have to respect `'b: 'a`.
#guard fooled (twoArguments withBound [5, 6] dropThenRead) 21 [0]
-- If a function could keep quiet about what it needs.
#guard fooled (twoArguments wrongSignature [5, 6] dropThenRead) 22 [0]

/-- If a call did not write to the variable for its result.
```
enum E { A(i32), B(i32) }
fn b() -> E { E::B(5) }
let mut e = E::A(1);  if let E::A(ref a) = e { e = b();  let _y = *a; }
``` -/
def variantByCall : Crate :=
  withMain [⟨⟨0, [], [], .sum .int .int⟩, [], [.assign ⟨0, []⟩ (.make (.right .int (.op (.const 5)))) 1, .ret]⟩]
    [.sum .int .int, .int, .ref 0 .shr .int, .int] [
    .assign ⟨1, []⟩ (.make (.left (.op (.const 1)) .int)) 1,
    .assign ⟨2, []⟩ (.tag ⟨1, []⟩ [0, 1]) 2,
    .switch (.copy ⟨2, []⟩) [(0, 3)] 6,
    .assign ⟨3, []⟩ (.ref 1 .shr ⟨1, [.left]⟩) 4,
    .call 1 1 [] [] 5 none,
    .assign ⟨4, []⟩ (use (.copy ⟨3, [.deref]⟩)) 6,
    .ret]
#guard fooled variantByCall 23

/-- If a call did not access its arguments.
```
fn eat(b: Box<i32>) { drop(b) }
let b = Box::new(1);  let r = &b;  eat(b);  let _y = **r;
``` -/
def eaten : Crate :=
  withMain [⟨⟨0, [], [.box .int], .int⟩, [], [.drop ⟨1, []⟩ 1, .assign ⟨0, []⟩ (use (.const 0)) 2, .ret]⟩]
    [.box .int, shrBox 0, .int, .int] [
    .assign ⟨1, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.ref 1 .shr ⟨1, []⟩) 2,
    .call 3 1 [] [.move ⟨1, []⟩] 3 none,
    .assign ⟨4, []⟩ (use (.copy ⟨2, [.deref, .deref]⟩)) 4,
    .ret]
#guard fooled eaten 24

/-- If the end of a function did not end the life of its parameters. MIR does not mention their storage.
```
fn to_parameter<'a>(x: i32) -> &'a i32 { &x }
let r = to_parameter(1);  let _y = *r;
``` -/
def toParameter : Crate :=
  withMain [⟨⟨1, [], [.int], .ref 0 .shr .int⟩, [], [.assign ⟨0, []⟩ (.ref 1 .shr ⟨1, []⟩) 1, .ret]⟩]
    [.ref 0 .shr .int, .int] [
    .call 1 1 [1] [.const 1] 1 none,
    .assign ⟨2, []⟩ (use (.copy ⟨1, [.deref]⟩)) 2,
    .ret]
#guard fooled toParameter 25

/-- If the lifetimes of the signature were not live everywhere: nobody uses `slot` after the assignment, but the caller
has the place that it points to.
```
fn stash<'a, 's>(slot: &'s mut &'a Box<i32>) { let x = Box::new(1);  *slot = &x; }
let a = Box::new(2);  let mut p = &a;  stash(&mut p);  let _y = **p;
``` -/
def stashed : Crate :=
  withMain [{
      sig := { lifetimes := 2, bounds := [(0, 1)], inputs := [.ref 1 .mut (shrBox 0)], output := .int }
      locals := [.box .int, shrBox 2]
      code := [
        .assign ⟨2, []⟩ (.box (.const 1)) 1,
        .assign ⟨3, []⟩ (.ref 3 .shr ⟨2, []⟩) 2,
        .assign ⟨1, [.deref]⟩ (use (.copy ⟨3, []⟩)) 3,
        .assign ⟨0, []⟩ (use (.const 0)) 4,
        .drop ⟨2, []⟩ 5,
        .ret] }]
    [.box .int, shrBox 0, .ref 1 .mut (shrBox 2), .int, .int] [
    .assign ⟨1, []⟩ (.box (.const 2)) 1,
    .assign ⟨2, []⟩ (.ref 3 .shr ⟨1, []⟩) 2,
    .assign ⟨3, []⟩ (.ref 4 .mut ⟨2, []⟩) 3,
    .call 4 1 [5, 6] [.move ⟨3, []⟩] 4 none,
    .assign ⟨5, []⟩ (use (.copy ⟨2, [.deref, .deref]⟩)) 5,
    .ret]
#guard fooled stashed 26

/-! ## Panics

After a panic, the functions that wait drop their variables, the last one first. In Rust, code of a program only runs there
if it belongs to a type with its own `Drop`. This type stands for that:
```
struct Look<'a>(&'a i32);
impl Drop for Look<'_> { fn drop(&mut self) { let _y = *self.0; } }
``` -/

/-- A box is changed by a function that panics. After that its owner drops it.
```
fn set_and_panic(b: &mut Box<i32>) { *b = Box::new(2);  panic!() }
let mut b = Box::new(1);  set_and_panic(&mut b);
```
The function `panic` never returns, so it does not matter where the program would go on after it. Here it is the node for a panic,
as in the translation of real functions. -/
def dropAfterPanic : Crate :=
  withMain [⟨⟨1, [], [mutBox 0], .int⟩, [.box .int, .int], [
      .assign ⟨2, []⟩ (.box (.const 2)) 1,
      .drop ⟨1, [.deref]⟩ 2,
      .assign ⟨1, [.deref]⟩ (use (.move ⟨2, []⟩)) 3,
      .call 3 2 [] [] 4 (some 4),
      .resume]⟩, panic]
    [.box .int, mutBox 0, .int] [
    .assign ⟨1, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.ref 1 .mut ⟨1, []⟩) 2,
    .call 3 1 [2] [.move ⟨2, []⟩] 3 (some 5),
    .drop ⟨1, []⟩ 4,
    .ret,
    .drop ⟨1, []⟩ 6,
    .resume]
#guard accepted dropAfterPanic && ends dropAfterPanic

/-- If nothing happened after a panic: the function that is called has freed `a`, and then `l` is dropped.
```
fn eat_and_panic(b: Box<i32>) { panic!() }
let a = Box::new(1);  let l = Look(&*a);  eat_and_panic(a);
``` -/
def eatenBeforePanic : Crate :=
  withMain [⟨⟨0, [], [.box .int], .int⟩, [.int], [
      .call 2 2 [] [] 1 (some 2),
      .unreachable,
      .drop ⟨1, []⟩ 3,
      .resume]⟩, panic]
    [.box .int, .ref 0 .shr .int, .int, .int] [
    .assign ⟨1, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.ref 1 .shr ⟨1, [.deref]⟩) 2,
    .call 3 1 [] [.move ⟨1, []⟩] 3 (some 4),
    .ret,
    .assign ⟨4, []⟩ (use (.copy ⟨2, [.deref]⟩)) 5,
    .resume]
#guard fooled eatenBeforePanic 28

/-- If a panic did not end the life of the variables: `x` is gone when `l` is dropped.
```
fn stash_and_panic<'a>(slot: &mut &'a i32) { let x = 1;  *slot = &x;  panic!() }
let a = 2;  let mut l = Look(&a);  stash_and_panic(&mut l.0);
``` -/
def stashedBeforePanic : Crate :=
  withMain [{
      sig := { lifetimes := 2, bounds := [(0, 1)], inputs := [.ref 1 .mut (.ref 0 .shr .int)], output := .int }
      locals := [.int, .ref 2 .shr .int, .int]
      code := [
        .assign ⟨2, []⟩ (use (.const 1)) 1,
        .assign ⟨3, []⟩ (.ref 3 .shr ⟨2, []⟩) 2,
        .assign ⟨1, [.deref]⟩ (use (.copy ⟨3, []⟩)) 3,
        .call 4 2 [] [] 4 (some 5),
        .unreachable,
        .resume] }, panic]
    [.int, .ref 0 .shr .int, .ref 1 .mut (.ref 2 .shr .int), .int, .int] [
    .assign ⟨1, []⟩ (use (.const 2)) 1,
    .assign ⟨2, []⟩ (.ref 3 .shr ⟨1, []⟩) 2,
    .assign ⟨3, []⟩ (.ref 4 .mut ⟨2, []⟩) 3,
    .call 4 1 [5, 6] [.move ⟨3, []⟩] 4 (some 5),
    .ret,
    .assign ⟨5, []⟩ (use (.copy ⟨2, [.deref]⟩)) 6,
    .resume]
#guard fooled stashedBeforePanic 29

#guard fooled usedIfGone 30
-- If a part could be used without the rest, whatever lifetimes are in its type, or also behind a reference.
#guard fooled danglingPart 31
#guard fooled dangling 32

/-! ## Places without a value

The rules of Polonius do not look for them. This is what `Safety/Gaps.lean` is for. -/

/-- Here `main` has a result. The examples above leave it out. -/
def returning : Crate → Crate
  | [] => []
  | F :: K => { F with
      code := F.code.map (fun | .ret => .assign ⟨0, []⟩ (use (.const 0)) F.code.length | i => i) ++ [.ret] } :: K

/-- The check for places without a value finds nothing. -/
def filled (K : Crate) : Bool := accepted (returning K) && (returning K).all Fn.filled

/-- The program uses something without a value. The check notices it, but not if the mistake `version` is in it (see
`Testing/Gaps.lean`). -/
def unnoticed (K : Crate) (version : Nat) (inputs : List Int := []) : Bool :=
  accepted (returning K) && !filled K && (returning K).all (filledWrong version) &&
    run (returning K) inputs matches some (.error .uninit)

#guard filled inOrder && filled (problemCase findOrSet) && filled recursionInOrder && filled dropAfterPanic

/-- A variable that has a value only sometimes. `test` finds out whether it has one, and `drop` does nothing if it has none.
```
let mut b = None;  if input() == 0 { b = Some(Box::new(1)); }  if let Some(b) = &b { let _y = **b; }
``` -/
def sometimes : Single where
  vars := [.int, .box .int]
  code := [
    .assign ⟨0, []⟩ .input 1,
    .switch (.copy ⟨0, []⟩) [(0, 2)] 3,
    .assign ⟨1, []⟩ (.box (.const 1)) 3,
    .test ⟨1, []⟩ 4 5,
    .assign ⟨0, []⟩ (use (.copy ⟨1, [.deref]⟩)) 5,
    .drop ⟨1, []⟩ 6,
    .ret]
#guard filled sometimes && [[0], [1]].all (ends sometimes ·)

/-- The same without `test`. -/
def always : Single := { sometimes with code := sometimes.code.set 3 (.goto 4) }
#guard accepted always && !filled always && ends always [0] && run always [1] matches some (.error .uninit)

/-- After a panic the variable for the result has no value, and also not the old one. So the rules do not notice that the old
value of `r` leads to a box that is gone. -/
def noResult : Crate :=
  withMain [⟨⟨1, [], [], .ref 0 .shr .int⟩, [.int], [.call 1 2 [] [] 1 (some 2), .unreachable, .resume]⟩, panic]
    [.box .int, .ref 0 .shr .int, .int] [
    .assign ⟨1, []⟩ (.box (.const 1)) 1,
    .assign ⟨2, []⟩ (.ref 1 .shr ⟨1, [.deref]⟩) 2,
    .drop ⟨1, []⟩ 3,
    .call 2 1 [2] [] 4 (some 5),
    .ret,
    .assign ⟨3, []⟩ (use (.copy ⟨2, [.deref]⟩)) 6,
    .resume]
#guard unnoticed noResult 5

/-- An argument without a value. -/
def argument : Crate :=
  withMain [⟨⟨0, [], [.int], .int⟩, [], [.assign ⟨0, []⟩ (use (.copy ⟨1, []⟩)) 1, .ret]⟩] [.int, .int]
    [.call 1 1 [] [.copy ⟨2, []⟩] 1 none, .ret]
#guard unnoticed argument 6

/-- `Box::new(x)`, where `x` has no value. -/
def boxed : Single where
  vars := [.int, .box .int]
  code := [.assign ⟨1, []⟩ (.box (.copy ⟨0, []⟩)) 1, .ret]
#guard unnoticed boxed 11

/-- Both parts are gone, and only one of them gets a new value.
```
let mut x = (Box::new(1), Box::new(2));  drop(x.0);  drop(x.1);  x.0 = Box::new(3);  let y = x.1;
``` -/
def onePart : Single where
  vars := [.box .int, .box .int, .pair (.box .int) (.box .int)]
  code := [
    .assign ⟨0, []⟩ (.box (.const 1)) 1,
    .assign ⟨1, []⟩ (.box (.const 2)) 2,
    .assign ⟨2, []⟩ (.make (.pair (.op (.move ⟨0, []⟩)) (.op (.move ⟨1, []⟩)))) 3,
    .drop ⟨2, [.fst]⟩ 4,
    .drop ⟨2, [.snd]⟩ 5,
    .assign ⟨2, [.fst]⟩ (.box (.const 3)) 6,
    .assign ⟨1, []⟩ (use (.move ⟨2, [.snd]⟩)) 7,
    .ret]
#guard unnoticed onePart 17
/-- With the first part again, everything is fine. -/
def otherPart : Single := { onePart with code := onePart.code.set 6 (.assign ⟨1, []⟩ (use (.move ⟨2, [.fst]⟩)) 7) }
#guard filled otherPart && ends otherPart

/-! ## The variants of enums

The rules of Polonius do not look for them, either. This is what `Safety/Variants.lean` is for. In Rust, one can only write a
`match`, so there is no Rust code for the programs that go wrong here. -/

/-- The check for variants finds nothing. -/
def certain (K : Crate) : Bool := accepted (returning K) && (returning K).all Fn.tested

/-- The program looks into the wrong variant or gets to `unreachable`. The check notices it, but not if the mistake `version` is
in it (see `Testing/Variants.lean`). -/
def overlooked (K : Crate) (version : Nat) (inputs : List Int := []) : Bool :=
  accepted (returning K) && !certain K && (returning K).all (testedWrong version) &&
    run (returning K) inputs matches some (.error .variant) | some (.error .invalid)

#guard certain inOrder && certain (problemCase findOrSet) && certain variantTaken && certain dropAfterPanic

/-- All variants have a case, and nothing else can happen.
```
enum E { A(i32), B(Box<i32>), C }
match e { E::A(x) => x, E::B(b) => *b, E::C => 0 }
``` -/
def everyCase (e : Expr) : Single where
  vars := [.sum .int (.sum (.box .int) .int), .int, .int, .box .int]
  code := [
    .assign ⟨3, []⟩ (.box (.const 1)) 1,
    .assign ⟨0, []⟩ (.make e) 2,
    .assign ⟨1, []⟩ (.tag ⟨0, []⟩ [0, 1, 2]) 3,
    .switch (.copy ⟨1, []⟩) [(0, 5), (1, 6), (2, 7)] 4,
    .unreachable,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.left]⟩)) 8,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.deref, .left, .right]⟩)) 8,
    .assign ⟨2, []⟩ (use (.const 0)) 8,
    .ret]
def caseA := everyCase (.left (.op (.const 1)) (.sum (.box .int) .int))
def caseB := everyCase (.right .int (.left (.op (.move ⟨3, []⟩)) .int))
def caseC := everyCase (.right .int (.right (.box .int) (.op (.const 1))))
#guard [caseA, caseB, caseC].all fun P => certain P && filled P && ends P

/-- Without the case for the last variant, or with the wrong one. -/
def withCases (P : Single) (cases : List (Int × Node)) : Single :=
  { P with code := P.code.set 3 (.switch (.copy ⟨1, []⟩) cases 4) }
#guard !certain (withCases caseA [(0, 5), (1, 6)]) && ends (withCases caseA [(0, 5), (1, 6)])
#guard overlooked (withCases caseC [(0, 5), (1, 6)]) 15
#guard !certain (withCases caseA [(0, 6), (1, 5), (2, 7)])

/-- In the branch for the first variant something happens to the enum `x0`, and then the program looks into that variant. -/
def looks (vars : List Ty) (i : Instr) (p : Place := ⟨0, []⟩) : Single where
  vars := .sum .int .int :: .int :: .int :: vars
  code := [
    .assign ⟨0, []⟩ (.make (.left (.op (.const 1)) .int)) 1,
    .assign ⟨1, []⟩ (.tag ⟨0, []⟩ [0, 1]) 2,
    .switch (.copy ⟨1, []⟩) [(0, 3)] 6,
    i,
    .goto 5,
    .assign ⟨2, []⟩ (use (.copy ⟨p.var, .left :: p.path⟩)) 6,
    .ret]
def second : Rvalue := .make (.right .int (.op (.const 2)))
#guard certain (looks [] (.goto 4)) && ends (looks [] (.goto 4))
/-- The enum gets the other variant. -/
def nowSecond : Single := looks [] (.assign ⟨0, []⟩ second 4)
#guard overlooked nowSecond 8
/-- It gets it through a reference. -/
def throughRef : Single :=
  let P := looks [.ref 0 .mut (.sum .int .int)] (.assign ⟨3, []⟩ (.ref 1 .mut ⟨0, []⟩) 4)
  { P with code := P.code.set 4 (.assign ⟨3, [.deref]⟩ second 5) }
#guard overlooked throughRef 9
/-- A call returns it. -/
def fromCall : Crate :=
  withMain [⟨⟨0, [], [], .sum .int .int⟩, [], [.assign ⟨0, []⟩ second 1, .ret]⟩]
    (looks [] (.goto 4)).vars ((looks [] (.goto 4)).code.map Single.instr |>.set 3 (.call 1 1 [] [] 4 none))
#guard overlooked fromCall 10

/-- The enum is a part of a struct, and all of the struct gets a new value. -/
def aroundEnum : Single where
  vars := [.pair (.sum .int .int) .int, .int, .int]
  code := [
    .assign ⟨0, []⟩ (.make (.pair (.left (.op (.const 1)) .int) (.op (.const 1)))) 1,
    .assign ⟨1, []⟩ (.tag ⟨0, [.fst]⟩ [0, 1]) 2,
    .switch (.copy ⟨1, []⟩) [(0, 3)] 5,
    .assign ⟨0, []⟩ (.make (.pair (.right .int (.op (.const 2))) (.op (.const 1)))) 4,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.left, .fst]⟩)) 5,
    .ret]
#guard overlooked aroundEnum 11

/-- The enum gets another variant after its number was read. -/
def oldNumber : Single where
  vars := [.sum .int .int, .int, .int]
  code := [
    .assign ⟨0, []⟩ (.make (.left (.op (.const 1)) .int)) 1,
    .assign ⟨1, []⟩ (.tag ⟨0, []⟩ [0, 1]) 2,
    .assign ⟨0, []⟩ second 3,
    .switch (.copy ⟨1, []⟩) [(0, 4)] 5,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.left]⟩)) 5,
    .ret]
#guard overlooked oldNumber 12

/-- The case for the number 1 is the first one in the list. -/
def wrongOrder : Single where
  vars := [.sum .int .int, .int, .int]
  code := [
    .assign ⟨0, []⟩ second 1,
    .assign ⟨1, []⟩ (.tag ⟨0, []⟩ [0, 1]) 2,
    .switch (.copy ⟨1, []⟩) [(1, 3)] 4,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.left]⟩)) 4,
    .ret]
#guard overlooked wrongOrder 16

/-- `test` goes on at the same node in both cases. -/
def sameNode : Single where
  vars := [.sum .int .int, .int]
  code := [
    .assign ⟨0, []⟩ second 1,
    .test ⟨0, [.left]⟩ 2 2,
    .assign ⟨1, []⟩ (use (.copy ⟨0, [.left]⟩)) 3,
    .ret]
#guard overlooked sameNode 18

/-- On one of two ways the variable has the number of the variant, on the other one it is just a number. -/
def sometimesNumber : Single where
  vars := [.sum .int .int, .int, .int]
  code := [
    .assign ⟨0, []⟩ second 1,
    .assign ⟨2, []⟩ .input 2,
    .switch (.copy ⟨2, []⟩) [(0, 3)] 4,
    .assign ⟨1, []⟩ (.tag ⟨0, []⟩ [0, 1]) 5,
    .assign ⟨1, []⟩ (use (.const 0)) 5,
    .switch (.copy ⟨1, []⟩) [(0, 6)] 7,
    .assign ⟨2, []⟩ (use (.copy ⟨0, [.left]⟩)) 7,
    .ret]
#guard overlooked sometimesNumber 21 [1] && ends sometimesNumber [0]

/-- The storage of a variable begins twice. -/
def twoStorages : Single where
  vars := [.int]
  code := [.storageLive 0 1, .storageLive 0 2, .ret]
#guard overlooked twoStorages 19

end Testing.Examples
