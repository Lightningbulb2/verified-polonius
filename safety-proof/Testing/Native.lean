/-
Runs random programs on a real machine, and compares this with the model: with what running a program does according to
`Safety/Lang.lean`.

    native emit SEED COUNT               the programs as Rust code
    native expect SEED COUNT [WRONG]     what they should print, see scripts/native.sh

With WRONG, something in the model is wrong (`wrong` below), and there must be differences.

The programs pass all checks in `rustc_safe`, so nothing should go wrong with them on a real machine, either. They are written as
MIR by hand. `vp-rustc` compiles them, and it must accept all of them. All that rustc does after borrow checking is a part of the
test: it finds out which drops have nothing to do because the value was moved away, writes out the others, and makes machine code,
with or without optimizations.

Each program runs with several lists of inputs. It prints one line for each of them, for example

    7 1: 0.0=5 0.1=B0:5 0.2=&B0 1.0 0.3=(5,L1) 0.4-0 end

* `0.3`: the program is at node 3 of function 0. After 150 nodes it stops.
* `=(5,L1)`: this value was stored by an assignment or a call. It is shown with all that it owns: `L` and `R` are the variants of
  an enum, `B0:5` is box number 0 with a 5 in it, `&B0` a reference to something in this box, and `&v` one to something in a
  variable.
* `-0,2`: these boxes were freed.
* At the end: `end`; `panic` if `main` ended with a panic; `abort` if a panic got to a call without code for this case.

So the comparison shows the way through the program, all numbers, which variants enums have, where references lead to, and when
memory is freed. Memory that was freed is overwritten and not used again. If the real program read it, there would be a
difference.
-/
import Testing.Write
import Testing.Variants

namespace Testing
open Safety

/-- At the end of a function, and at the end of the code that runs after a panic, all variables are dropped that can own a box and
were not dropped before. So it is in Rust, but the random programs hardly do it by themselves. -/
def dropsAtEnd (F : Fn) : Fn :=
  if isPanic F then F else
  let own := (List.range F.vars.length).filter fun x => x ≠ 0 && hasBox (F.vars[x]?.getD .int) &&
    F.code.all fun | .drop p _ => p.var ≠ x | _ => true
  let first := F.code.length
  let second := first + own.length + 1
  let drops : Nat → List Instr := fun start => own.zipIdx.map fun (x, j) => .drop ⟨x, []⟩ (start + j + 1)
  { F with code := F.code.map (fun | .ret => .goto first | .resume => .goto second | i => i) ++ drops first ++ [.ret] ++
      drops second ++ [.resume] }

/-- What rustc asks of the code that runs after a panic (`check_cleanup_control_flow` in `validate.rs`). Put all nodes together
that can only be reached through the same first one. Then each group has at most one way out, and no way leads back.
`panics`: where such code begins, `after`: all of its nodes. -/
def tree (P : Ctx) (panics after : List Node) : Bool :=
  let avoiding := after.map fun a => (a, reachable (P.withCode (P.code.set a .unreachable)) (panics.filter (· ≠ a)))
  let through := fun (b : Node) => (avoiding.filter fun (a, l) => a = b || !l.contains b).map (·.1)
  let first := fun (b : Node) => ((through b).find? fun a => (through a).length = 1).getD b
  let ways := (after.flatMap fun b => ((P.code[b]?.map (·.succs)).getD []).map fun m => (first b, first m)).eraseDups.filter
    fun (a, b) => a ≠ b
  (ways.map (·.1)).eraseDups.length = ways.length &&
    after.all fun b => ((List.range after.length).foldl (fun a _ => a.bind fun a => ways.lookup a) (some (first b))).isNone

/-- This is so for all MIR that rustc makes from Rust code: normal code does not go on in code that runs after a panic, or the
other way round, and nothing is made of parts of the variable that gets the result, as in `x = f(move x)` or `x = (1, x.0)`. There
the real machine may store a part of the result before it reads the rest. -/
def usual (P : Ctx) : Bool := Id.run do
  if isPanic P.F then return true
  if P.code.any fun i => i.uses.any i.defs.contains then return false
  let withoutPanics := P.code.map fun (i : Instr) => match i with | .call d f ρ args n _ => .call d f ρ args n none | i => i
  let normal := reachable (P.withCode withoutPanics)
  let panics : List Node := normal.flatMap fun n => match P.code[n]? with | some (Instr.call _ _ _ _ _ (some u)) => [u] | _ => []
  let after := reachable P panics
  return normal.all (fun n => !after.contains n && !(P.code[n]? matches some .resume)) &&
    (after.all fun n => !(P.code[n]? matches some .ret | some (Instr.call _ _ _ _ _ (some _)))) && tree P panics.eraseDups after

/-- The numbers that the program does not know in advance, for each run. After them come only zeros. -/
def runs : List (List Int) := [[1, 0, 1, 1], [0, 1, 0, 0], [0, 0, 1, 0, 1, 1, 0, 1], [2, 1, 2, 0, 1, 2, 1, 0, 1]]

def limit : Nat := 150

/-- Drops something for the second time, without a new value or new storage in between. For the model, there is nothing left to
drop. But rustc's flag, which says if there is a value, still says so after a drop. MIR that rustc makes from Rust code never does
this: after a drop, the storage of the variable ends, and this clears the flag. -/
def dropsTwice (K : Crate) (inputs : List Int) : Bool := Id.run do
  let mut m := K.start inputs
  let mut gone : List Addr := []
  for _ in List.range limit do
    let s := m.config.st
    if let some (.drop p _) := K[m.fn]?.bind (·.code[m.config.node]?) then
      let P := K[m.fn]!.program K
      if let .ok a := s.addr P p.var p.path then
        if let .ok v := s.read a then
          if (holes s a v).any gone.contains then return true
        gone := a :: gone
    let .ok (some next) := m.step K | return false
    m := next
  return false
where
  /-- The parts of a value that are not there. -/
  holes (s : State) (a : Addr) (v : Val) : List Addr := (go s (s.next + 1) a v)
  go (s : State) : Nat → Addr → Val → List Addr
    | 0, _, _ => []
    | k + 1, a, v => match v with
      | .uninit => [a]
      | .box b => match s.mem b with | some w => go s k ⟨b, []⟩ w | none => []
      | .pair v w => go s k ⟨a.block, .fst :: a.path⟩ v ++ go s k ⟨a.block, .snd :: a.path⟩ w
      | .left v => go s k ⟨a.block, .left :: a.path⟩ v
      | .right v => go s k ⟨a.block, .right :: a.path⟩ v
      | _ => []

/-- For rustc, to look for the variant of an enum is to use all of it. For us it is allowed if what is in the enum was moved away. -/
def wholeEnums (F : Fn) : Fn := { F with code := F.code.map fun | .assign p (.tag q _) n => .assign p (.ref 0 .shr q) n | i => i }

/-- A value is moved out from behind a reference in one of the runs. -/
def swaps (K : Crate) : Bool := runs.any fun inputs => (run K limit (K.start inputs) []).2.any fun (f, n) =>
  K[f]?.any fun F => F.code[n]?.any (takes { K, F })

/-- Programs that pass all checks in `rustc_safe`, and which `vp-rustc` accepts, too. In a few points it asks for more, see
`likeRustc` and `dropsByCall`. One in four is about enums, and one in four about values that are moved out from behind a
reference. -/
def harmless (seed count : Nat) : List (Crate × Style) := Id.run do
  let mut gen : Gen := { rng := mkStdGen seed }
  let mut l := []
  let mut k := 0
  while l.length < count do
    k := k + 1
    let kind := l.length % 4
    let ((K, named), gen') :=
      (do return (← if kind = 0 then randEnums else if kind = 1 then randSwaps else anyCrate, ← rand 2) : G (Crate × Nat)).run gen
    gen := gen'
    let style := if named = 0 then .named else .generic
    let K : Crate := (K.map withoutTests).map fun F => settled 0 (if k % 3 = 0 then F else dropsAtEnd F)
    if !K.valid || kind = 1 && !swaps K then continue
    -- mostly those in which memory is freed
    let frees := fun (F : Fn) => F.code.any fun | .drop p _ => (p.ty (F.program K)).any hasBox | _ => false
    if k % 5 ≠ 0 && !K.any frees then continue
    let K : Crate := K.map fun F => separate style { K, F }
    if K.valid && (K.all fun F => (verdict { K, F } (rustcs := true) (calls := true)).any (·.accepts) &&
        (wholeEnums F).filled && F.filled && F.tested && usual { K, F }) &&
      runs.all fun inputs => !dropsTwice K inputs then l := (K, style) :: l
  return l.reverse

/-! ## The model -/

/-- The value with all that it owns. `boxes` are the blocks of all boxes so far. -/
partial def display (boxes : List Block) (s : State) : Val → String
  | .uninit => "nothing"
  | .int n => toString n
  | .box b => s!"B{(boxes.idxOf? b).getD 999}:{((s.mem b).map (display boxes s)).getD "freed"}"
  | .ref a => match boxes.idxOf? a.block with
    | some k => s!"&B{k}"
    | none => "&v"
  | .pair v w => s!"({display boxes s v},{display boxes s w})"
  | .left v => "L" ++ display boxes s v
  | .right v => "R" ++ display boxes s v

/-- Mistakes in the model. All but the last two are made by changing the program. -/
def wrong (version : Nat) (F : Fn) : Fn :=
  let operands (f : Operand → Operand) : Expr → Expr :=
    let rec go : Expr → Expr
      | .op o => .op (f o)
      | .pair a b => .pair (go a) (go b)
      | .left a t => .left (go a) t
      | .right t b => .right t (go b)
    go
  { F with code := F.code.map fun i => match version, i with
    | 1, .drop _ n => .goto n -- a drop does nothing
    | 2, .assign p (.make e) n => -- the value is still there after a move
      .assign p (.make (operands (fun | .move p => .copy p | o => o) e)) n
    | 3, .call d f ρ args n _ => .call d f ρ args n none -- nobody cleans up after a panic
    | 4, .call d f ρ args n u => .call d f ρ args.reverse n u
    | 5, .assign p (.ref r m q) n => .assign p (.ref r m ⟨q.var, []⟩) n -- a reference leads to the whole variable
    | 6, .assign p (.tag q ns) n => .assign p (.tag q ns.reverse) n -- the numbers of the variants
    | 7, .switch o cases other => .switch o cases.tail other -- the first case is overlooked
    | 8, .assign p (.compute e _) n => .assign p (.compute e true) n -- two results instead of one
    | 9, .assign p (.make (.pair a b)) n => .assign p (.make (.pair b a)) n
    | _, i => i }

/-- What the program prints. -/
def trace (version : Nat) (K : Crate) : Nat → Machine → List Block → String → String
  | 0, _, _, out => out ++ " stopped"
  | k + 1, m, boxes, out => Id.run do
    let s := m.config.st
    let out := out ++ s!" {m.fn}.{m.config.node}"
    let i := K[m.fn]?.bind (·.code[m.config.node]?)
    let boxes := if i matches some (.assign _ (.box _) _) then boxes ++ [s.next] else boxes
    match m.step K with
    | .error e => return out ++ s!" ERROR {repr e}"
    | .ok none => return out ++ if i matches some .ret then " end" else if m.callers.isEmpty then " panic" else " abort"
    | .ok (some m') =>
      let mut t := m'.config.st
      -- the place that got a value
      let place : Option Place := match i, m.callers with
        | some (.assign p ..), _ => some p
        | some .ret, w :: _ => match K[w.fn]?.bind (·.code[w.node]?) with
          | some (.call d ..) => some ⟨d, []⟩
          | _ => none
        | _, _ => none
      let some F := K[m'.fn]? | return out ++ " ERROR"
      -- mistakes that are not in the program: what is stored through a reference is lost, and what is in a dropped box stays
      if version = 10 && place.any (·.path.contains .deref) then t := { t with mem := s.mem }
      if version = 11 && i matches some (.drop ..) then
        let first := boxes.find? fun b => (s.mem b).isSome && (t.mem b).isNone
        t := { t with mem := fun b => if some b ≠ first && boxes.contains b then s.mem b else t.mem b }
      let mut out := out
      if let some p := place then
        out := out ++ "=" ++ match t.addr (F.program K) p.var p.path >>= t.read with
          | .ok v => display boxes t v
          | .error e => s!"ERROR {repr e}"
      let freed := boxes.zipIdx.filter fun (b, _) => (s.mem b).isSome && (t.mem b).isNone
      if !freed.isEmpty then out := out ++ "-" ++ ",".intercalate (freed.map fun (_, k) => toString k)
      return trace version K k { m' with config := { m'.config with st := t } } boxes out

/-! ## The real program -/

/-- What all programs need. -/
def prelude : String := "#![feature(custom_mir, core_intrinsics)]
#![allow(warnings, internal_features)]
#![recursion_limit = \"1000\"]
use core::intrinsics::mir::*;
use std::alloc::{GlobalAlloc, Layout, System};

#[derive(Clone, Copy)] #[repr(i32)] pub enum E<A, B> { L(A), R(B) }

/// Address and size of all boxes that the program made.
static mut BOXES: [(usize, usize); 1000] = [(0, 0); 1000];
static mut COUNT: usize = 0;
/// The boxes that were freed since the last node.
static mut FREED: [usize; 1000] = [0; 1000];
static mut FREES: usize = 0;
static mut NODES: usize = 0;
static mut INPUTS: &[i32] = &[];

fn number(address: usize) -> Option<usize> { unsafe {
    (0..COUNT).find(|&k| BOXES[k].0 <= address && address < BOXES[k].0 + BOXES[k].1)
} }

struct Memory;
#[global_allocator] static MEMORY: Memory = Memory;
unsafe impl GlobalAlloc for Memory {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { System.alloc(l) }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let Some(k) = number(p as usize) else { return System.dealloc(p, l) };
        FREED[FREES] = k; FREES += 1;
        for i in 0..l.size() { p.add(i).write_volatile(0x5a) }
    }
}

/// Prints at once, because the program can be aborted.
fn out(s: &str) {
    use std::{io::Write, mem::ManuallyDrop, os::fd::FromRawFd};
    ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(1) }).write_all(s.as_bytes()).unwrap()
}
fn frees() { unsafe {
    if FREES == 0 { return }
    let mut l = FREED[..FREES].to_vec(); FREES = 0; l.sort();
    out(&format!(\"-{}\", l.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(\",\")));
} }

#[inline(never)] pub fn node(f: i32, n: i32) { unsafe {
    frees();
    if NODES == LIMIT { out(\" stopped\\n\"); std::process::exit(0) }
    NODES += 1;
    out(&format!(\" {f}.{n}\"));
} }
#[inline(never)] pub fn new_box<T>(x: T) -> Box<T> { unsafe {
    let b = Box::new(x);
    BOXES[COUNT] = (&*b as *const T as usize, size_of::<T>()); COUNT += 1;
    b
} }
#[inline(never)] pub fn input() -> i32 { unsafe {
    let Some((&n, rest)) = INPUTS.split_first() else { return 0 };
    INPUTS = rest;
    n
} }
/// These two are never called. rustc only drops a part of a variable if it is moved somewhere.
#[inline(never)] pub fn any<T>() -> T { loop {} }
#[inline(never)] pub fn moved<T>(x: T) { std::mem::forget(x) }
#[inline(never)] pub fn zero() -> i32 { std::hint::black_box(0) }
/// What `*r = x` does with the old value, before it stores the new one.
#[inline(never)] pub fn drop_behind<T>(r: &mut T) { unsafe { std::ptr::drop_in_place(r) } }
/// The first half of `mem::replace`. The second half comes at the next node.
#[inline(never)] pub fn take_behind<T>(r: &mut T) -> T { unsafe { std::ptr::read(r) } }
/// The model does not say what comes out of a calculation. It takes the next number, and leaves out one more.
#[inline(never)] pub fn compute(a: i32, b: i32) -> i32 { std::hint::black_box((a, b)); let n = input(); input(); n }
#[inline(never)] pub fn show<T: Show>(x: &T) { let mut s = \"=\".to_string(); x.show(&mut s); out(&s) }
fn place(address: usize) -> String { number(address).map_or(\"&v\".into(), |k| format!(\"&B{k}\")) }

pub trait Show { fn show(&self, s: &mut String); }
impl Show for i32 { fn show(&self, s: &mut String) { *s += &self.to_string() } }
impl<T: Show> Show for Box<T> { fn show(&self, s: &mut String) {
    *s += &place(&**self as *const T as usize)[1..]; *s += \":\"; (**self).show(s)
} }
impl<'a, T> Show for &'a T { fn show(&self, s: &mut String) { *s += &place(*self as *const T as usize) } }
impl<'a, T> Show for &'a mut T { fn show(&self, s: &mut String) { *s += &place(&raw const **self as usize) } }
impl<A: Show, B: Show> Show for (A, B) { fn show(&self, s: &mut String) {
    *s += \"(\"; self.0.show(s); *s += \",\"; self.1.show(s); *s += \")\"
} }
impl<A: Show, B: Show> Show for E<A, B> { fn show(&self, s: &mut String) {
    match self { E::L(a) => { *s += \"L\"; a.show(s) } E::R(b) => { *s += \"R\"; b.show(s) } }
} }

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    unsafe { INPUTS = RUNS[args[1]]; }
    out(&format!(\"{} {}:\", args[0], args[1]));
    let end = std::panic::catch_unwind(|| { MAINS[args[0]](); }).map_or(\" panic\", |_| \" end\");
    frees();
    out(end); out(\"\\n\");
}
"

namespace Writer
variable (W : Writer)

/-- How a type with a name is printed. -/
def shown (t : Ty) : String :=
  let t := (Ty.renumber W.style (.pair t .int) 0).1.at [.fst] |>.getD .int
  let regions := t.regions.eraseDups
  let lives := if regions.isEmpty then "" else s!"<{", ".intercalate (regions.map fun r => s!"'a{r}")}>"
  let body := match t.unfold with
    | .pair .. => "*s += \"(\"; Show::show(&self.0, s); *s += \",\"; Show::show(&self.1, s); *s += \")\""
    | _ => s!"match self \{ {W.name t}::L(a) => \{ *s += \"L\"; Show::show(a, s) } {W.name t}::R(b) => \{ *s += \"R\"; Show::show(b, s) } }"
  s!"impl{lives} Show for {W.type (fun r => s!"'a{r}") t} \{ fn show(&self, s: &mut String) \{ {body} } }"

def number : Operand → String
  | .const n => s!"{n}_i32"
  | .copy p => W.path p.var p.path
  | .move p => s!"Move({W.path p.var p.path})"

/-- Variables and statements that a node needs besides its instruction. -/
structure Extra where
  vars : List (String × Ty) := []
  code : List String := []

/-- A right-hand side of type `t` at node `n`. MIR has no nested ones, so each part gets a variable, and also what has to be
evaluated before it. -/
partial def value (n : Node) (t : Ty) : Expr → StateM Extra String
  | .op o => return W.number o
  | .pair a b => do
    let (u, v) := match t.unfold with | .pair u v => (u, v) | _ => (.int, .int)
    let x ← part u a (first := !(b matches .op _))
    let y ← part v b
    return s!"{if named then W.name t else ""}({x}, {y})"
  | .left a _ => return s!"{if named then W.name t else "E"}::L({← part (match t.unfold with | .sum u _ => u | _ => .int) a})"
  | .right _ b => return s!"{if named then W.name t else "E"}::R({← part (match t.unfold with | .sum _ v => v | _ => .int) b})"
where
  named : Bool := W.style = .named || t matches .recur ..
  part (u : Ty) (e : Expr) (first : Bool := false) : StateM Extra String := do
    match e, first with
    | .op o, false => return W.number o
    | e, _ =>
      let r ← value n u e
      let x := s!"t{n}x{(← get).vars.length}"
      modify fun m => { vars := m.vars ++ [(x, u)], code := m.code ++ [s!"{x} = {r}; "] }
      return s!"Move({x})"

/-- The code for node `n` of function `f`: the variables that it needs, and its blocks. The first one is `b<n>`. `cleanup`: this
part of the code runs after a panic. -/
def blocks (f : Nat) (cleanup : Bool) (n : Node) (i : Instr) : List String × List String := Id.run do
  let block := fun (j : Nat) (code : String) => s!"  b{n}{if j = 0 then "" else s!"x{j}"}{if cleanup then " (cleanup)" else ""} = \{ {code} }"
  -- a panic that begins here ends the program
  let stop := if cleanup then "UnwindTerminate(ReasonInCleanup)" else "UnwindTerminate(ReasonAbi)"
  let call := fun (what to : String) => s!"Call({what}, ReturnTo({to}), {stop})"
  let type := fun (t : Ty) => W.type (fun _ => "") t
  let first := block 0 (call s!"u = node({f}_i32, {n}_i32)" s!"b{n}x1")
  -- shows what is in the place now
  let shows := fun (j : Nat) (p : Place) (m : Node) => block j (s!"s{n} = &{W.place p}; " ++ call s!"u = show(Move(s{n}))" s!"b{m}")
  let shown := fun (p : Place) => s!"  let s{n}: &{type ((p.ty W.P).getD .int)};"
  let goto := fun (m : Node) => ([], [first, block 1 s!"Goto(b{m})"])
  match i with
  | .assign p (.make e) m =>
    -- the real `mem::replace` has already done this
    if W.P.code.zipIdx.any fun (i, k) => i.succs.contains n && (replaces W.P k).isSome then
      return ([shown p], [first, block 1 s!"Goto(b{n}x2)", shows 2 p m])
    if let (.op (.move q), true) := (e, takes W.P i) then
      let t := (q.ty W.P).getD .int
      let behind := s!"r{n} = &mut {W.place q}; "
      let vars := [shown p, s!"  let r{n}: &mut {type t};"]
      match replaces W.P n with
      | some (_, _, e) =>
        let (r, extra) := (W.value n t e).run {}
        return (vars ++ extra.vars.map (fun (x, t) => s!"  let {x}: {type t};") ++ [s!"  let n{n}: {type t};"],
          [first, block 1 (s!"{String.join extra.code}n{n} = {r}; {behind}" ++
            call s!"{W.place p} = std::mem::replace(Move(r{n}), Move(n{n}))" s!"b{n}x2"), shows 2 p m])
      | none => return (vars, [first, block 1 (behind ++ call s!"{W.place p} = take_behind(Move(r{n}))" s!"b{n}x2"), shows 2 p m])
    let (r, extra) := (W.value n ((p.ty W.P).getD .int) e).run {}
    return (shown p :: extra.vars.map (fun (x, t) => s!"  let {x}: {type t};"),
      [first, block 1 s!"{String.join extra.code}{W.place p} = {r}; Goto(b{n}x2)", shows 2 p m])
  | .assign p (.ref _ k q) m =>
    return ([shown p], [first, block 1 s!"{W.place p} = &{if k = .mut then "mut " else ""}{W.place q}; Goto(b{n}x2)", shows 2 p m])
  | .assign p (.box o) m => return ([shown p], [first, block 1 (call s!"{W.place p} = new_box({W.number o})" s!"b{n}x2"), shows 2 p m])
  | .assign p .input m => return ([shown p], [first, block 1 (call s!"{W.place p} = input()" s!"b{n}x2"), shows 2 p m])
  | .assign p (.compute (.pair (.op a) (.op b)) false) m =>
    return ([shown p], [first, block 1 (call s!"{W.place p} = compute({W.number a}, {W.number b})" s!"b{n}x2"), shows 2 p m])
  | .assign p (.compute ..) _ => return ([], [s!"not in random programs: {repr p}"])
  | .assign p (.tag q values) m =>
    -- the variants from the third one on are in the second one
    let mut l := [first]
    let mut q := q
    let mut j := 1
    for v in values.dropLast do
      l := l ++ [block j s!"d{n} = Discriminant({W.path q.var q.path}); match d{n} \{ 0 => b{n}x{j + 1}, _ => b{n}x{j + 2} }",
        block (j + 1) s!"{W.place p} = {v}_i32; Goto(b{n}x{2 * values.length})"]
      q := ⟨q.var, .right :: q.path⟩
      j := j + 2
    return ([shown p, s!"  let d{n}: i32;"], l ++ [block j s!"{W.place p} = {values.getLastD 0}_i32; Goto(b{n}x{2 * values.length})",
      shows (2 * values.length) p m])
  | .drop p m =>
    -- behind a reference: written by hand, `Drop` only works for what a variable owns
    if !p.owned W.P then return ([s!"  let s{n}: &mut {type ((p.ty W.P).getD .int)};"],
      [first, block 1 (s!"s{n} = &mut {W.place p}; " ++ call s!"u = drop_behind(Move(s{n}))" s!"b{m}")])
    return ([], [first, block 1 s!"Drop({W.path p.var p.path}, ReturnTo(b{m}), {stop})"])
  | .storageLive x m => return ([], [first, block 1 s!"StorageLive({var x}); Goto(b{m})"])
  | .storageDead x m => return ([], [first, block 1 s!"StorageDead({var x}); Goto(b{m})"])
  | .goto m => return goto m
  | .test _ yes _ => return goto yes -- there are none in these programs
  | .switch o cases other =>
    return ([], [first, block 1 s!"match {W.number o} \{ {String.join (cases.map fun (k, m) => s!"{k} => b{m}, ")}_ => b{other} }"])
  | .call d g _ args m u =>
    return ([shown ⟨d, []⟩], [first, block 1 s!"Call({var d} = f{10 * W.k + g}({", ".intercalate (args.map W.number)}), ReturnTo(b{n}x2), {
      match u with | some u => s!"UnwindCleanup(b{u})" | none => stop})", shows 2 ⟨d, []⟩ m])
  | .ret => return ([], [first, block 1 "Return()"])
  | .resume => return ([], [first, block 1 "UnwindResume()"])
  | .unreachable => return ([], [first, block 1 "Unreachable()"])

end Writer

/-- Program number `k`. -/
def native (K : Crate) (style : Style) (k : Nat) : String :=
  let defs := definitions style (K.flatMap fun F => F.vars ++ parts F)
  let line (l : List String) := String.intercalate "\n" l ++ "\n"
  let W (F : Fn) : Writer := { style, k, P := { K, F }, defs }
  line (defs.flatMap fun t => [(W default).definition t, (W default).shown t]) ++
  String.join (K.zipIdx.map fun (F, f) =>
    let W := W F
    if isPanic F then
      s!"pub fn f{10 * k + f}() -> i32 \{ node({f}, 0); std::panic::resume_unwind(Box::new(())) }\n"
    else
      let after := reachable W.P (F.code.flatMap fun | .call _ _ _ _ _ (some u) => [u] | _ => [])
      let code := F.code.zipIdx.map fun (i, n) => W.blocks f (after.contains n) n i
      let dropped := (F.code.filterMap fun | .drop p _ => if p.owned W.P && p.path ≠ [] then some p else none | _ => none).eraseDups
      let begin := if dropped.isEmpty then ["  { Goto(b0) }"] else
        ["  { Call(z = zero(), ReturnTo(first), UnwindTerminate(ReasonAbi)) }", "  first = { match z { 0 => b0, _ => m0 } }"] ++
        dropped.zipIdx.flatMap (fun (p, j) => [
          s!"  m{j} = \{ Call({Writer.var p.var} = any(), ReturnTo(m{j}x), UnwindTerminate(ReasonAbi)) }",
          s!"  m{j}x = \{ Call(u = moved(Move({W.path p.var p.path})), ReturnTo(m{j + 1}), UnwindTerminate(ReasonAbi)) }"]) ++
        [s!"  m{dropped.length} = \{ Unreachable() }"]
      line ([W.head f "dialect = \"analysis\", phase = \"initial\"" []] ++
        ((F.vars.zipIdx.drop (F.sig.inputs.length + 1)).map fun (t, x) => s!"  let v{x}: {W.type (fun _ => "") t};") ++
        ["  let u: ();", "  let z: i32;"] ++ code.flatMap (·.1) ++ begin ++ code.flatMap (·.2) ++ ["}}"]))
where
  /-- The types of what is made on the way to a value. -/
  parts (F : Fn) : List Ty := F.code.flatMap fun
    | .assign _ (.make e) _ => (types e).map fun t => t
    | _ => []
  types : Expr → List Ty
    | .left a u | .right u a => u :: types a
    | .pair a b => types a ++ types b
    | .op _ => []

end Testing
open Safety Testing

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", seed, count] =>
    let programs := (harmless seed.toNat! count.toNat!).zipIdx
    IO.print prelude
    IO.println s!"const LIMIT: usize = {limit};"
    IO.println s!"static RUNS: [&[i32]; {runs.length}] = [{", ".intercalate (runs.map fun l => s!"&{l}")}];"
    IO.println s!"static MAINS: [fn() -> i32; {programs.length}] = [{", ".intercalate (programs.map fun (_, k) => s!"f{10 * k}")}];"
    for ((K, style), k) in programs do IO.print (native K style k)
    return 0
  | "expect" :: seed :: count :: version =>
    let version := (version.head?.map String.toNat!).getD 0
    for ((K, _), k) in (harmless seed.toNat! count.toNat!).zipIdx do
      let K : Crate := K.map (wrong version)
      for (inputs, r) in runs.zipIdx do
        IO.println (trace version K limit (K.start inputs) [] s!"{k} {r}:")
    return 0
  | _ => return 2
