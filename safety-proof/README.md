# Programs that Polonius accepts do not use dangling references

[verified-polonius](../verified-polonius/README.md) proves that its borrow checker reports exactly the errors that the rules
of Polonius define. It does not say whether a program without errors is safe. This half of the project proves that, in Lean
4.29.0, for a core of Rust: programs of any number of functions that call each other, with structs, enums, lists, trees,
lifetime parameters, generic types and code that runs when a value is dropped.

New to the subject? [Borrow checking and Polonius, from the beginning](../docs/background.md) explains it, and
[What you can rely on](../docs/guarantees.md) puts this proof into the context of the whole project.

> Take a program of the core language, and for each of its functions the facts that rustc would give to the borrow
> checker. Two rule sets look for illegal accesses in these facts: the official rules of Polonius, and those of
> `-Zpolonius=next`. Suppose that for every function
>
> * the two rule sets have no error in common, and
> * all relations between the lifetimes of its signature that the function needs are declared there.
>
> Then no run of the program, with any input, of any length and with any depth of recursion, ever reads, writes or frees
> memory that was freed, or follows a reference to something that is not there any more: that was moved away or
> dropped, or was in an enum that has another variant now. This includes what happens after a panic, when the functions
> that wait drop their variables one after the other. And no box is ever inside of itself, so dropping a value comes to
> an end.
>
> If each function also passes two checks that are a part of this project, then **the program never goes wrong at all**:
> every step leads to a next one, until the program is at its end. The first check is about missing values: the program
> never uses a variable, or something that a variable owns, that never got a value, or whose value was moved away or
> dropped. The second one is about enums: the program only looks into the variant in which an enum really is, and never
> gets to a place that rustc marked as unreachable. (`main` must not have parameters.)

The functions are checked one by one, as in rustc: of the functions that it calls, the borrow checker sees only the
signature. The theorem says that this is enough for the whole program.

An error is an access together with the loan that forbids it. So a function is fine if one of the two rule sets accepts
it, and also if both report errors, but never the same one. This is what `vp-rustc` relies on: it reports only what
both rule sets forbid. The second condition concerns functions like
`fn f<'a, 'b>(x: &'a i32, y: &'b i32) -> &'a i32 { y }`, which needs `where 'b: 'a`. The rules call this a `SubsetError`.
The two checks have nothing to do with Polonius. In rustc, the first one is the check for moves (error E0382). For the
second one rustc has nothing: only `match` can look into an enum, and rustc itself makes the MIR for it.

In Lean this is `split_safe` in [Safety/Main.lean](Safety/Main.lean), and `split_checked_safe` for the answer of the
verified checker (`checkBoth`). `accepted_safe` and `checked_safe` say the same for facts that are a little simpler:
they have the lifetimes of the signature in the types of the parameters and of the result, where rustc puts new ones and
requires that they are equal. `official_safe` and `next_safe` are about each rule set alone. `accepted_filled` is the
part about missing values, and `accepted_tested` the one about enums. There is no `sorry`, and only Lean's three standard
axioms are used.

Today's borrow checker, and with it `-Zpolonius=next`, is stricter with undeclared relations than the official rules.
`declared_everywhere` proves that its check is enough for the second condition.

`vp-rustc` settles most functions with a quicker check, which reads an outline of the function and not the facts. It
says yes only if the official rules find nothing (`accept_sound` in `verified-polonius`), so `official_safe` covers it, too.
But this assumes that the outline is right, which is not proved.

**For functions of real crates** there is `rustc_safe`. It is about the facts that rustc itself made. Each function is
checked once, as it is written: type parameters and types of libraries are *black boxes*. The theorem says that a program
never goes wrong if it consists of instances of functions that passed this check. A program does the check: 53,280 of
63,813 functions in 219 crates pass (83 %). 10,455 cannot be translated into the core language, all but 16 of them
because of `unsafe`. Of those that can, all pass but 78. See "Real functions" below, also for what that does not say.

**`mem::swap`, `mem::replace`, `mem::take`, `Option::take` and `Option::replace`** move a value out from behind a reference. rustc
does not allow this, so the standard library has to get around its checks. Here these functions are written in the core
language ([Safety/Library.lean](Safety/Library.lean)). `library_safe` says the same as `rustc_safe` for programs that also use
them.

**No unsound rule was found.** What did turn up is listed below.

## For which programs

Functions in the form in which rustc's borrow checker sees them (MIR): a graph of simple instructions.

| | |
|---|---|
| Functions | any number, with parameters, a result, lifetime parameters and bounds (`'b: 'a`); recursion of any kind |
| Types | `i32`, `Box<T>`, `&'a T`, `&'a mut T`, structs, tuples and enums, nested as you like, also types that contain themselves or each other (lists, trees); structs and enums may have lifetime parameters |
| Instructions | assignment, `drop`, call, begin and end of a variable's storage, jump, branch on a number to any number of places, a test whether a place that belongs to a variable has a value (a drop flag), return, end after a panic; a call says where the function goes on if there is a panic in the one that it calls |
| Right-hand sides | copy, move, a new struct or enum, `&p`, `&mut p`, `Box::new`, arithmetic and comparisons (with results that are not known in advance), which variant an enum has, a number that is not known in advance |
| Places | a variable, and from there any number of steps: `*`, a field, or what an enum holds in one of its variants |

Loops and branches may be of any kind. Structs and enums can be moved, borrowed and dropped as a whole or in parts.

In Lean a struct has two fields and an enum two variants with one value each. More of them are nested: `(a, b, c)` is
`(a, (b, c))`, and an enum with the variants `A`, `B` and `C` is either `A` or one of the two others. Names of types do
not matter for borrow checking, so `struct S<'a> { x: &'a i32, y: Box<i32> }` is just the pair of its fields. Numbers
stand for all types without pointers.

**Types that contain themselves** do have a kind of name: `Ty.recur defs i` is number `i` of the definitions `defs`, and
within them `Ty.var j` stands for number `j`. A step to a field or into a variant looks into the definition. A type has to
contain itself with the same lifetimes: `struct S<'a, 'b>(…, Option<&'a S<'b, 'a>>)` cannot be written.

**Black boxes.** The table is about programs that run. A function can be checked before it is known what its type parameters
stand for: a black box (`Ty.named`) has only a name, and a list of lifetimes, each with a mark if it may be behind a
`&mut`. In a program that runs there is another type in place of each black box, and a function in place of each
signature. [Safety/Generic.lean](Safety/Generic.lean) says what such an instance is. `T: 'a` is a relation between
lifetimes like any other, with one lifetime for everything that is in `T`.

**Panics** are covered as in Rust. The function in which a panic begins goes on with the part of its code that cleans
up. Then the panic goes on in the function that called it, which also cleans up, and so on, until `main` ends or a call
says that the program is aborted. The variable for the result of the call has no value then. `catch_unwind`, which stops
a panic, is not in the language.

**Drops.** The instruction `drop` frees the boxes in a value and does nothing else. If a type has an implementation of
`Drop`, its drops are written out, as rustc does it after borrow checking: a test if there is a value, `r = &mut x`, a
call of `Drop::drop` with `r`, and then the parts of `x` one after the other, each with its own test. So the code that
runs is ordinary code of the language, and the theorem covers it, also if it panics. For a type that contains itself, a
function drops the parts of the value and calls itself, as the one that rustc writes. The caller only sees its
signature.

**Two-phase borrows** (`v.push(v.len())`) are not in the language, but what they do is: such a borrow counts as made
where it is first used.

**Moving a value out from behind a reference.** After `x = *r` there would be no value behind `r`, so rustc does not allow it
(E0507). The core language does if the next instruction puts a new value there: `x = move *r; *r = move v`. This is what
`mem::replace` does. Nothing can happen between the two instructions, not even a panic, so nobody sees the empty place. It is
enough to write `mem::swap`, `mem::take`, `Option::take` and `Option::replace`, too, for every type `T`.

**Not covered**: arrays of anything but plain data (they are black boxes), function pointers and trait objects as something
that can be called, changing a value behind a `&` (`Cell`), values with several owners (`Rc`), statics, threads and
`unsafe`. All functions that a program calls have to be in the core language, too, except `Box::new`. Almost every real
program calls some function that is not (`Vec` is built from `unsafe` code), so this is not a statement about whole real
programs.

**Why not `Cell` and `Rc`?** Nothing is wrong with them, but they are made to get around the two rules on which the proof
rests. The first one is that nothing changes behind a `&`. A cell can be changed through each of the references to it. None of
them was borrowed from another, so there is no loan that Polonius could look at. The second one is that each value has one
owner. An `Rc` has several, and a counter decides at run time who frees it. With a cell inside, it can even contain itself.
`mem::swap` keeps to both rules, and only leaves a place empty for a moment.

## What is assumed

1. **The definitions say what they should.** To trust the theorem, read these, not the proofs:
   [Safety/Lang.lean](Safety/Lang.lean) (the language and what running a program does, 700 lines),
   [Safety/Facts.lean](Safety/Facts.lean) (the facts, 400 lines), the rules in `VP/Spec.lean` and `VP/Alpha.lean` of
   `verified-polonius`, and the statements in [Safety/Main.lean](Safety/Main.lean). For `rustc_safe` it is less: the
   language, and what an instance is ([Safety/Generic.lean](Safety/Generic.lean), 175 lines). Neither the facts nor the
   check have to be trusted there, because the statement only speaks about the program that runs.
2. **`Facts.lean` makes the same facts as rustc.** It was written after the source of rustc 1.101.0. This is tested and
   not proved, see below. For a real function, `rustc_safe` does not need this assumption. A function must have one node
   for each place in rustc's control flow graph, also for jumps, and none for code that cannot be reached: rustc removes
   it first.

   In two points `Facts.lean` asks for less on purpose. The theorem also holds with rustc's rules, which can only lead to
   more errors. (1) For rustc, to use a part of a variable is to use all lifetimes in the type of the variable. The proof
   needs this only if the part is behind a reference, or if a lifetime in the type of the part is not one of the
   signature. Drops need the weaker rule: a part can still have to be dropped when a lifetime in another part has already
   ended. (2) For rustc, `Box::new` is a call like any other, and for each call it requires that the types of the
   parameters make sense: `'b: 'a` if there is a `&'a &'b T`. The proof needs this only for the functions of the program.
3. **Programs are well typed** (`Crate.valid`), as after rustc's type check. This includes some properties of the MIR that
   rustc makes. Without these two the theorem is false, and the examples show why:
   * Something behind a reference is only dropped to put a new value there at once: `*r = b` becomes
     `drop(*r); *r = move b` (`hole` in the examples). It is only moved away for the same reason (`nothingThere`).
   * The variable for the result of a function is never borrowed (`resultBorrowed`).

   A third one is only needed for the proof: `x.0 = &x` is not a single instruction (`circleAtOnce`). rustc always
   borrows into another variable first.
4. **The program was not written as MIR by hand.** In two cases the machine can do something else than `Lang.lean` says,
   and rustc never makes such MIR from Rust code: if a statement stores something in a variable that it also reads, as
   in `x = (1, x.0)`, and if something is dropped twice without a new value in between (see "What turned up"). Both were
   found by the comparison with real runs below, and `scripts/mir-shape.sh` looks for them in real crates.

The rest does not have to be assumed: the use of a variable without a value (the error `uninit`), a look into the wrong
variant of an enum (`variant`), and everything that makes no sense (`invalid`: a wrong kind of value, storage that begins
twice, a function that does not exist, a place marked as unreachable). The rules of Polonius do not exclude the first two.
Two checks do, which were written for this project. [Safety/Gaps.lean](Safety/Gaps.lean) follows for each function which
places may have no value. rustc has a check of its own for this, which is not modeled here.
[Safety/Variants.lean](Safety/Variants.lean) follows in which variants the enums surely are, and which variables surely have
no storage. Nobody has to trust these checks: it is proved that they are enough. `accepted_safe` and the other theorems that
say nothing about these errors hold without them.

The theorem goes in one direction. Programs that are rejected can be harmless.

## Real functions

`scripts/real-crates.sh` takes functions of real crates from rustc 1.101.0, translates each one into the core language
([extract/](extract/)), and checks the condition of `rustc_safe` (`Real.passes`): the translation is well typed, rustc's
facts say at least what those of `Facts.lean` say (`covers` in [Safety/Covers.lean](Safety/Covers.lean)), the verified
checker finds no error in them, no value is missing (`Fn.filled` in [Safety/Gaps.lean](Safety/Gaps.lean)), and the
variants of enums are certain wherever it matters (`Fn.tested` in [Safety/Variants.lean](Safety/Variants.lean)).

Of the crates in one `~/.cargo/registry`, 273 need no other crate, and 220 of these compile alone. One of them
(`xkeysym`) is not counted: it has a function with 23,180 nodes, for which the check takes too long. The functions of
the other 219:

| | functions |
|---|---|
| all | 63,813 |
| pass | 53,280 (83 %) |
| pass all but the last check | 78 |
| not translated, with `unsafe` (its own, a call of an unsafe function, or a raw pointer that is followed) | 10,439 |
| not translated for another reason: `async` (5), a union or inline assembly (9), something else (2) | 16 |

So all functions that can be translated pass, except for 78. In these, rustc marks a place as unreachable, and the check
does not see why. 59 of them belong to types without values (`enum BigEndian {}`), where a `match` has no cases at all.
The core language has no such types, so they count as numbers. In the other 19 several tests in a row leave no case
open: for numbers, for truth values, or for an enum that was looked at before. Nothing is wrong with these functions,
but `rustc_safe` says nothing about programs with them.

14,880 of those that pass contain a borrow, 38,865 a call, and 2,588 are closures. At every call that can panic, rustc has
a node for what happens then, and the check includes it.

**What is a black box**: type parameters, associated types and `impl Trait`, trait objects, types of libraries with a
private field (`Vec`, `String`, `HashMap`, iterators, `Rc`, `RefCell`), types that contain themselves with other
lifetimes or types, types with more than 10,000 parts, unions and cells with references in them, arrays and slices of
anything but plain data. All other types are written out, also those of libraries (`Option`, `Range`). A closure is a
struct with the captured variables, and its code is a function of its own. If the result of a function is an `impl
Trait`, then the function itself sees the type behind it, and only its callers see a black box.

What `rustc_safe` says for such a function: *whatever* takes the place of its black boxes and of the functions that it
calls, a program made of it is safe, if everything in it is in the core language, passed the check, and has the
signatures with which its callers were checked. For `Vec` this means that the function is fine with every implementation
of `Vec` in the core language. It says nothing about the real `Vec`, which has `unsafe` code.

**Your own project.** `scripts/check-project.sh FOLDER` does all this for a cargo project. It compiles the project with
`vp-rustc`, and lists for each crate the functions that do not pass, with the reason, and those that pass although today's
borrow checker rejects them. Types of other crates of the same project are written out, too. Like every `cargo check`, this
runs the build scripts and procedural macros of the project and of its libraries. [Testing/project/](Testing/project/) is
a small example, in which 16 of 20 functions pass. In two Rust programs that belong to `verified-polonius`, 327 of 331
(`harness`) and 797 of 802 functions pass (`factgen`).

What this does not say, and what has to be trusted:

* **Some library types do what nothing in the core language can do.** Cells and locks (`Cell`, `RefCell`, `Mutex`) change a
  value behind a `&`. `Rc` and `Arc` give a value several owners. In a program of the theorem, other functions with the
  same signatures take their place, and these cannot do it. About 570 of the functions that pass use something like this
  (1.1 %).
* **`mem::swap` and the four others were written by hand** for `library_safe`, since the real ones have `unsafe` code or are
  built into the compiler. That both do the same is tested, see `link.sh` and `native.sh` below. 138 of the functions
  that pass call one of them.
* **The translation is not proved, and the check does not notice if it leaves something out.** On purpose it leaves out what
  does nothing at run time, such as rustc's false edges and `FakeRead`.
* **Operations that the language does not have are calls of unknown functions** that get the same operands: constants
  with references, conversions to a slice or a trait object, making an array of things with pointers. The same holds for
  what `vec!` and `format!` do, although there is `unsafe` code behind them. If such a constant is the argument of a
  call, it is left out, as if it were written inside of the called function.
* **Arrays of things with pointers.** An array that is only taken apart by patterns (`let [a, b] = x`) is a tuple. In
  all other cases `a[i]` becomes `*r`, where `r` is the result of an unknown function that gets `&a` or `&mut a` and
  gives `&a[i]` or `&mut a[i]`.
* **The tool writes drops out**, after the source of rustc (`elaborate_drop.rs`), because rustc's facts are from before
  it does that itself. It marks a variable as empty where its value is moved away. To drop a black box, or a type that
  contains itself, is a call of an unknown function that gets the value. In two cases this is not possible, and the
  function counts with a remark. A library type can promise not to use a lifetime when it is dropped (`Vec<&'a T>`
  does), and rustc allows the drop after `'a` has ended (351 functions). And if `*r = v` drops something with such code
  behind a reference, the code is left out (121 functions).
* **Types that contain themselves.** Types that contain each other are always written down in the same order, that of
  their names. If the same struct occurs twice among them, with different type parameters, this order can be another one
  in an instance. Then the theorem says nothing about a call between the two. None of the 8 groups of such types in the
  crates above is like that.
* **Closures.** If a closure needs a relation between two lifetimes that only the function around it knows, then rustc
  leaves it to that function to prove it. Here the closure declares the relation (425 functions, with a remark), and the
  theorem asks for it wherever the closure is called.
* **Two-phase borrows.** If something reads the variable between such a borrow and its first use, the borrow is made
  directly before this use. Otherwise it is an ordinary `&mut` borrow.
* **Where panics can come from.** Calls, and checks as for `a + b` or `a[i]`, can panic, and so can drops that run code.
  The calls that stand for other operations end the program if they panic.
* Raw pointers, function pointers, and arrays and cells of plain data count as numbers.

**Changes to rustc's facts.** The tool adds relations at calls (`'static: 'a` for every lifetime of the call, and `T:
'a` where the called function needs it), so that they can be compared with the declarations of the called function. It
adds the facts for the instructions that it puts in: drops, late borrows, elements of arrays. Where a function returns
an `impl Trait`, it adds how the lifetimes of the value and of the result are related, which rustc does not write down.
It leaves out the lifetime that stands for the body of the function, the borrows that rustc makes only to check the
guards of a `match`, the allocation in `vec!`, and accesses at places where nothing happens any more. None of this has
to be trusted: the theorem holds for any facts that cover those of `Facts.lean` and have no error.

**Programs with calls.** Passing functions alone are not enough for a call between two real functions: the signature that the
check uses also has to have the relations which rustc always has in the called function (`'static: 'a`). This is a condition
of its own (`Filling.fits`), and there is a test with a whole program that meets it, see `link.sh` below.

## How the definitions were tested

* **Against rustc.** `scripts/against-rustc.sh` makes random programs and gives them to the compilers as hand-written
  MIR, with tuples and generic enums, or with a named type for every struct and enum that has one lifetime parameter.
  Most of them have two or three functions with random signatures, and calls that can panic. Then it compares for each
  function: the control flow graph and all facts; which loans are live at which point and which errors there are, by the
  official rules; and the errors that `vp-rustc` and `rustc -Zpolonius=next` (both 1.101.0) print, with the loan and the
  access, or that a relation is not declared. Of 19,948 functions in 10,000 programs, 19,642 are the same and none
  is different. For the other 306, rustc crashed before it wrote the facts, because of the unusual MIR. The
  printed errors were compared for 19,290 functions with `vp-rustc`, and for 16,066 with `next` (see the last point
  under "What turned up"). In the two points in which `Facts.lean` asks for less ("What is assumed"), this compares
  rustc's rules.
* **On a real machine.** Does the machine do what `Lang.lean` says? `scripts/native.sh` makes random programs that pass
  all checks, writes them as MIR, and compiles them with `vp-rustc`, once without and once with optimizations. Then it
  runs them. They print which way they take, every value that they store, with everything that it owns and with the
  places where references lead to, and when a box is freed. The model says in advance what this has to be. Freed memory
  is overwritten and not used again, so if a program read it, it would print something else. In 4,000 programs with four
  runs each there is no difference, and none in 8,000 others. In 1,406 of the 16,000 runs a function is called, in 4,535
  memory is freed, 410 end with a panic, and in 4,176 a value is moved out from behind a reference. In 2,226 of these
  the program calls the real `mem::replace`. (Runs that do not end are stopped after 150 instructions.) So this also
  tests what rustc does after borrow checking: drops, panics, and the machine code.
* **With whole programs.** `scripts/link.sh` takes Rust programs with generic functions, code of `Drop` implementations
  and a library whose types are black boxes for them ([Testing/link/](Testing/link/)). Each function is checked once.
  Then the test finds all instances that the program needs, as a compiler does: 128 functions, made from 79, in the
  first program, 12 in the second, and 7 in the third. All conditions of `library_safe` are met, so there are real
  programs that the theorem speaks about, and these run to their end in the model, in 66 to 5,669 steps. The first one
  builds lists and trees, also of values with destructors, changes them, and checks that each destructor ran once. It
  uses `mem::swap`, `mem::replace`, `mem::take`, `Option::take` and `Option::replace`, for example to turn a list around.
  All three panic, the second one also while it drops something, the third inside of `mem::take`, and up to four
  functions that wait clean up. The programs check each value that they get, and hang if it is not the expected one.
  They do not hang, neither in the model nor compiled with `vp-rustc`. (Closures and arrays do not occur in them.)
* **By running programs.** `scripts/fuzz.sh` makes random programs, asks the verified checker, and runs them with
  several inputs. Of 80,000 programs it accepts 44,390 (11,849 of them with calls, 3,133 with types that contain
  themselves, 2,458 that move a value out from behind a reference, 66 only because a part of a variable is used without
  the rest), and none of these uses a dangling reference. Of those that it rejects, 5,205 really do. 25,650 of the
  accepted programs also pass the two other checks. In their 51,300 runs nothing goes wrong at all, although 10,456 of
  them look into an enum. Of the other accepted programs, some look into a wrong variant (3,785 runs), use a missing
  value (1,967), or do something else that makes no sense (1,725). Hardly any random program would pass the two other
  checks as it is. So in three of four programs, the test first replaces by a jump each instruction that one of them
  does not allow. (Before these checks were there, 160,000 other programs had the same result.)
* **The tests can fail.** There are 11 mistakes that can be put into the model, and the comparison with real runs notices
  each of them. There are 35 wrong versions of the facts. The comparison with rustc notices 31 of them. The
  others cannot be noticed there: number 30 is about the test for drop flags, which is not in MIR before borrow
  checking, 31 and 32 are about the weaker rule for parts, and 35 allows to move a value out from behind a reference
  without a new one, which rustc never does. For 32 versions there are accepted programs that go wrong. Random runs find
  one for 31 of them, with a few hundred thousand programs each at most. For the last one there is one among the
  examples: where the variables of a function live on after a panic (`stashedBeforePanic`). One version only rejects too
  much. The two others overlook that a type contains itself behind a `&mut`, so that its lifetimes cannot be made
  shorter. No program is known that goes wrong because of this: in `T<'a>`, a `&'a mut T<'a>` leads to something that has
  its own loan in its type, and so nobody else can use it any more.

  There are also 21 wrong versions of the check for missing values ([Testing/Gaps.lean](Testing/Gaps.lean)), and 23 of
  the one for the variants of enums ([Testing/Variants.lean](Testing/Variants.lean)). For each of them there is a
  program that passes and then goes wrong. Random runs find one for 20 of the 21 and for all 23. The examples have one
  for the last one (number 105).
* **Examples**: [Testing/Examples.lean](Testing/Examples.lean) has small programs with their Rust code, among them those
  on which the rule sets differ, and the one for which Polonius was made (`findOrSet`): today's borrow checker rejects
  it, and the theorem says that it is safe. `scripts/examples.sh` checks the Rust code with `vp-rustc`,
  `-Zpolonius=next` and today's rustc.
* **The shape of MIR.** Besides the properties under "What is assumed", Lean takes it for granted that the result of a
  call goes to a whole variable, and that neither the parameters nor the result have storage instructions.
  `scripts/mir-shape.sh` looks whether all this is so for real crates: 85,783 functions of 273 crates, with 892,169
  assignments, 195,276 calls, 183,380 borrows, 101,868 drops and 1,507,289 storage instructions, without any exception.
  First it makes sure that it finds the 11 functions with unusual MIR in [Testing/unusual.rs](Testing/unusual.rs).

The theorem does not only exclude the use of freed memory. In `drop(b); **r = 2`, where `r` points to `b`, the run stops one
step earlier, at the empty `b`. This is an error, too (`gone`), and the theorem excludes it.

## What turned up on the way

None of this is a danger for Rust programs.

* **Hand-written MIR can go wrong.** A function that borrows from its own result, as in
  `result = (b, r); result.1 = &*result.0; return`, is accepted by both rule sets and by both compilers
  ([Testing/hand_written.rs](Testing/hand_written.rs)). But the caller sees two independent parts: it may drop the first and
  then read through the second. rustc never makes such MIR from Rust code, and writing it by hand takes an internal
  feature (`custom_mir`).
* **`-Zpolonius=next` rejects some functions only because parameters have their own lifetimes.** Example (`storeLast`):

  ```rust
  fn store_last<'a>(a: &'a mut &'a mut i32, slot: &'a mut &'a mut i32) {
      loop { let p = &mut **a;  if c() { *slot = p; return; }  *p = 1; }
  }
  ```

  Its rules move a loan backwards along a lifetime behind `&mut`, but never along one of the signature. In rustc the type
  of `slot` has a lifetime of its own, which is equal to `'a` everywhere, and along this one the loan gets back into the
  loop. With `'a` itself in the type there would be no error. The official rules accept both, and so does `vp-rustc`.
  `split_safe` covers this difference: with own lifetimes there can only be more errors, not fewer.
* **`-Zpolonius=next` prints a few more errors than `Alpha.lean`.** An assignment to `x` ends the loans of what was in
  `x`. `Alpha.lean` takes this from the facts. `-Zpolonius=next` has other code for it (`dataflow.rs`, `Borrows`), which
  overlooks two cases: where a call stores its result, and `x = &**y`, if the borrow is behind a shared reference. But
  the assignment itself is already an error for such a loan, so this only adds messages after an error. In all programs
  of the comparison either both accept or both do not.
* **`x = f(move x)` in hand-written MIR.** If a statement uses and assigns the same variable, then `-Zpolonius=next` and
  today's borrow checker overlook the use (`compute_use_live_points_for` in `liveness/trace.rs`). So they accept
  programs that write to freed memory: `r = &mut b; r = move r; drop(b); **r = 1` both of them, and with `r = f(move r)`
  or `r = &mut *r` in the middle only `next` ([Testing/hand_written.rs](Testing/hand_written.rs)). The facts have this
  use, so `vp-rustc` rejects all three, and the theorem holds for them. From Rust code rustc never makes such a
  statement, it takes a temporary variable: `scripts/mir-shape.sh` looks for them, too. The comparison with `next`
  leaves out functions with such a statement.
* **A second drop in hand-written MIR.** rustc has a flag for a variable that may have been moved away, so that the program
  knows at run time whether there is something to drop. But a drop does not clear this flag (`complete_drop` in
  `elaborate_drop.rs`). If a variable is dropped in a loop and gets no new value, its box is freed twice
  (`dropped_twice` in [Testing/hand_written.rs](Testing/hand_written.rs), accepted by all three compilers). In the model
  the second drop does nothing. In MIR that rustc makes from Rust code, the storage of the variable ends after the drop,
  and this clears the flag.

## How the proof works

It follows the paper of Wu, Wang and Chen (arXiv 2611.06319) in its main idea: two places at the same memory are
ordered, because one was borrowed from the other. It differs in two ways. The rules are those of Polonius and not the
paper's algorithm. And the semantics has no borrow sets or other bookkeeping: it is plain memory, so there is less to
believe. One invariant (`Inv` in [Safety/Invariant.lean](Safety/Invariant.lean)) connects memory with the rules at every
step:

* if two places that can still be used are at the same address, and one of them may change it, then one of them goes
  through a reference that was borrowed from the other, and *both* rule sets know that the lifetime of this reference
  contains the loan;
* so whoever moves, drops or overwrites something under the other's feet invalidates a live loan, and that is an
  error that both have in common;
* hence whatever can still be used is there, and if it lies behind a reference, it has a value. (The only exception is a
  place whose value was dropped or moved away, if the next instruction puts a new one there.)

What makes this work for two rule sets at once: they keep different things in mind. The official rules remember
that a lifetime got all loans of another one. The rules of `next` forget this at the next step, except for lifetimes
behind `&mut`. The proof shows that these are the only ones for which it matters.

**Calls.** The borrow checker looks at one function at a time, but the invariant has to hold for the places of all
functions that have begun and not ended. So the proof puts together what is known about each of them. A function that waits
is at its call. Each lifetime parameter of the next function stands for a lifetime of the one that waits, and a loan gets
from one function to another on a path through such pairs (`Flow` in [Safety/Levels.lean](Safety/Levels.lean)). Two points
make it work:

* A path enters or leaves a function only through a lifetime of its signature. The rules treat these as live everywhere,
  so no step inside of a function breaks such a path (`Flow.push`).
* When a function ends, what is known about it goes away. A path that went through it entered at one lifetime of the
  signature and left at another. This relation is declared, that is the second condition of the theorem, and the caller had
  to respect it at the call. So the caller knows it, too (`Flow.cut`).

The call itself and the return are taken apart into assignments and storage instructions, for which the proof for single
functions already works.

**Parts without the rest.** What can still be used? A place, if its variable is live, which means that all lifetimes in
the type of the variable are. But also a part that belongs to the variable and has only lifetimes of the signature in
its type (`Place.plain`): these are live everywhere, so no loan in them is forgotten. The invariant speaks about both
kinds of places (`Known` in [Safety/Invariant.lean](Safety/Invariant.lean)).

**Panics.** The end of a function after a panic is a return without a result. rustc ends all loans of variables there,
too, so what the function has stored elsewhere cannot lead to its variables. The variable that waits for the result
loses its value. For the rules this is the same as the end of its storage (`forget` in
[Safety/Step.lean](Safety/Step.lean)).

**Missing values.** The check gives for each node a list of places that may have no value. That the list is right is a
second invariant (`Filled` in [Safety/Filled.lean](Safety/Filled.lean)): each empty place that belongs to a variable is
in the list. The first invariant is needed for this, too. It says that no other place that belongs to a variable is at
the address that an instruction changes, and that a value behind a reference is always complete. A function that waits
has a list of its own, which stays as it is, because the function that runs cannot reach the variables of the other one,
except through references.

**The variants of enums.** After `t = discriminant(x)` and a `switch` on `t` the program knows in which variant `x` is. The
check remembers this until `x` gets a new value or is borrowed with `&mut`. Why does nobody else change `x` in the
meantime, for example through a reference? This is one more part of the first invariant (`Sure.Right` and `Der.kind`):
nothing that can still be used and may change `x` was borrowed from it. Reading the variant makes sure of this, because
the rules forbid to read `x` while there is such a borrow. Then `step_sure` in
[Safety/Progress.lean](Safety/Progress.lean) goes through all instructions once more: whatever is left that could go wrong
is excluded by the types.

**Black boxes.** An instance has the lifetimes of the function, and new ones that come in with the types. For the loans, a
new lifetime behaves like `'static`: nothing flows into it from the function, because rustc has no relation `'a: T`. So an
error in the instance would be one in the function. A new lifetime can only flow into one of the function where it needs
`T: 'a`. This is declared, so the instance has it, too (`Fills` in [Safety/Instance.lean](Safety/Instance.lean)).

| File in `Safety/` | |
|---|---|
| `Types`, `System`, `Memory` | lemmas about types and paths in memory; what the proof needs to know from the rules |
| `Invariant` | the invariant, `through`, and why instructions that only remove pointers keep it |
| `Source`, `Assign` | the hard case: an assignment makes new paths |
| `Effects`, `Eval`, `Step` | what operands, drops and right-hand sides do; every instruction keeps the invariant |
| `Gaps`, `Filled`, `Missing` | the check for missing values, and why it is enough |
| `Variants`, `Found`, `Progress` | the check for the variants of enums, and why it is enough |
| `Rules` | what the rules say about one function of a program |
| `Split` | own lifetimes for parameters, as in rustc: they only add errors |
| `Covers` | facts that say more: if they have no error, the others have none |
| `Instance` | a function that was checked with black boxes: if it has no error, no instance of it has one |
| `Names`, `Levels`, `Calls` | the functions that have begun, put together; calls and returns as single instructions |
| `Join`, `Simulate`, `Run`, `Main` | the running program does the same as these instructions; the theorem |
| `Library` | `mem::swap` and the others, and the theorem for programs that use them |

## Commands

```bash
scripts/audit.sh          # checks the whole proof from nothing (about a minute); needs only Lean
lake build                # all test programs. The scripts below also build what they need
scripts/examples.sh       # the examples with the real compilers
scripts/against-rustc.sh  # 10,000 random programs against the compilers (a few minutes)
scripts/native.sh         # runs 4,000 random programs on this machine and in the model (about a minute)
scripts/fuzz.sh           # runs 80,000 random programs (about a minute)
scripts/mir-shape.sh CRATE_FOLDER...   # the shape of MIR in these crates
scripts/link.sh           # a whole program with a library: finds all instances, checks the conditions of rustc_safe
scripts/real-crates.sh RESULTS CRATE_FOLDER...   # the check of rustc_safe for all functions of these crates
scripts/crates.sh         # the crates that were counted: those in ~/.cargo/registry that need no other crate
scripts/check-project.sh FOLDER   # which functions of your own cargo project pass; on Guix: guix shell gcc-toolchain rust:cargo -- ...
```

All but the audit and `fuzz.sh` need the compilers that `../verified-polonius/rustc/build.sh` makes. Lean is taken from
`../verified-polonius-build/lean-4.29.0-linux` if it was unpacked there, from `LEAN_BIN` if that is set, and otherwise from
`PATH`. `deps/vp` has links to `../verified-polonius/lean`, which is only read; what Lean builds from it stays here. What the
tests printed is in [results/safety-proof/](../results/README.md).

## What is missing

The proof began with single functions and grew step by step: calls, structs and enums, real functions, black boxes for type
parameters and types of libraries, panics that go on in the calling functions, code of `Drop` implementations, closures,
two-phase borrows, types that contain themselves, the checks for missing values and for the variants of enums, and moving
values out from behind a reference, as in `mem::swap`. Now no error is left that a run could end with. Without `unsafe`,
94 functions of the 53,374 are left: 16 that cannot be translated, and 78 where the last check does not succeed. `Cell` and
`Rc` need a proof in which a value can change behind a `&` and can have several owners. For `unsafe` code, as in `Vec`, one
would have to prove for each library that it behaves like code in the core language. That is a different kind of proof
(RustBelt does this, also for `Cell` and `Rc`).

[NOTES.md](NOTES.md) has the design in more detail, in the order in which it grew, and ideas for what is missing.
