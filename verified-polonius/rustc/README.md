# vp-rustc

rustc 1.101.0 with the verified checker inside. It accepts every correct program that `-Zpolonius=legacy` or
`-Zpolonius=next` accepts in rustc's tests for Polonius, and borrow checking takes less time than in rustc itself.

```bash
rustc/build.sh
```

downloads three parts of the official release (240 MB), builds for about a minute and prints the path
of `vp-rustc`. Use it in place of `rustc`:

```bash
RUSTC=/path/to/toolchain/bin/vp-rustc CARGO_TARGET_DIR=target/vp cargo check
```

It needs x86-64 Linux with glibc, Lean 4.29.0, `curl`, `patch` and a C compiler
([docs/usage.md](../../docs/usage.md) has the details). Everything goes into `$VP_SCRATCH`; `scripts/env.sh` says where that
is. Nothing else changes.

## How it works

`vp-rustc` loads the official compiler as it was released and replaces one step, the query `mir_borrowck`. That
step comes from a copy of rustc's crate `rustc_borrowck` with a [patch](1.101.0/borrowck.patch) and the new files in
[src/](src). Every message still comes from rustc's own code.

rustc can already check borrows with Polonius: `-Zpolonius=legacy` writes down facts about each function, calls
the official engine, and turns the errors it finds into messages. `vp-rustc` does that only if it has to:

1. rustc's type check finds the constraints between lifetimes, and where each lifetime matters. That is what the
   default borrow checker does, too.
2. [quick.rs](src/region_infer/quick.rs) describes the function and this result in an *outline*, and the proved quick
   check verifies it (see [DESIGN.md](../docs/DESIGN.md)). For nearly every correct function that is the end: it has no
   errors. For a closure the answer can depend on relations between lifetimes that only the function around it can
   prove. rustc then checks these conditions there, as it always does.
3. Otherwise there are *suspects*, and the quick check has proved that everything else is fine. An excerpt of the
   function is probably enough to show the error ([excerpt.rs](src/polonius/legacy/excerpt.rs)): facts are written down
   about a few statements, and the proved exact checker takes the place of the engine ([verified.rs](src/verified.rs)).
   If it does not find everything there that is suspected, it gets facts about all that the loans of the rest can get to
   ([part.rs](src/polonius/legacy/part.rs)). Constraints that hold everywhere in a function are passed as one pair. The
   official engine needs a row for each point.
4. An illegal access is only reported if the rules of the official engine and those of `-Zpolonius=next` forbid it.
5. The conditions from step 2 can be stricter than those of Polonius. So if there is an error anywhere in a function
   or its closures, and one of them has such conditions, nothing is reported yet. Everything is checked a second time,
   now with step 3 for each closure that has conditions ([root_cx.rs](1.101.0/borrowck.patch), `do_mir_borrowck`).

With `POLONIUS_ALGORITHM=Hybrid` in the environment, the same compiler calls the official engine for every
function. So the two can be compared. Then all facts are written out, and also with `-Znll-facts` and for tools that
ask rustc for them.

## What else is faster

The rest of the borrow checker is rustc's own code, and it takes much longer than the verified checks. We made it
faster without changing its results. These parts are tested (see "Tests"), not proved.

| | what changed |
|---|---|
| [fast_visit.rs](src/fast_visit.rs) | One walk through the function replaces three data flow analyses and the visit that looks for errors. If Polonius found illegal accesses, rustc's code then visits these statements only, and makes the messages. If the walk sees anything else that might be an error, it gives up, and rustc's code does its work as before. |
| [well_formed.rs](src/type_check/well_formed.rs) | Finds out directly what makes a type well-formed. rustc asks its query system for each type. |
| [scc.rs](src/constraints/scc.rs) | Finds cycles of constraints and computes where each lifetime matters, with less copying. |
| [lazy_move_data.rs](src/lazy_move_data.rs) | Lists all moves only if somebody asks for them. |
| facts (in the patch) | Leaves out what rustc never looks at: all rows about moves, which rustc checks itself, and conflicts that it ignores, for example those for a warning that is switched off. For the outline, all accesses are sorted by variable first. So a borrow is compared only with accesses to the same variable, and only where the borrow matters. |
| `region_context.rs` (in the patch) | A closure can need hundreds of its creator's lifetimes to be equal. The creator gets these conditions for one lifetime of each such group, as with the default borrow checker, not for every pair. What is needed to explain them is searched once per lifetime. |
| `trace.rs` (in the patch) | Finds block by block where a variable will still be dropped. rustc does that statement by statement, for every variable. |
| type check | Does not intern or prove what is clear from the type itself, such as `u32: Copy`, and does not look into the numbers of a table. |
| `nll.rs` (in the patch) | Asks for the environment variable `POLONIUS_ALGORITHM` once. If rustc noted for its incremental compilation that the result depends on it, it would check one function again whenever it is called. |
| start ([main.rs](main.rs), [dladdr.rs](dladdr.rs), [realpath.rs](realpath.rs)) | The program looks for a function of rustc's library when it first calls it, not for 1,200 of them before it does anything. rustc asks for the real path of every library that it may load, 42 for an empty crate, and the C library then looks at each folder on the way again; this one remembers the last folder. To find its own files, rustc asks the C library where it is loaded, and that also searches for a name among 23,000; this answer leaves the name out. Lean's runtime starts only if a function needs the exact checker, and Lean's own library is never set up, because nothing needs it. The program always has the same address in memory, which saves 9,000 relocations. And where no code was generated, it ends without the destructors of LLVM. |

## The facts

The proof starts from the facts. rustc prepares them, and no theorem covers that: one fact too few, and an
error goes unnoticed. With `-Zpolonius=legacy`, rustc makes mistakes in both directions, whatever the engine.
`vp-rustc` repairs those that we know. The outline of the quick check is made from the same data, so the repairs
hold for it, too.

**Errors went unnoticed.** Because of any of them except the sixth, a program without `unsafe` could read memory
that is no longer valid.

1. *`impl Trait`.* Such a type may rely on what the arguments of its function say: with `&'a &'b ()`, that `'b`
   outlives `'a`. rustc checks that at the call and nowhere else
   ([#167852](https://github.com/rust-lang/rust/pull/167852), not merged yet). It does check the function's `where`
   clauses everywhere.
2. *`T: 'x` with several possible reasons*, for example `T = impl Trait + 'a + 'b`. rustc only checks in the end
   whether one of them holds ([#163417](https://github.com/rust-lang/rust/pull/163417)).
3. *Destructors.* What a destructor may use was not written down for a variable whose borrows also go to the
   caller.
4. *`for<'x>`.* What has to outlive every `'x` has to be `'static`
   ([#161471](https://github.com/rust-lang/rust/issues/161471)).
5. *Assignments.* Assigning to `pair.1` also ended the borrow of `pair.0` that holds a `match` together
   ([#160599](https://github.com/rust-lang/rust/issues/160599)).
6. The experimental `reborrow` mixed up the lifetimes of the fields of a type.
7. *The type behind `impl Trait`.* A function that returns `impl Display + use<'a>` could return a borrow of its
   own variable ([#160669](https://github.com/rust-lang/rust/issues/160669)). That type may have lifetimes that no
   variable has, and the facts know only through variables where a lifetime matters. `-Zpolonius=next` has a repair
   for this, but it gives up in functions that use a `for<'x>` type before, for example to sort with a closure
   ([#164420](https://github.com/rust-lang/rust/issues/164420)). Here the facts have every type that an `impl Trait`
   stands for ([opaque.rs](tests/opaque.rs)).

**Correct programs were rejected, or rustc crashed.**

8. *`impl Trait` kept too many borrows alive.* The type of such a value mentions the lifetimes of all arguments
   of the function that returned it, although the value cannot borrow from all of them. Correct code in the
   crates `hashbrown` 0.17.2 and `ariadne` 0.6.0 is rejected for that reason. [live.rs](src/live.rs) finds the
   lifetimes that the value cannot contain.
9. *Crashes:* on two statements that have no effect on borrows, for example in `libc`; on a first estimate for
   closures, for which there is no answer from the engine yet; and on explaining an error that rustc's own
   analysis does not see ([#167629](https://github.com/rust-lang/rust/issues/167629)).

**A warning was lost.**

10. *`tail_expr_drop_order`* warns about code that is an error in the 2024 edition, because there a temporary value
    is destroyed earlier. With `-Zpolonius=legacy` it never appears. `vp-rustc` finds it in the same way as the released
    rustc, without Polonius.

**The end of a function was left to the default borrow checker.**

11. When a function ends, its parameters and variables go away, so nothing may need a borrow of them any more. It is the
    same at a `yield`, unless the coroutine can no longer be moved. With `-Zpolonius=legacy`, rustc asks its default
    borrow checker at these places, not Polonius. This function is rejected then, although nothing borrows `x` any more
    when it ends:

    ```rust
    fn parameter<'a>(r: &'a i32, x: i32) -> &'a i32 {
        let mut p = &x;
        assert!(*p > 0);
        p = r;
        p
    }
    ```

    In `vp-rustc` the verified checker decides here, too. That also repairs an error in the other direction: the default
    borrow checker misses a few wrong programs at a `yield`. rustc had never used the facts about these places, so nobody
    had noticed that some were missing. The patch adds them: a function can also end with
    `become`; a borrow of a `#[thread_local]` variable must not outlast the function; and a coroutine can be dropped at
    a `yield` instead of going on. Without these, wrong programs would be accepted ([ends.rs](tests/ends.rs)).

The eighth and the eleventh are the delicate ones, because they make rustc accept more. **Ignoring the same lifetimes as
the default borrow checker would be wrong, and accept programs that use memory after it was freed**
([#161038](https://github.com/rust-lang/rust/issues/161038),
[#164337](https://github.com/rust-lang/rust/issues/164337)). For that one a lifetime is the same everywhere in a
function. Polonius forgets which borrows belong to it while no variable needs it. `-Zpolonius=next` has this mistake in
1.101.0; it is repaired for 1.102. Here a lifetime is ignored only if no bound of the value mentions it, and if rustc cannot
have let the function put it into the value.

The first two have the same cause and one remedy. rustc relies on a relation between lifetimes without writing
it down, so the patch adds what the default borrow checker found out, which is finished before Polonius starts.
All of that holds in its solution, so nothing becomes stricter than the default.

What it adds for `impl Trait` are relations between the lifetimes in the type, and to `'static`. A lifetime of the caller
matters only in two cases: a `where` clause of the caller, true for just that lifetime, is the reason why the function's
condition holds; or the caller's bounds hide the lifetime in a type parameter, as in `T: Iterator<Item = &'v str>`. To add
the relations to all lifetimes of the caller in every case would miss nothing, but it would reject correct code: `async`
functions that return a borrow in one case and go on in the other
([#163659](https://github.com/rust-lang/rust/issues/163659)). [caller.rs](tests/caller.rs) has the wrong programs that a
rule without those two cases accepts.

If a mistake follows only from what the patch adds, rustc has no constraint that explains it. Then the message names
the mistake behind it ([reasons.rs](tests/reasons.rs)).

```bash
python3 -I rustc/test.py /path/to/toolchain/bin/vp-rustc
```

tests all this with small programs in [tests/](tests): 124 errors have to be found, and 51 functions are correct.
It takes any compiler with any flags. No mode of the released one gets all of them right.

## Tuning

The official compiler is optimized for typical programs: the Rust project first builds one that counts how
often each part of its code runs. A part that is compiled anew loses that, so [build.sh](build.sh) uses such
counts of our own, `borrowck.profdata`. They come from 16 crates and what they need
([training/](training/Cargo.toml)). None of these is among the crates that `bench/in-rustc.sh` measures.

[profile.sh](profile.sh) makes the file again, in about a minute. That is needed after changes to the code; rustc
then warns about functions that no longer fit their counts.

## Tests

What the tests printed is in [results/](../../results/README.md).

**Both ways side by side.** `compare.sh crates` builds a compiler that does everything twice, in the fast way and in
rustc's usual one, and stops if the results do not fit together ([compare.rs](compare.rs)). It compiles our largest
collection, 1,289 packages. Then `outlinetest`, whose answer is proved to be exact, compares each outline with the
facts of its function:

* 968,673 functions have an outline. Every single outline describes its function.
* The quick check accepts all of them, in 1.3 s, 15,473 of them under conditions. The exact checker, which needs
  26 s, finds no error in any of these, except that the conditions are missing. The function around each closure gets
  every condition that is needed.
* In every function, the exact checker finds the same errors of some loans in the part that these can get to as in the
  whole function, also if the question is only about some accesses, and in excerpts no other ones. Loans were taken for
  this test also where nothing is suspected.
* When `fast_visit.rs` is satisfied, the usual visit has nothing to report, for every function. That is also so if it
  treats all functions in the way that is meant for those with many moved fields.
* The same is true for wrong programs: for 74,147 functions of rustc's tests, and for 1,417,404 and 1,763,404 of the
  libraries with the two kinds of inserted borrows (see below).

**The 20,000 most used packages.** We took the packages of crates.io with the most downloads, in their newest version,
and compiled the libraries in them, with all that they need and all warnings on, in a sandbox without network. Each was
compiled by the released rustc, by `vp-rustc`, and by the compiler that does everything twice
([many-packages.txt](../../results/many-packages.txt)):

* 18,267 of the packages could be checked. The others have no library, do not fit this system or each other, need a
  program or a library that is not there, or do not even compile with the released rustc. With what they need, that
  makes 127,961 crates. One that is needed with several sets of features or dependencies counts several times: there are
  32,346 different ones.
* `vp-rustc` gives the same answer as the released rustc for every one of them, and prints the same messages.
* All 91,166,680 functions have an outline that describes them. The quick check accepts every one, 1,467,544 of them
  under conditions. The exact checker, asked in addition, finds no error in any of them.
* `vp-rustc` needs 5.7% less work for all libraries together.

**Inserted errors.** `insert-errors.sh crates` adds `let _ = &mut x;` in 843,989 places of 1,224 real libraries. That
is wrong where a borrow of `x` is still needed. `vp-rustc` rejects no line that the released rustc accepts. The other way
round there are 39 of 11,909:

* 35 are further errors in functions that both reject, because a variable is used after it was moved. The
  released rustc then goes on as if it still had its value
  ([#90752](https://github.com/rust-lang/rust/issues/90752)).
* 4 are correct. For example, a borrow is returned on one path, and `x` is used on another.

Counted by function, that is 7 of 6,584. Both reject these 7, but `vp-rustc` only for another mistake.

This speaks for ordinary code only. It finds none of the mistakes above: we know those from the reports of others and from
thinking about which facts are needed.

With `--kind lifetimes`, the same script exchanges lifetimes in function signatures, 27,929 in 781 libraries. The
released rustc rejects 19,713 functions, `vp-rustc` all of these except two, and no other. The two are correct: in
`object`, a variable holds a reference with one lifetime first and with another one later, and in `ratatui-core` a
borrow is only needed in one branch.

**The end of a function.** Number 11 makes rustc accept more, so it was tested on its own:

* `insert-errors.sh crates ends` adds `let _: &'static _ = &x;` in the same 843,989 places. That is wrong if `x` goes
  away at the end of a block or of the function. The released rustc rejects 120,823 functions then, and `vp-rustc`
  exactly the same ones.
* Of the 485,697 lines that the released rustc rejects in these functions, `vp-rustc` does not mention 384. They are
  further errors that one of the two rule sets does not have, or that rustc leaves out because it has already reported
  the same variable at the same place. For example, a collection has to be `'static` at one place, and the borrow gets
  into it only later.
* 6 lines are only rejected by `vp-rustc`. In 4, both find the same mistake and name other lines. In 2, the released rustc
  is wrong: it misses the mistake in `asm!` ([#167629](https://github.com/rust-lang/rust/issues/167629)).
* The facts have to say exactly what rustc's own code looks for at each end of a function and at each `yield`. We
  compared the two once, for every borrow, in all of rustc's tests, in the 1,289 packages, and in the libraries with
  inserted borrows: 6.6 million cases.
* 19,000 random functions, many of them with `yield` or `become`, were compared with a second version of each, in which
  the variables go away at the end of a block. There Polonius has always decided. `vp-rustc` accepts both or rejects
  both, every time.
* `against-rustc.sh` of [safety-proof](../../safety-proof/README.md) compares what `vp-rustc` prints with the rules as they
  are written in Lean: no difference for 19,642 random functions.

**Compared with the released rustc.** `compare-ui.py` compiles rustc's tests with the released rustc in all its
modes and with `vp-rustc`, and compares everything that they print:

* In 22,374 of the 22,401 compilations `vp-rustc` prints the same as with the official engine. Three more are the
  program that it accepts only since it knows the rules of `-Zpolonius=next`, and two are tests for the unfinished
  feature `reborrow`, on which only the engine crashes. There is no other difference. (In 22, the engine does not finish
  in 60 seconds.)
* 60 compilations (20 programs) are accepted by `vp-rustc` and rejected by the released rustc. All 20 are correct,
  and most were written to show what Polonius should accept.
* 11 compilations are the other way round, all of them about `impl Trait` and associated types. Five of the nine
  programs are wrong according to the Rust project, too, whose own repair for 1.102 rejects them. The other four are
  correct (see "Limits").
* The repairs change 85 compilations. On 82 of them `-Zpolonius=legacy` crashes. The other three it accepts, although
  they are wrong, as the released rustc also says. `vp-rustc` crashes only where the released rustc does, too.

With `--lines` it compares the lines that the released rustc and `vp-rustc` reject, so that one error in a
program cannot hide another. In all 22,401 compilations of 1.101.0's tests:

* In 67, only the released rustc rejects some line: in the 60 above, and in 7 that have more errors, which both find.
  We looked at each of these lines; Polonius should accept them.
* In 21 it is the other way round: in the 11 above, and in 10 that have more errors.
* Nothing is missing in the facts. The official engine has a second analysis, which is coarser than the default
  borrow checker, and from the same facts it derives every error that the default reports.

`bench/cargo-check.sh crates` compiles 1,288 packages from crates.io. One more, `redb`, refuses to be built with the
features chosen there, with every compiler.

**Bug reports.** The Rust project's reports about borrow checking, lifetimes and unsoundness (2,635 of them, from 2012
to 2026-12-26) contain 4,310 pieces of code that could be a program. We compiled each one as Rust 2021 and as Rust 2024,
and looked at every program on which the released rustc, `next` and `vp-rustc` disagree:

* 47 are rejected by the released rustc and accepted by `vp-rustc`. All of them are correct. 9 are rejected by `next`,
  too. (One more has a table of 4 GB, for which the released rustc needed longer than we waited.)
* 3 wrong ones are accepted by the released rustc and rejected by `vp-rustc`:
  [#151861](https://github.com/rust-lang/rust/issues/151861), [#163886](https://github.com/rust-lang/rust/issues/163886) and
  [#167629](https://github.com/rust-lang/rust/issues/167629).
* 8 more wrong ones are accepted by `next` and rejected by `vp-rustc`, for example
  [#160979](https://github.com/rust-lang/rust/issues/160979) and
  [#164420](https://github.com/rust-lang/rust/issues/164420).
* 2 correct ones are accepted by the released rustc and rejected by `vp-rustc`:
  [#50029](https://github.com/rust-lang/rust/issues/50029) and
  [#120156](https://github.com/rust-lang/rust/issues/120156). Both depend on a bound `: 'static` (see "Limits").
* 361 programs from reports of unsoundness are accepted by all, also with the official engine. There the mistake is
  outside the rules for borrows, for example in the trait system, and no borrow checker can find it.

## Speed of unusual programs

A sum over many packages hides the few programs that take longer. So `bench/unusual.sh` makes 48 programs that are hard
for a borrow checker: functions with hundreds or thousands of borrows, branches or loops, long chains of references, 60
lifetimes at once. It counts the instructions that the whole compiler needs to check each of them
([unusual-programs.txt](../../results/unusual-programs.txt)):

* **Correct programs take less work than with Rust itself,** all 48 of them: 7% to 99% of it, and half of them at most
  87%. The 7% are for a loop around a `match` with 700 cases that borrow from the same vector.
* **Nearly all wrong ones do, too.** The script puts six kinds of mistakes into the large function of each program, one
  at a time: two mutable borrows at once, a reference to a variable that is gone, two conflicts with a destructor, a
  reference that would have to be valid forever, and a wrong lifetime. These are 262 programs. 260 of them take 7% to
  100% of the work of Rust, and half of them at most 90%.
* **Two take more,** 110% and 114%: a function where 2,000 references in a row would have to be valid forever, and an
  `async fn` with 400 calls and a wrong lifetime. There rustc needs many of its constraints to explain the error, and
  the outline and the checks come on top.
* **Hundreds of errors in one function can take more.** `bench/errors.sh` puts a mistake into every second place of real
  libraries where that is possible ([speed-errors.txt](../../results/speed-errors.txt)). If these are borrows that
  conflict with others, `vp-rustc` needs 3% less work than Rust for all 1,224 libraries together. If they are references
  that would have to be valid forever, it needs 29% more. Half of the libraries take at most 8% more then, and the worst
  one, `icu_collator`, 4.2 times as much. The exact checker confirms nearly all of these errors in small excerpts. But
  for a few suspects it needs a large part of a function, mostly because they turn out to be allowed.
* In ordinary code an error costs nothing extra. We inserted one into each of 30 libraries, and `vp-rustc` needs less work
  for every one of them, 93% in total.
* **A few libraries without any mistake take more,** 19 of the 104,267 libraries among the 20,000 most used
  packages and what they need. Two versions of `sqlformat` take 20% more, and the others at most 3%. In `sqlformat`, one
  function has 67,291 lifetimes, and we have to find out which of those in its `impl Fn` types outlive each other. In
  others, a closure needs something from the function around it which this function cannot promise in the same words, so
  both are checked twice (see "How it works").

## Limits

* It cannot do better than rustc's own code around it. Some mistakes are in every mode (see "Bug reports"), for example
  [#164163](https://github.com/rust-lang/rust/issues/164163) and
  [#164250](https://github.com/rust-lang/rust/issues/164250), and `vp-rustc` has them too.
* An error is only reported if both rule sets see it. So a mistake in the rules of `-Zpolonius=next`, which is not
  finished, can make `vp-rustc` accept a wrong program.
* It rejects a few correct programs that the default borrow checker or `-Zpolonius=next` accepts: when only a
  `where` clause like `T::Item<'a>: 'static`, or the bound of an associated type, says that a value does not
  borrow. In rustc's tests these are 49 functions, nearly all of them written about this very question; among the
  1,289 packages there is none.
* If a function has an error and one of its closures has conditions, both are checked twice (see "How it works").
* It starts faster because it gives up two protections of the released rustc: the program itself, though not its
  libraries, always has the same address, and the table with the addresses of rustc's functions stays writable. That could
  help somebody who has found a way to attack the compiler with a prepared program.
* The Rust project plans to remove `legacy` once its successor, `-Zpolonius=next`, can do the same.
* The crate `rustc_borrowck` changes with every release, and this patch changes much of it, so it fits only 1.101.0.
  Another version needs a folder like [1.101.0](1.101.0) with an adapted patch and the checksums of the downloads,
  new files in [src/](src) where rustc's interfaces have changed, then `profile.sh` and all the tests above.
