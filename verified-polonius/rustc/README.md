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
   check verifies it (see [DESIGN.md](../docs/DESIGN.md)). For 99.98% of all functions that is the end: they have no
   errors. For a closure the answer can depend on relations between lifetimes that only the function around it can
   prove. rustc then checks these conditions there, as it always does.
3. For the others, all facts are written down, and the proved exact checker takes the place of the engine
   ([verified.rs](src/verified.rs)). Constraints that hold everywhere in a function are passed as one pair. The
   official engine needs a row for each point.
4. If there are illegal accesses, only those are reported that the rules of `-Zpolonius=next` forbid as well.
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
| [fast_visit.rs](src/fast_visit.rs) | One walk through the function replaces three data flow analyses and the visit that looks for errors. If it sees anything that might be an error, it gives up, and rustc's code does its work as before. |
| [well_formed.rs](src/type_check/well_formed.rs) | Finds out directly what makes a type well-formed. rustc asks its query system for each type. |
| [scc.rs](src/constraints/scc.rs) | Finds cycles of constraints and computes where each lifetime matters, with less copying. |
| [lazy_move_data.rs](src/lazy_move_data.rs) | Lists all moves only if somebody asks for them. |
| facts (in the patch) | Leaves out what rustc never looks at: all rows about moves, which rustc checks itself, and conflicts that it ignores, for example those for a warning that is switched off. In large functions these rows took most of the time of the exact checker, and the conflicts kept the quick check from saying yes. |
| `region_context.rs` (in the patch) | A closure can need hundreds of its creator's lifetimes to be equal. The creator gets these conditions for one lifetime of each such group, as with the default borrow checker, not for every pair. What is needed to explain them is searched once per lifetime. |
| type check | Does not intern or prove what is clear from the type itself, such as `u32: Copy`. |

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
   ([#164420](https://github.com/rust-lang/rust/issues/164420)). **Earlier builds of `vp-rustc` had taken over that
   repair, so they accept wrong programs of this kind.** Now the facts have every type that an `impl Trait` stands
   for ([opaque.rs](tests/opaque.rs)).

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

The eighth and the eleventh are the delicate ones, because they make rustc accept more. **Our first attempt at the
eighth was wrong and accepted programs that use memory after it was freed.** It ignored the same lifetimes as the default
borrow checker ([#161038](https://github.com/rust-lang/rust/issues/161038),
[#164337](https://github.com/rust-lang/rust/issues/164337)). For that one a lifetime is the same everywhere in a
function. Polonius forgets which borrows belong to it while no variable needs it. `-Zpolonius=next` had the same
mistake, in 1.101.0 too; it is repaired for 1.102. Now a lifetime is ignored only if no bound of the value mentions it,
and if rustc cannot have let the function put it into the value.

The first two have the same cause and one remedy. rustc relies on a relation between lifetimes without writing
it down, so the patch adds what the default borrow checker found out, which is finished before Polonius starts.
All of that holds in its solution, so nothing becomes stricter than the default.

What it adds for `impl Trait` are relations between the lifetimes in the type, and to `'static`. A lifetime of the
caller matters only in two cases: a `where` clause of the caller, true for just that lifetime, is the reason why the
function's condition holds; or the caller's bounds hide the lifetime in a type parameter, as in
`T: Iterator<Item = &'v str>`. The first version of this repair always added the relations to all lifetimes of the
caller. That missed nothing, but it rejected correct code: `async` functions that return a borrow in one case and go
on in the other ([#163659](https://github.com/rust-lang/rust/issues/163659)). [caller.rs](tests/caller.rs) has the wrong
programs that a rule without those two cases accepts.

If a mistake follows only from what the patch adds, rustc has no constraint that explains it. Then the message names
the mistake behind it ([reasons.rs](tests/reasons.rs)).

```bash
python3 -I rustc/test.py /path/to/toolchain/bin/vp-rustc
```

tests all this with small programs in [tests/](tests): 122 errors have to be found, and 50 functions are correct.
It takes any compiler with any flags. No mode of the released one gets all of them right.

## Tuning

The official compiler is optimized for typical programs: the Rust project first builds one that counts how
often each part of its code runs. A part that is compiled anew loses that, so [build.sh](build.sh) uses such
counts of our own, `borrowck.profdata`. They come from 16 crates and what they need
([training/](training/Cargo.toml)). None of these is among the crates that `bench/in-rustc.sh` measures.

[profile.sh](profile.sh) makes the file again, in about a minute. That is needed after changes to the code; rustc
then warns about functions that no longer fit their counts.

## Tests

What the tests printed is in [results/](../../results/README.md). Most of them were done with exactly this version. Two
were done with builds of the days before, and the text says so: the most used packages, and the slow packages.

**Old and new ways side by side.** `compare.sh crates` builds a compiler that does everything twice, in the new way
and as before, and stops if the results do not fit together ([compare.rs](compare.rs)). It compiles our largest
collection, 1,289 packages. Then `outlinetest`, whose answer is proved to be exact, compares each outline with the
facts of its function:

* 968,497 functions have an outline. Every single outline describes its function. For 176 more, rustc sees
  that the quick check would say no, and leaves it out.
* The quick check accepts all 968,497, in 1.3 s, 15,473 of them under conditions. The exact checker, which needs
  27 s, finds no error in any of these, except that the conditions are missing. The function around each closure gets
  every condition that is needed.
* When `fast_visit.rs` is satisfied, the usual visit has nothing to report, for every function. That is also so if it
  treats all functions in the way that is meant for those with many moved fields.
* The same is true for wrong programs: for 68,612 functions of rustc's tests, and for 944,680 and 823,036 of the libraries
  with the two kinds of inserted borrows (see below).

**The same messages.** After each change, the new `vp-rustc` and the one before it have to print the same. This is how
the faster parts were tested, beginning with a build that had none of them. In all 22,401 compilations of rustc's tests,
nothing has changed but what the repairs above and the rules of `-Zpolonius=next` explain. Errors about lifetimes matter
most for the quick check, and rustc's tests have few of them. So we also exchanged lifetimes in the function signatures of
hundreds of real libraries, more than 200,000 times: every build rejects the same functions as the one before.

`compare-ui.py --before` and `insert-errors.sh` compare two builds if they get the other one, too.

**Inserted errors.** `insert-errors.sh crates` adds `let _ = &mut x;` in 848,438 places of 1,234 real libraries. That
is wrong where a borrow of `x` is still needed. `vp-rustc` rejects no line that the released rustc accepts. The other way
round there are 39 of 11,909, the same ones with every build:

* 35 are further errors in functions that both reject, because a variable is used after it was moved. The
  released rustc then goes on as if it still had its value
  ([#90752](https://github.com/rust-lang/rust/issues/90752)).
* 4 are correct. For example, a borrow is returned on one path, and `x` is used on another.

This speaks for ordinary code only. An early build with all the mistakes above passes this test, too. Those came
from the reports of others and from thinking about which facts are needed.

With `--kind lifetimes`, the same script exchanges lifetimes in function signatures, 28,025 in 789 libraries. The released
rustc rejects 19,713 functions, `vp-rustc` all of these except two, and no other. The two are correct: in `object`, a
variable holds a reference with one lifetime first and with another one later, and in `ratatui-core` a borrow is only
needed in one branch.

**The end of a function.** Number 11 makes rustc accept more, so it was tested on its own:

* `insert-errors.sh crates ends` adds `let _: &'static _ = &x;` in the same 848,438 places. That is wrong if `x` goes away
  at the end of a block or of the function. The released rustc rejects 115,934 functions then, and `vp-rustc` exactly the
  same ones, with number 11 as without it. (In 8 of the libraries so many errors take too long. There we added 2,425.)
* Of the 447,066 lines that the released rustc rejects in these functions, `vp-rustc` does not mention 349. 24 of them are
  due to number 11. We looked at each of these. They are further errors that one of the two rule sets does not have, or
  that rustc leaves out because it has already reported the same variable at the same place. For example, a collection has
  to be `'static` at one place, and the borrow gets into it only later.
* 6 lines are only rejected by `vp-rustc`. In 4, both find the same mistake and name other lines. In 2, the released rustc
  is wrong: it misses the mistake in `asm!` ([#167629](https://github.com/rust-lang/rust/issues/167629)).
* The facts have to say exactly what rustc's own code looks for at each end of a function and at each `yield`. We
  compared the two once, for every borrow, in all of rustc's tests, in the 1,289 packages, and in the libraries with
  inserted borrows: 6.6 million cases.
* 19,000 random functions, many of them with `yield` or `become`, were compared with a second version of each, in which
  the variables go away at the end of a block. There Polonius has always decided. `vp-rustc` accepts both or rejects
  both, every time.
* `against-rustc.sh` of [safety-proof](../../safety-proof/README.md) compares what `vp-rustc` prints with the rules as they
  are written in Lean: no difference for 19,748 random functions. Without number 11, it reported more than the rules at the
  end of 51 of 4,958 functions.
* It costs nothing: in the 477 libraries of the 21 packages that used to be slowest, `vp-rustc` needs 150.2 billion
  instructions, with number 11 as without it.

**Compared with the released rustc.** `compare-ui.py` compiles rustc's tests with the released rustc in all its
modes and with `vp-rustc`, and compares everything that they print:

* In 22,377 of the 22,401 compilations `vp-rustc` prints the same as with the official engine. Three more are the
  program that it accepts only since it knows the rules of `-Zpolonius=next`, and one is a test for `unsafe_binders` on
  which only the engine crashes. There is no other difference. (In 20, the engine does not finish in 60 seconds.)
* 60 compilations (20 programs) are accepted by `vp-rustc` and rejected by the released rustc. All 20 are correct,
  and most were written to show what Polonius should accept.
* 11 compilations are the other way round, all of them about `impl Trait` and associated types. Five of the nine
  programs are wrong according to the Rust project, too, whose own repair for 1.102 rejects them. The other four are
  correct (see "Limits").
* The repairs change 83 compilations. On 80 of them `-Zpolonius=legacy` crashes. The other three it accepts, although
  they are wrong, as the released rustc also says.

With `--lines` it compares the lines that the released rustc and `vp-rustc` reject, so that one error in a
program cannot hide another. In all 22,401 compilations of 1.101.0's tests:

* In 69, only the released rustc rejects some line: in the 60 above, in 7 that have more errors, which both find,
  and in 2 where `vp-rustc` crashes (see "Limits"). We looked at each of these lines; Polonius should accept them.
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
* 3 wrong ones are accepted by the released rustc and rejected by `vp-rustc`: [#151861](https://github.com/rust-lang/rust/issues/151861),
  [#163886](https://github.com/rust-lang/rust/issues/163886) and
  [#167629](https://github.com/rust-lang/rust/issues/167629).
* 8 more wrong ones are accepted by `next` and rejected by `vp-rustc`, for example
  [#160979](https://github.com/rust-lang/rust/issues/160979) and
  [#164420](https://github.com/rust-lang/rust/issues/164420).
* 2 correct ones are accepted by the released rustc and rejected by `vp-rustc`:
  [#50029](https://github.com/rust-lang/rust/issues/50029) and
  [#120156](https://github.com/rust-lang/rust/issues/120156). Both depend on a bound `: 'static` (see "Limits").
* 361 programs from reports of unsoundness are accepted by all, also with the official engine. There the mistake is
  outside the rules for borrows, for example in the trait system, and no borrow checker can find it.

**The most used packages.** We compiled the 20,000 most used packages of crates.io in a sandbox without network: every
crate with the released rustc, with the `vp-rustc` of 2026-12-26, and with its `vp-rustc-compare`, which does everything
both ways.

* 18,876 of the packages were checked. The others need build scripts or macros from outside this selection, have no
  library, do not fit together, or need something that does not compile here, for example for Windows or macOS. With
  what they depend on, and with several choices of features, these are 146,762 crates.
* `vp-rustc` accepts and rejects the same as the released rustc, and prints the same 719,741 warnings. 448 crates fail
  with both.
* The crates have 89,694,099 functions with an outline. All outlines describe their function, and the quick check
  accepts 89,676,528 of them, in 83 s for all. The exact checker finds no error in any function, in 2,497 s.
* 39 crates needed a closer look. None shows a mistake of `vp-rustc`: 23 name another folder in a message, 6 lack a
  library when `rustc` links them, 2 get a note from code generation, for which we did not run `vp-rustc`, and in one
  our script recorded what a macro prints for one compiler only. In 7, `vp-rustc-compare` needs more memory than the
  sandbox allows, so these were not checked both ways: `uniffi_bindgen`, `uniffi-bindgen-java` and `diplomat-tool`.
  (The exact checker alone finds no borrow error in `uniffi_bindgen` 0.33.0.)
* The 122,630 crates that both compile take 95,025 s of processor time with the released rustc and 90,030 s with
  `vp-rustc`, on a busy computer. Some took several times as long with that build; see "The slow packages".

This test finds needless errors, crashes and slow code. It says little about wrong programs that are accepted, because
almost everything on crates.io has passed Rust's own borrow checker.

**The slow packages.** In that run, 83 packages looked slow. The quick check had said no to large functions there, and the
exact checker had to do all the work. What it needs to say yes to such functions, it has got since: conflicts that are no
errors are left out, closures are accepted under conditions, there may be more than 32 lifetimes, and rustc finds out
where the lifetimes of an `impl Trait` matter. Now it accepts every function that it gets an outline of: in the 1,289
packages above, in these 83, in rustc's tests and in the libraries with inserted errors.

We measured the 83 packages again with the build of 2026-12-28, in instructions, which do not depend on what else the
computer does:

| billions of instructions | Rust 1.101.0 | `vp-rustc` |
|---|---|---|
| `candle-onnx` 0.11.1 | 2.4 | 2.0 |
| `socketioxide` 0.19.2 | 11.0 | 10.3 |
| `zngur-parser` 0.11.0 | 28.1 | 17.8 |
| `wast` 21.0.0 | 6.4 | 6.1 |
| `wesl` 0.6.0 | 38.0 | 11.5 |
| `xee-xpath-ast` 0.1.4 | 8.6 | 8.2 |
| `magnetar-proto` 2.4.1 | 7.9 | 7.4 |
| `pep-508` 0.5.1 | 112.0 | 13.9 |
| all 83 | 1,191 | 1,021 |

79 of the 83 need fewer than with the released rustc, and none needs more than 1.03 times as many. Of 1,278 other libraries,
none needs more than 0.05 billion in addition, which is about 0.02 s. (`bench/cargo-check.sh` compiles these.)

Then we compiled 2,378 of the most used packages again with that build, in the same way as above: all 878 in which
the quick check had said no to something or which had looked slow, and 1,500 more at random. With what they need, these
are 33,756 crates of 11,685 packages.

* `vp-rustc` accepts and rejects the same as the released rustc, and prints the same 191,942 messages. 16 crates fail with
  both. 94 packages switch on the lint `tail_expr_drop_order`, for which a function needs more work.
* Checked both ways, 22,648,884 functions have an outline. Every outline describes its function, and the exact checker finds
  no error. (Most of these were checked with a slightly older build, and every tenth crate again with this one.)
* Four crates needed a closer look, none shows a mistake: three print the randomly numbered name of a file, and for
  `uniffi_bindgen` 0.33.0, `vp-rustc-compare` needs more memory than the sandbox allows.
* The 26,947 crates for which no code was generated need 47,516 billion instructions, 5% fewer than with the released
  rustc. Of the 7,840 crates that need more than a billion, 7,820 need fewer, and none needs more than 1.034 times as many.
* The largest difference among the smaller ones: `solana-bpf-loader-program` 4.3.2 needs 1.2 instead of 0.5 billion, about
  0.1 s more. One of its functions, with 3,500 blocks, needs the exact checker.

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
* As with `-Zpolonius=legacy`, the unfinished features `reborrow` and `unsafe_binders` can crash it.
* The Rust project plans to remove `legacy` once its successor, `-Zpolonius=next`, can do the same.
* The crate `rustc_borrowck` changes with every release, and this patch changes much of it, so it fits only 1.101.0.
  Another version needs a folder like [1.101.0](1.101.0) with an adapted patch and the checksums of the downloads,
  new files in [src/](src) where rustc's interfaces have changed, then `profile.sh` and all the tests above.
