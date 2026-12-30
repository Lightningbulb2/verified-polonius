# What you can rely on

"Verified" can mean many things. This page says what is proved here, what is only tested, and what you have to believe.

## In one paragraph

The program that decides about borrows is proved to follow the rules of Polonius. These rules are proved to keep programs safe,
for a core of Rust. Between your code and the first proof stands rustc: it describes each function to the checker, and that
description is tested, not proved. If it is wrong, a wrong program can be accepted. So `vp-rustc` is an experiment, and not a
replacement for the released compiler where it matters.

## Step by step

For "`vp-rustc` accepted my program, so it does not use freed memory", all of these have to hold:

| | | |
|---|---|---|
| 1 | rustc describes each function correctly to the checker | **tested** on real code, on rustc's tests, and on wrong programs |
| 2 | the checker finds all errors that the rules define | **proved** for every input |
| 3 | rustc reports the errors that the checker finds | **tested** |
| 4 | a program without errors by these rules is safe | **proved** for a core of Rust; for the rest of the language it is believed, as in the released compiler |
| 5 | everything else in rustc is right: types, traits, code generation | trusted, as always |

## What is proved

All theorems are checked by Lean 4.29.0. There is no gap (`sorry`), and they depend on nothing but Lean's three standard
axioms.

### The checker follows the rules

| theorem | in words |
|---|---|
| `check_correct` in [Check.lean](../verified-polonius/lean/VP/Check.lean) | If the exact checker answers, its lists contain exactly the errors that follow from the official rules: none is missing, and none is invented |
| `check_total`, same file | It always answers, unless the input is malformed, with a number that is out of range |
| `check_written_out`, same file | The short form of the facts, which `vp-rustc` uses, gives the same answer as the long one of the official engine |
| `checkBoth_correct` in [AlphaCheck.lean](../verified-polonius/lean/VP/AlphaCheck.lean) | The same for both sets of rules together: exactly those accesses are reported that both forbid |
| `accept_sound` in [QuickScope.lean](../verified-polonius/lean/VP/QuickScope.lean) | If the quick check accepts the outline of a function, there is no error by the official rules. For a closure it says which relations the function around it has to prove |
| `suspected` in [Split.lean](../verified-polonius/lean/VP/Split.lean) | The two can share the work: if the quick check accepts a function except for some suspected errors, then there is no other error |
| `errors_confirmed`, same file | If the exact checker finds the suspected errors of a loan in an excerpt of the function, then these are the errors of this loan |
| `errors_correct`, same file | What it finds in excerpts, together with what it finds about the other accesses in the facts about everything that their loans can get to, is what is wrong. (`relations_confirmed` and `relations_correct` say the same about wrong lifetimes) |

These theorems are about the programs that run. Lean compiles the same definitions that the proofs speak about, from the raw
bytes of the input to the answer.

### The rules are enough

| theorem, in [Main.lean](../safety-proof/Safety/Main.lean) | in words |
|---|---|
| `split_safe`, `split_checked_safe` | If no function of a program has an error, then no run ever reads, writes or frees memory that was freed, or follows a reference to something that was moved away or dropped. This holds for every input, and with any depth of recursion |
| `official_safe`, `next_safe` | The same for each of the two sets of rules alone |
| `rustc_safe` | The strongest one, for functions taken from rustc: if a program is made of functions that each passed the check, then it never goes wrong at all. Every step leads to a next one until the program ends |
| `library_safe`, in [Library.lean](../safety-proof/Safety/Library.lean) | The same for programs that also use `mem::swap`, `mem::replace`, `mem::take`, `Option::take` and `Option::replace` |

`rustc_safe` needs two checks more than borrow checking. One finds variables that are used without a value, and the other one
makes sure that a program only looks into the variant that an enum really has. Both belong to this project, and both are
proved to be enough.

The language of the theorem has integers, `Box`, references, structs, tuples, enums, types that contain themselves, lifetime
parameters and bounds, generic functions, closures, destructors, and panics that clean up on their way out. The
[README of safety-proof](../safety-proof/README.md) describes it exactly.

**How much real code is this?** A tool translates functions from rustc and runs the check on them. Of 63,813 functions in 219
crates, 53,280 pass (83 %). Nearly all others contain `unsafe` code; of the functions without it, all but 94 pass.

## What is not covered

* **`unsafe` code**, and therefore the inside of `Vec`, `String`, `HashMap` and most of the standard library. For the
  theorem, these types are black boxes. It says that your function is fine with every implementation in the core language, but
  the real ones are not in the core language. `mem::swap` and the four others of `library_safe` are an exception: we wrote
  out what they do. That the real ones do the same is tested, but not proved.
* **`Cell`, `RefCell` and `Mutex`**, which change a value behind a shared reference, and **`Rc` and `Arc`**, which give it several
  owners. They are made to get around the two rules on which the proof rests: that nothing changes behind a `&`, and that
  every value has one owner.
* **`async`, threads, statics, `catch_unwind`**, and calls through function pointers and trait objects.

So nearly every real program contains something that the second theorem does not speak about. It is a statement about the
rules, and about the part of your code that is in the core language, but not a guarantee for whole programs.

## What you have to believe

For the proof of the checker:

* that [Spec.lean](../verified-polonius/lean/VP/Spec.lean) says the same as the official engine, and
  [Alpha.lean](../verified-polonius/lean/VP/Alpha.lean) the same as `-Zpolonius=next`. The first one was
  [compared line by line and with 18.5 million inputs](../results/rules-check/README.md);
* the code that passes tables in and the answer out: [capi/](../verified-polonius/capi),
  [rust/](../verified-polonius/rust/verified-polonius) and [Ffi.lean](../verified-polonius/lean/VP/Ffi.lean);
* rustc's part: the facts, outlines and excerpts, with our [repairs and faster parts](../verified-polonius/rustc/README.md).

For the proof that the rules are enough:

* that [Lang.lean](../safety-proof/Safety/Lang.lean) describes what Rust programs do. It was compared with real runs of 12,000
  random programs;
* for `rustc_safe`, that the [tool](../safety-proof/extract) translates functions correctly. Whether rustc's facts are complete
  does not have to be believed there, because the check compares them with its own;
* for `library_safe`, that the five functions in [Library.lean](../safety-proof/Safety/Library.lean) do what those of the
  standard library do. They were written by hand, and compared by running both.

For both: Lean's kernel, compiler and runtime, and the C compiler.

## Where mistakes are most likely

In the parts without a proof, above all in what rustc says about a function.
[rustc/README.md](../verified-polonius/rustc/README.md) lists eleven mistakes and gaps in what rustc prepares for Polonius. All
of them are repaired here, but there may be more. The hardest cases are types behind `impl Trait`, because they can have
lifetimes that no variable has, and values that do not borrow from everything that their type mentions.

Tests on real packages will hardly find such a mistake: nearly everything on crates.io has passed Rust's own borrow checker, so
it says little about wrong programs. That is why there are also tests with errors inserted into real packages, with programs
from bug reports, with random functions, and with a small program for each repair ([results/](../results/README.md)).

## Check it yourself

**1. Run the audits.** Each takes one to two minutes, and prints the theorems at the end.

```bash
verified-polonius/scripts/audit.sh
```

```bash
safety-proof/scripts/audit.sh
```

An audit looks for words that would leave a gap or put other code in place of the proved one, compiles everything in a fresh
copy, lists the axioms of every theorem, and has each proof checked again by `leanchecker`. As a test of the test, it plants a
false theorem and makes sure that it is found.

**2. Read the definitions.** No program can find out whether a theorem says the right thing. These files contain no proofs,
only definitions, and they are all that you have to agree with:

| file | lines | what it defines |
|---|---|---|
| [Spec.lean](../verified-polonius/lean/VP/Spec.lean) | 340 | the official rules, each with its source, and what a correct answer is |
| [Alpha.lean](../verified-polonius/lean/VP/Alpha.lean) | 72 | the rules of `-Zpolonius=next` |
| [Outline.lean](../verified-polonius/lean/VP/Outline.lean) | 196 | what an outline is, and when it describes a function |
| [Lang.lean](../safety-proof/Safety/Lang.lean) | 700 | the core language, and what running a program does |
| [Generic.lean](../safety-proof/Safety/Generic.lean) | 175 | what an instance of a function is |
| [Library.lean](../safety-proof/Safety/Library.lean) | 95 | the first half of the file: `mem::swap` and four others |

For `rustc_safe`, `Lang.lean` and `Generic.lean` are enough, and for `library_safe` the last three.

**3. Repeat the tests.** [results/](../results/README.md) says which script made which result.

## Should I use it?

To try out what Polonius accepts, to look for needless errors in your code, or for research: yes, please do. To decide whether
code is safe to ship: let the released compiler check it, too. What both accept is at least as safe as before.
