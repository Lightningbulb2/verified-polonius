# The verified checker

A borrow checker for Rust that is proved correct. It runs inside rustc, accepts more correct programs than
Rust's own borrow checker, and takes less time.

This folder is one half of the project; the [front page](../README.md) describes the whole. New to the subject?
[Borrow checking and Polonius, from the beginning](../docs/background.md).

rustc has a second, more precise borrow checker behind a switch. It is called Polonius and accepts correct
programs that the default one rejects, such as this:

```rust
pub fn greeting(cache: &mut HashMap<u32, String>, id: u32) -> &String {
    if let Some(found) = cache.get(&id) {
        return found;
    }
    cache.insert(id, format!("hello, {id}")); // default: error[E0502]
    &cache[&id]
}
```

With `-Zpolonius=legacy` rustc writes down facts about each function, and an engine, the crate
`polonius-engine`, derives the errors from them. That can take minutes for one function, which makes the mode
impractical. A second attempt, `-Zpolonius=next` or *Polonius alpha*, is fast, but accepts fewer programs. This
project replaces the engine and combines both: an access is an error only if both sets of rules forbid it.

* **Proved.** Two theorems, checked by Lean 4. If the *quick check* accepts a function, then it has no error by the
  rules of the official engine. (For a closure, that can depend on conditions, which rustc then checks in the
  function around it.) That settles all functions of our 1,289 packages. In a function with a mistake, the *exact
  checker* finds exactly the errors that the rules define. What rustc says about each function is not covered: it is
  tested, and we found and repaired mistakes there (see "Limits").
* **Fast.** Borrow checking takes 0.84 s for nine well-known crates. Rust 1.101.0 itself takes 0.97 s, and Rust with the
  official engine 30 s. The proved checks and their input need 0.02 s of it; the rest is rustc's own analysis, which we
  made faster, too.
* **Precise.** It accepts all 26 correct programs in rustc's own tests for Polonius. Rust itself accepts 6 of them,
  and Polonius alpha 21.
* **Usable.** `vp-rustc` is Rust 1.101.0 with this checker inside. `cargo check` works as always. It was tried on 1,289
  packages from crates.io, and accepts and rejects the same as Rust itself.
* **Tested.** The quick and the exact checker agree on 968,673 functions of these packages. The exact one gives
  the same answers as the official engine on 914,884 functions, on 16,097 from rustc's own tests and on 2.9 million
  random ones. Of 125 deliberately broken versions of it, the tests and Lean each noticed all.

## Using it

On x86-64 Linux with Lean 4.29.0 and a C compiler:

```bash
rustc/build.sh
```

This downloads 240 MB from the Rust project, builds for about a minute and prints the path of `vp-rustc`. In your own
project, use it in place of rustc, with a target folder of its own:

```bash
RUSTC=/path/to/toolchain/bin/vp-rustc CARGO_TARGET_DIR=target/vp cargo check
```

[docs/usage.md](../docs/usage.md) has the details: how to get Lean, where the files go, Guix, and what to do if it
fails. [rustc/README.md](rustc/README.md) says how it works, and which mistakes in rustc's preparation of the facts
it repairs.

As a library, the checker takes the same facts as the official engine:

```rust
let errors = verified_polonius::check(&all_facts, Counts::of(&all_facts))?;
```

`check_compact` takes them in a shorter form, which `vp-rustc` uses. Most relations between two lifetimes hold
everywhere in a function. The official engine needs a row for each of its points, which is 94% of all its input
for our largest collection. Here one pair is enough. `accept` is the quick check, and `Tables` keeps the facts to
ask for one rule set and then for both.

## Results

### Against Rust itself

The default borrow checker of Rust 1.101.0 (2026-12-24) follows simpler rules than Polonius: it rejects more correct
programs, and has less to do. `vp-rustc` is the same compiler except for borrow checking.

| | Rust 1.101.0 | `vp-rustc` |
|---|---|---|
| of the 26 correct programs in rustc's tests for Polonius, accepts | 6 | **26** |
| of the 9 wrong ones, rejects | 9 | 9 |
| borrow checking alone, 9 crates, one compiler at a time | 0.97 s | **0.84 s** |
| of that its own work, without building the MIR | 0.61 s | **0.48 s** |
| `cargo check`, 7 crates and what they need | 1.5 s | 1.4 s |
| `cargo check`, 1,289 packages: our largest collection | 55.9 s | **54.1 s** |
| processor time for that | 1,343 s | **1,291 s** |
| work for each of the 1,283 libraries in it | 100% | **76% to 99.8%** |
| memory of its largest process | 1.03 GB | **0.99 GB** |
| 48 programs with very large functions, work for each | 100% | **7% to 99%** |
| the same with a mistake in them, for each of 262 | 100% | **7% to 100%**, for two of them 110% and 114% |
| proof that the checker follows its rules | no | yes |

The scripts are `bench/accepted.sh`, `bench/cargo-check.sh`, `bench/in-rustc.sh`, `bench/unusual.sh` and
`bench/errors.sh`. The times are medians of three to nine runs on a Ryzen 9 5900XT, with all compilers in turn and only
a desktop beside them ([speed.txt](../results/speed.txt)). Times differ from day to day, for both compilers. "Work" does
not: it is the number of instructions that the whole compiler needs. For all 1,283 libraries together `vp-rustc` needs
5.8% less. The scripts also show:

* Polonius alpha, `-Zpolonius=next`, accepts 21 of the 26 and takes 1.11 s for the nine crates.
* With the official engine they take 30 s, 29 s of it in the engine.
* Both compile all 1,289 packages except `redb`, which refuses to be built with the features chosen here. 87 of the others
  are macros. The remaining 1,201 make 1,283 libraries, because cargo compiles 82 of them twice: once for macros and build
  scripts, and once for the program.
* Each of the 1,283 libraries takes less work than with Rust itself. Of the 104,267 libraries among the 20,000 most used
  packages and what they need, all but 19 do; these take up to 20% more. Hundreds of errors in one function can take
  more, too: see [Speed of unusual programs](rustc/README.md#speed-of-unusual-programs).

### The two checkers

| functions of 1,289 packages | count | time |
|---|---|---|
| quick check, from outlines | 968,673 | 1.3 s |
| exact checker, from compact facts, the same functions | 968,673 | 26 s |

This is the time of the proved programs alone, added up over all functions, while 32 of them ran at the same time on 16
cores (`rustc/compare.sh crates`). The quick check also saves rustc the work of writing down all the facts.

### The exact checker against the official engine

`polonius-engine` 0.13.0 with `Algorithm::Hybrid`, as rustc runs it, optimized. Both get the facts of
rustc 1.98.1 in memory, and our time includes copying them and reading the answer back.

| functions of | count | official | verified, same facts | | median function | slowest 1% below | verified, compact facts | |
|---|---|---|---|---|---|---|---|---|
| 7 well-known crates | 8,585 | 28.5 s | 126 ms | **227×** | 16.5× | 4.0× | 76 ms | **375×** |
| 1,279 crates | 914,884 | 8,301 s | 38.7 s | **215×** | 12.6× | 2.9× | 14.1 s | **590×** |
| rustc's test programs | 16,097 | 7.2 s | 139 ms | **52×** | 6.3× | 3.2× | 133 ms | **55×** |

The compact facts say the same in fewer rows; that is the form `vp-rustc` uses. The two columns in the middle
compare single functions, with the same facts.

Each engine checked every function once, in turn, on a Ryzen 9 5900XT (`bench/run.sh`). For the 1,279 crates
eight processes shared the work. In a single run other programs can disturb a measurement: the official engine
came out ahead on 802 functions. Measured again, five times each, it was ahead on one: the constant
table of 559 names in `num-format`, 6.7 against 7.1 microseconds. (In `vp-rustc` the quick check decides such functions.)

Another 57 functions of the large collection, and one of rustc's tests, are not in the table: the official
engine does not finish them within a minute, or needs over 6 GB of memory. This checker takes 2.3 s for the
57 together with compact facts, and at most 0.8 s for one. With the same facts as the official engine it takes
16.2 s, and up to 4.3 s for one.

## What is proved

```lean
theorem check_correct {f : Facts} {out : Output} (h : check f = some out) : out.Correct f
theorem check_total {f : Facts} (h : check f = none) : ¬ f.WF
theorem check_written_out {f : Facts} {t : Rel3} {out : Output}
    (ht : ∀ a b p, t.Has a b p ↔ Spec.SubsetBase f a b p) (h : check f = some out) :
    out.Correct { f with subset_base := t, subset_everywhere := ⟨.empty⟩ }
```

If the checker answers, its three lists contain exactly the errors that follow from the rules. This
holds for every input there can be, not only for those that were tested. It gives no answer only if
the input is malformed: some id is not below the declared count. The third theorem is about the compact form:
its answer is also right for the input of the official engine, where all rows are written out.

```lean
theorem accept_sound (d : c.Describes f) (h : accept c conditions = true) :
    (∀ l p, ¬ Spec.LoanError f l p) ∧
      ∀ a b p, Spec.SubsetError f a b p → conditions = true ∧ c.Condition a b
theorem checkBoth_correct {out : Output} (h : checkBoth f d = some out) :
    (∀ l p, (l, p) ∈ out.loanErrors ↔ BothError f d l p) ∧ ..
```

The first one is about the quick check. If it accepts an outline `c` that describes a function with the facts `f`, then
there is no illegal access in `f`, and no undeclared relation between lifetimes. In a closure (`conditions = true`)
there may be some, but only those that `c` lists. rustc then checks whether the creator of the closure fulfills them.
The second one is about both rule sets together: exactly those illegal accesses are reported that both forbid.

`check`, `accept` and `checkBoth` are the programs that run, not models of them. Lean compiles the definition that the theorem
is about, starting from the raw bytes of the tables. All its speed comes from code with a proof.

[Spec.lean](lean/VP/Spec.lean) states the rules in about 340 lines and names the official source of each
one. No proof can tell whether it says the right thing, so it is the file to read critically.
It was compared with the official source by an AI session that had not written it, line by line, and by a program that
reads the rules from this very file: it agrees with the official engine on 18.5 million small inputs, among them all inputs
of five tiny shapes. Of 491 small changes to the rules these tests notice 477; the other 14 change nothing
([results/rules-check](../results/rules-check/README.md)). The compact form, which the official engine does not know, is
covered by the third theorem.

`scripts/audit.sh` checks everything again from nothing, in one to two minutes.

**Trusted, not proved:**

* Lean's kernel, compiler, library and runtime, and the C compiler;
* that `Spec.lean` says the same as the official rules, and `Alpha.lean` the same as those of Polonius alpha;
* the code that passes the tables in and the answer out (`capi/`, `rust/`, `VP/Ffi.lean`);
* rustc itself, with our repairs and faster parts: it generates facts and outlines and turns errors into messages.
  Whether an outline describes its function was tested for 968,673 functions, by a program whose answer is
  proved to be exact (`describes_iff`);
* uses of variables that were moved away. The exact checker finds these too, but rustc does not ask Polonius for them.
  It has its own analysis for that, in every mode.

These theorems say that the rules are followed. They do not say that the rules guarantee memory
safety. That is what [safety-proof](../safety-proof/README.md) is about, the other half of this project: it proves for a
core of Rust that programs without errors never go wrong, by the official rules and by those of `-Zpolonius=next`. Before
that, Wu, Wang and Chen had proved in Rocq, for a smaller core, that programs accepted by their own variant of Polonius never
use freed memory through a reference ([arXiv 2611.06319](https://arxiv.org/abs/2611.06319)).

## Limits

* The proof starts from what rustc says about a function. Its mode for Polonius does that with mistakes. We repaired
  those that we know, by hand and without proof ([rustc/README.md](rustc/README.md)). There may be more. **If one is left,
  `vp-rustc` can accept a wrong program that uses memory after it was freed.**
* So `vp-rustc` is an experiment. For code that has to be right, let the released compiler check it, too.
* It is tied to rustc 1.101.0 and to version 0.13.0 of the engine's rules. The Rust project plans to remove `legacy`
  once its successor `next` can do the same.
* The rules of `next` are not finished. If they allow something that they should not, `vp-rustc` allows it as well.
* A program that `vp-rustc` accepts may be rejected by every released compiler. The other way round, it rejects a
  few rare programs that they accept, although they are correct.
* Only Linux on x86-64 was tested.

## What is where

| | |
|---|---|
| [lean/](lean) | the checker and its proof; [docs/PROOF.md](docs/PROOF.md) is the guide |
| [docs/DESIGN.md](docs/DESIGN.md) | how it works and why it is fast |
| [rustc/](rustc) | rustc with the checker inside |
| [rust/](rust/verified-polonius), [capi/](capi) | the interface for Rust and C |
| [bench/](bench) | the measurements above |
| [corpus/](corpus) | how the facts of real code were collected |
| [factgen/](factgen) | random tests against the official engine and an evaluator of our own |
| [harness/](harness), [docs/FORMAT.md](docs/FORMAT.md) | tools for files with facts, and their format |
| [scripts/](scripts) | the audit of the proof; the checker on the facts of a crate of yours |
| [vendor/](vendor) | the official engine and what it needs, unchanged |
| [../results/](../results/README.md) | what the tests and measurements printed |
