# Verified Polonius

A borrow checker for Rust with a machine-checked proof. It accepts more correct programs than Rust's own borrow checker,
and in nearly all cases it takes no longer.

## How it was made

This was an experiment by someone who has no idea what they are doing. I had Claude chew on this for a few days with my extra usage.
I had it do a couple complete rewrites for a better proof, so another pass looking for a better proof could be useful because the final session ended with this:

`vp-rustc doesn't beat Rust in every case yet. With hundreds of errors, some suspicious accesses turn out to be allowed, and proving that takes a large part of the function. Improving this would need a new, faster checker with its own proof.`


**If you know what you're doing and find this project fit/interesting, I'd encourage you to fork this and take it (or parts of it) for official integration. I will archive this and link to it here, if that happens.**

> [!NOTE]
> ***The code, the proofs and the rest of this documentation was written by Claude.***

## What it does

Rust rejects this function, although nothing is wrong with it:

```rust
pub fn greeting(cache: &mut HashMap<u32, String>, id: u32) -> &String {
    if let Some(found) = cache.get(&id) {
        return found;
    }
    cache.insert(id, format!("hello, {id}")); // error[E0502]: cannot borrow `*cache` as mutable
    &cache[&id]
}
```

The Rust project has worked for years on more precise rules, called [Polonius](https://github.com/rust-lang/polonius), which
accept it. rustc has two implementations of them behind a switch. The first one can need minutes for a single function, and
the second one is fast but accepts fewer programs.

This repository contains

* **a new checker**, written in [Lean 4](https://lean-lang.org), that combines both sets of rules, with a proof that its
  answers are exactly what these rules say;
* **`vp-rustc`**, which is Rust 1.101.0 with this checker inside. You can use it in place of `rustc`;
* **a second proof**, that the rules themselves are good enough: for a core of Rust, a program whose functions all pass
  never uses freed memory, and never goes wrong in any other way.

> [!WARNING]
> This is an experiment, and not a project of the Rust team. The proofs do not cover everything that `vp-rustc` does
> ([what is proved, and what is not](docs/guarantees.md)). For code that has to be right, let the released compiler check it,
> too.

## At a glance

| | Rust 1.101.0 | `vp-rustc` |
|---|---|---|
| accepts, of the 26 correct programs in rustc's own tests for Polonius | 6 | **26** |
| rejects, of the 9 wrong programs there | 9 | 9 |
| borrow checking of nine well-known crates | 0.97 s | **0.84 s** |
| `cargo check` of 1,289 packages from crates.io | 55.9 s | **54.1 s** |
| work for each of the 1,293 libraries in them | 100 % | **76 to 99.8 %** |
| the same answer as Rust for 146,051 crates, from the 20,000 most used packages | | **yes, for every one** |
| work for each of 48 programs with very large functions | 100 % | **7 to 99 %** |
| the same with a mistake in them, for each of 262 | 100 % | **7 to 100 %**, for two of them 110 and 114 % |
| proof that the checker follows its rules | no | yes |
| proof that these rules keep memory safe | no | for a core of Rust |

"Work" is the number of instructions that the whole compiler needs, which is the same on every day. Times are not.

rustc's first implementation, `-Zpolonius=legacy`, takes 30 s for the nine crates and accepts 25 of the 26 programs. The
second one, `-Zpolonius=next`, takes 1.11 s and accepts 21. [results/](results/README.md) has the output of the tests and
measurements.

## Try it

You need Linux on x86-64, a C compiler, `curl`, `patch`, and [Lean](docs/usage.md#lean) (with `elan`, the right version is
fetched for you).

```bash
git clone https://github.com/Lightningbulb2/verified-polonius
```

```bash
cd verified-polonius && verified-polonius/rustc/build.sh
```

This downloads 240 MB from the Rust project, builds for about a minute, and prints the path of `vp-rustc`. Then, in a
project of your own:

```bash
RUSTC=/path/to/toolchain/bin/vp-rustc CARGO_TARGET_DIR=target/vp cargo check
```

To check the proofs yourself, from nothing, in one to two minutes each:

```bash
verified-polonius/scripts/audit.sh
```

```bash
safety-proof/scripts/audit.sh
```

[docs/usage.md](docs/usage.md) has the details, also for Guix, and what to do if something fails.

## What is proved, and what is not

Proved in Lean 4, without gaps and with no axioms but Lean's three standard ones:

1. **The checker follows the rules.** For every possible input, it reports exactly the errors that the rules define. The
   theorem is about the program that runs inside of `vp-rustc`, not about a model of it.
2. **The rules are enough, for a core of Rust.** If all functions of a program pass, then no run of it ever goes wrong. The
   core has integers, `Box`, references, structs, enums, lists and trees, generic functions, closures, destructors,
   panics, and functions like `mem::swap` and `Option::take`. In 219 real crates, 53,280 of 63,813 functions pass the
   check that the theorem asks for (83 %).

Not proved:

* **What rustc tells the checker** about a function. The proof of the checker starts from there. rustc makes mistakes at this
  point; we repaired those that we know, and tested the result on millions of functions, but there may be more.
* **`unsafe` code**, also inside the standard library, and `async`, threads, `Cell` and `Rc`. The second theorem says nothing
  about programs that run such code. `mem::swap` and four similar functions have such code inside, too. For the theorem, we
  wrote out what they do. Tests show that the real ones do the same, but this is not proved.
* **Everything else in rustc**, and Lean itself, which have to be trusted.

[docs/guarantees.md](docs/guarantees.md) goes through this step by step, and says which files you have to read if you do not
want to take our word for it.

## Documentation

| If you want to | read |
|---|---|
| know what a borrow checker and Polonius are | [docs/background.md](docs/background.md) |
| install it, use it, or repeat the tests | [docs/usage.md](docs/usage.md) |
| see how the parts fit together | [docs/architecture.md](docs/architecture.md) |
| know what you can rely on | [docs/guarantees.md](docs/guarantees.md) |
| see the numbers behind the claims | [results/README.md](results/README.md) |
| change something, or move it to another version of Rust | [docs/development.md](docs/development.md) |
| look up a word | [docs/glossary.md](docs/glossary.md) |
| know how this came about, and the ideas behind it | [docs/history.md](docs/history.md) |

The two parts have their own, deeper documentation:

* the checker: [overview](verified-polonius/README.md), [design](verified-polonius/docs/DESIGN.md),
  [guide to the proof](verified-polonius/docs/PROOF.md), [the changes to rustc](verified-polonius/rustc/README.md)
* the proof that the rules are enough: [overview](safety-proof/README.md), [working notes](safety-proof/NOTES.md)

## What is where

| | |
|---|---|
| [verified-polonius/](verified-polonius) | the checker, its proof, and what builds it into rustc |
| [safety-proof/](safety-proof) | the proof that accepted programs are safe, and a tool that applies it to real functions |
| [results/](results) | what the tests and measurements printed |
| [docs/](docs) | the documentation of the whole |
| [verified-polonius-build/](verified-polonius-build) | empty at first: here the scripts put what they download and build |

## License

[Apache License 2.0](LICENSE). The changes to rustc contain parts of the Rust compiler, and
[vendor/](verified-polonius/vendor) has copies of four crates. Both are licensed under Apache 2.0 or MIT; [NOTICE](NOTICE)
has the details.

## Related work

* [Polonius](https://github.com/rust-lang/polonius) and the [Polonius book](https://rust-lang.github.io/polonius/): the
  rules, and the engine whose answers are the measure for this checker.
* Wu, Wang and Chen, [arXiv 2611.06319](https://arxiv.org/abs/2611.06319): a proof in Rocq that a variant of Polonius is safe
  for a small core of Rust. The main idea of [safety-proof](safety-proof/README.md) comes from there.
* [RustBelt](https://plv.mpi-sws.org/rustbelt/): safety proofs for Rust's type system and for libraries with `unsafe` code,
  which this project does not cover.
