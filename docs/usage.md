# Installing and using it

* [What you need](#what-you-need) and [how to get Lean](#lean)
* [Building `vp-rustc`](#building-vp-rustc)
* [Checking your own project](#checking-your-own-project)
* [Does the safety theorem apply to my code?](#does-the-safety-theorem-apply-to-my-code)
* [The checker without `vp-rustc`](#the-checker-without-vp-rustc)
* [Repeating the tests and measurements](#repeating-the-tests-and-measurements)
* [Settings](#settings), [Guix](#guix), [if something fails](#if-something-fails), [removing it](#removing-it)

## What you need

* **Linux on x86-64 with glibc.** Tested on Ubuntu 24.04 and on Guix System. There is no version for macOS or Windows, because
  `vp-rustc` is made from the Rust project's compiler for Linux.
* About 5 GB of free disk space, most of it for Lean and the compiler.
* `curl`, `git`, `patch`, `tar`, `xz` and a C compiler. On Ubuntu:

  ```bash
  sudo apt install curl git patch gcc g++ make xz-utils python3
  ```
* Lean 4.29.0, see below.
* For your own projects and for the tests: a Rust that is not too old, for example from [rustup](https://rustup.rs). (The
  `cargo` in Ubuntu 24.04 cannot read the lock files of this project.) Building `vp-rustc` needs no Rust at all.

## Lean

The proofs and the checker are written in Lean 4.29.0. The usual way to get it is [elan](https://github.com/leanprover/elan),
which is for Lean what rustup is for Rust:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Open a new terminal afterwards, so that `lake` and `lean` are found. The right version is downloaded by itself when a script
needs it for the first time (`lean-toolchain` in each of the two projects names it).

Without elan: download
[lean-4.29.0-linux.tar.zst](https://github.com/leanprover/lean4/releases/download/v4.29.0/lean-4.29.0-linux.tar.zst) and unpack
it in `verified-polonius-build/`, so that there is a folder `verified-polonius-build/lean-4.29.0-linux/bin`. All scripts look
there first.

## Building `vp-rustc`

```bash
verified-polonius/rustc/build.sh
```

This downloads the released Rust 1.101.0 from the Rust project (240 MB) and checks its checksums, compiles the checker and one
part of the compiler, and prints the path of the result:

```
.../verified-polonius-build/vp-rustc/1.101.0/toolchain/bin/vp-rustc
```

It takes one to three minutes. Nothing outside of `verified-polonius-build/` changes, and your own Rust stays as it is. The
`rustc` in the same folder is the released one, for comparisons.

To see that it works, let it compile the test programs. Each `ok` means that it found exactly the errors that it should find:

```bash
python3 -I verified-polonius/rustc/test.py verified-polonius-build/vp-rustc/1.101.0/toolchain/bin/vp-rustc
```

## Checking your own project

cargo takes another compiler from the variable `RUSTC`. In the folder of your project:

```bash
RUSTC=/path/to/toolchain/bin/vp-rustc CARGO_TARGET_DIR=target/vp cargo check
```

`cargo build`, `cargo test` and `cargo run` work in the same way. In everything but borrow checking, `vp-rustc` runs the code
of the released Rust 1.101.0, also where it makes messages and machine code.

**Do not leave out `CARGO_TARGET_DIR`.** `vp-rustc` says that it is Rust 1.101.0, so cargo cannot tell it from the released
one. In the same folder, it would think that everything is checked already.

For a single file:

```bash
/path/to/toolchain/bin/vp-rustc --edition 2024 --crate-type lib --emit metadata example.rs
```

**What you will notice.** Correct code compiles as before. Some functions that Rust rejects are accepted, like `greeting` on
the [front page](../README.md). If something is accepted by the released Rust 1.101.0 but not by `vp-rustc`, then this is
interesting: either the released compiler misses a mistake, or `vp-rustc` has one. Please open an issue.

**Other ways to decide.** With `POLONIUS_ALGORITHM=Hybrid` (or `Naive`, or `DatafrogOpt`), `vp-rustc` asks the official engine and
not the verified checker. Be patient: a small program that uses `serde` and `libc` took 3 min 40 s in this way, and 3 s with
the verified checker. The released `rustc` can be used with `-Zpolonius=legacy` and `-Zpolonius=next`, if `RUSTC_BOOTSTRAP=1`
is set.

## Does the safety theorem apply to my code?

The [second proof](../safety-proof/README.md) says that programs whose functions pass a certain check never go wrong. This
shows which functions of your project pass it, and why the others do not:

```bash
safety-proof/scripts/check-project.sh /path/to/project
```

It needs `vp-rustc`, `cargo` and `gcc`. Like every `cargo check`, it runs the build scripts and procedural macros of the
project. The output ends with the reasons, for example `unsafe` code or a trait object. "Your own project" in the
[README of safety-proof](../safety-proof/README.md) explains it.

## The checker without `vp-rustc`

**For a crate of yours**, with your own Rust, which has to accept it. rustc writes down its facts, and the verified checker
reads them:

```bash
verified-polonius/scripts/check-crate.sh /path/to/project
```

With `--compare`, the official engine gets the same facts, and the answers and times are compared.

**In a Rust program**, as a replacement for the crate `polonius-engine`. In `Cargo.toml`:

```toml
[dependencies]
verified-polonius = { path = "/path/to/repository/verified-polonius/rust/verified-polonius" }
polonius-engine = "0.13.0"
```

and then `verified_polonius::check(&all_facts, Counts::of(&all_facts))`, with the same `AllFacts` as for the official engine.
Lean has to be on `PATH` while this is built. [smoke.rs](../verified-polonius/rust/verified-polonius/examples/smoke.rs) is a
complete example.

**On files with facts**: `lake build` in `verified-polonius/lean` makes `vpcheck`, which reads the format in
[FORMAT.md](../verified-polonius/docs/FORMAT.md).

## Repeating the tests and measurements

[results/](../results/README.md) says which script made which result. The comment at the beginning of each script describes its
options. Run them from the main folder of the repository, after `verified-polonius/rustc/build.sh`.

**The proofs**, each one to two minutes. They only need Lean:

```bash
verified-polonius/scripts/audit.sh
```

```bash
safety-proof/scripts/audit.sh
```

**The checker**, on random facts, against the official engine:

```bash
verified-polonius/factgen/fuzz.sh
```

**`vp-rustc`**, on seven well-known crates: every function both ways, and errors that are inserted on purpose. With `crates`
instead of `mini`, on 1,289 packages:

```bash
verified-polonius/rustc/compare.sh mini
```

```bash
verified-polonius/rustc/insert-errors.sh mini
```

**On rustc's own tests.** This fetches them (190 MB), counts the programs for Polonius that each compiler accepts, and then
compares everything that the compilers print for all 22,000 tests, which takes about 20 minutes. (Git ignores the folder `rust-tests`.)

```bash
git clone --depth 1 --branch 1.101.0 --filter=blob:none --sparse https://github.com/rust-lang/rust rust-tests
```

```bash
git -C rust-tests sparse-checkout set tests/ui tests/auxiliary
```

```bash
verified-polonius/bench/accepted.sh rust-tests
```

```bash
python3 -I verified-polonius/rustc/compare-ui.py rust-tests verified-polonius-build/vp-rustc/1.101.0/toolchain/bin
```

**Speed.** Close other programs, and repeat a surprising result: single runs differ by up to 5 %.

```bash
verified-polonius/bench/in-rustc.sh
```

```bash
verified-polonius/bench/cargo-check.sh mini
```

```bash
verified-polonius/bench/unusual.sh
```

```bash
verified-polonius/bench/errors.sh mini
```

The exact checker against the official engine needs facts of real crates, which the first line makes:

```bash
verified-polonius/corpus/build.sh mini
```

```bash
verified-polonius/bench/run.sh mini
```

**The safety proof.** First its test programs, in `safety-proof/`:

```bash
(cd safety-proof && lake build)
```

Then `examples.sh`, `link.sh`, `fuzz.sh`, `native.sh` and `against-rustc.sh` in `safety-proof/scripts/`. The last one takes a few
minutes, the others less than one.

## Settings

These environment variables change what the scripts do. None of them has to be set.

| variable | meaning | otherwise |
|---|---|---|
| `VP_SCRATCH` | the folder for everything that is downloaded or built | `verified-polonius-build/` in the repository |
| `VP_LEAN` | the `bin` folder of Lean | `lean-4.29.0-linux/bin` in that folder, or `PATH` |
| `VP_RUST` | the `bin` folder of the Rust that builds the tools (tested with 1.98.1) | `PATH` |
| `VP_RUSTC` | the version of Rust that `vp-rustc` is made from. So far there is only one | `1.101.0` |
| `CC` | the C compiler that links | `cc`, or on Guix `gcc` |
| `JOBS`, `VP_JOBS` | how many compilers or checkers may run at once, in some scripts | |

For settings that belong to your computer, write `export VP_RUST=...` and so on into `verified-polonius-build/local.sh`. The
scripts in `verified-polonius/` read this file, and git ignores it.

The scripts in `safety-proof/scripts/` have two of their own: `LEAN_BIN`, like `VP_LEAN`, and `TOOLCHAIN`, the folder with
`vp-rustc`. They expect everything in `verified-polonius-build/` otherwise, also if `VP_SCRATCH` is set.

## Guix

Programs from elsewhere do not find a C compiler or a linker on Guix System. `guix shell` gives them one:

```bash
guix shell gcc-toolchain rust curl patch xz -- verified-polonius/rustc/build.sh
```

(`rust` is only needed because `build.sh` finds two libraries with its help.) In your own project:

```bash
guix shell gcc-toolchain rust:cargo -- env RUSTC=/path/to/toolchain/bin/vp-rustc CARGO_TARGET_DIR=target/vp \
    CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=gcc cargo check
```

The linker has to be called `gcc`. With `cc`, a compiler from the Rust project uses its own linker, and that one does not find
its libraries there.

## If something fails

| message | reason |
|---|---|
| `lake: command not found` | Lean is missing, or the terminal was opened before elan was installed |
| `linker 'cc' not found` | the C compiler is missing |
| `curl: (22) ... 404`, or a wrong checksum | the download failed. Run the script again; it only fetches what is missing |
| `there is no patch for rustc ...` | `VP_RUSTC` is set to a version that this project does not know |
| cargo says `Finished` at once and shows no errors | it took the results of the other compiler: set `CARGO_TARGET_DIR` |
| `can't find crate for 'std'` | you compile for another target, such as WebAssembly. Only the standard library for x86-64 Linux is there |
| `found crate ... compiled by an incompatible version` | the target folder has files of another Rust version: use a new one |
| `the compiler unexpectedly panicked` | a crash of the compiler. If the released 1.101.0 does not crash on the same code, please open an issue |

## Removing it

Delete the repository folder. If you set `VP_SCRATCH`, delete that folder, too. elan removes itself with `elan self uninstall`.
