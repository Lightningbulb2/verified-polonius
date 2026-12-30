# Working on the project

[usage.md](usage.md) says how to get the tools and how to build `vp-rustc`. This page is for changes.

## Where to change what

| If you want to change | look at | and read |
|---|---|---|
| how the checker computes its answer | [lean/VP/](../verified-polonius/lean/VP) | [DESIGN.md](../verified-polonius/docs/DESIGN.md), [PROOF.md](../verified-polonius/docs/PROOF.md) |
| what rustc tells the checker, or a repair of the facts | [rustc/src/](../verified-polonius/rustc/src), [borrowck.patch](../verified-polonius/rustc/1.101.0/borrowck.patch) | [rustc/README.md](../verified-polonius/rustc/README.md) |
| what the core language can do | [Lang.lean](../safety-proof/Safety/Lang.lean) and nearly everything else in `Safety/` | [NOTES.md](../safety-proof/NOTES.md) |
| how functions are translated for the safety proof | [extract/](../safety-proof/extract) | "Real functions" in the [README](../safety-proof/README.md) |

## Rules for the proofs

* No `sorry`, no axioms beyond Lean's three standard ones, and nothing that puts other code in the place of the proved code.
  The audits enforce this.
* The definitions (`Spec.lean`, `Alpha.lean`, `Outline.lean`, `Lang.lean`, `Facts.lean`, `Generic.lean`) are what others have to
  read and believe. Keep them short, without algorithms, and with the source of each rule. A change there needs a reason that
  you can write down, and a test against the original.
* A stronger check needs no trust, only a proof. So if something can be checked while the program runs, that is better than an
  assumption.
* Proofs cost no time when the checker runs, but nearly everything else does. Measure with `vpcheck FILE.vpb --repeat 9` before
  and after.

## What to test after a change

All paths are relative to the repository. The times are for a computer with 16 cores.

| after a change to | run | time |
|---|---|---|
| anything in `lean/VP` | `verified-polonius/scripts/audit.sh` | 1 to 2 min |
| the exact checker | `verified-polonius/factgen/fuzz.sh` and `verified-polonius/bench/run.sh` | 1 min each |
| rustc's part | `verified-polonius/rustc/build.sh`, then `rustc/test.py` with the new `vp-rustc` | 1 min |
| | `verified-polonius/rustc/compare.sh crates`: every function of 1,289 packages both ways | 3 min |
| | `verified-polonius/rustc/compare-ui.py`: all of rustc's own tests | 20 min |
| the facts, or `fast_visit.rs` | also `verified-polonius/rustc/insert-errors.sh crates` with each of `borrows`, `ends` and `lifetimes` | 4 min each |
| | `safety-proof/scripts/against-rustc.sh`: the messages against the rules as they are written in Lean | 3 min |
| speed | `verified-polonius/bench/in-rustc.sh`, `bench/cargo-check.sh`, `bench/bad-cases.sh` | 2 min each |
| anything in `Safety/` | `safety-proof/scripts/audit.sh` | 1 min |
| the language, or the facts in `Facts.lean` | `safety-proof/scripts/` `fuzz.sh`, `against-rustc.sh`, `native.sh`, `examples.sh`, `link.sh` | 6 min |

If the optimizer's counts (`borrowck.profdata`) do not fit the code any more, rustc warns while it builds.
`verified-polonius/rustc/profile.sh` makes them again.

**A new test program** for `vp-rustc` goes into [rustc/tests/](../verified-polonius/rustc/tests). Every line where an error has to
be found ends in `//~ ERROR` and a part of the message; everything else in the file has to be accepted.

**Before you rely on a test, break something** and see whether it notices. `factgen/broken/hunt.py` does this for the
checker, `safety-proof/scripts/fuzz.sh` for the facts and the checks of the safety proof.

## Moving to another version of Rust

`rustc_borrowck` changes with every release, and the patch changes much of it. A new version needs:

1. a folder like [rustc/1.101.0/](../verified-polonius/rustc/1.101.0) with an adapted `borrowck.patch` and the checksums of the
   three downloads (`SHA256SUMS`), and `VP_RUSTC` set to its name;
2. changes in [rustc/src/](../verified-polonius/rustc/src) where rustc's own interfaces are different;
3. a look at each of the eleven repairs in [rustc/README.md](../verified-polonius/rustc/README.md): some of them may be in the new
   release already;
4. a comparison of [Alpha.lean](../verified-polonius/lean/VP/Alpha.lean) with the new rules of `-Zpolonius=next`;
5. `profile.sh`, and then all tests above.

For `safety-proof`, compare [Facts.lean](../safety-proof/Safety/Facts.lean) with the new compiler by `against-rustc.sh`, and
adapt [extract/](../safety-proof/extract).

## Open ends

* The largest test, with thousands of packages from crates.io, was done with earlier builds. This one was tried on 1,289
  packages ([results/](../results/README.md)).
* No person who knows rustc's borrow checker has read the definitions and the changes to rustc.
* A borrow of a `#[thread_local]` variable can be returned from a function. Every compiler accepts this, the released one too.
  (The feature is unstable.)
* What the core language lacks is listed at the end of [NOTES.md](../safety-proof/NOTES.md), with first ideas for
  `mem::swap`, `Cell` and `Rc`.
