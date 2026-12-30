# How the parts fit together

The project has two halves. The first one is a program that checks borrows, and a proof that it follows the rules of Polonius.
The second one is a proof that these rules are enough to keep a program safe.

If words like *loan* or *fact* are new to you, read [background.md](background.md) first, or look into the
[glossary](glossary.md).

## The way of a function through `vp-rustc`

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 500, "rankSpacing": 35}}}%%
flowchart TD
    source["Rust source"] --> rustc["rustc, as released: parsing, types, MIR"]
    rustc --> types["rustc's type check of the MIR: relations between lifetimes,<br>and where each one matters"]
    types --> outline["outline of the function (quick.rs)"]
    outline --> quick(["quick check (proved)"])
    quick -->|"yes: nearly all functions"| done["no errors"]
    quick -->|"yes, except for some suspects"| facts["facts about a few statements around each suspect"]
    facts --> exact(["exact checker for both rule sets (proved)"])
    exact -->|"nothing found"| done
    exact -->|"errors"| messages["rustc's own code makes the messages"]
```

`vp-rustc` loads the compiler as the Rust project released it, and replaces a single step, the query `mir_borrowck`. All
other steps, and all messages, are those of rustc.

**The quick check.** Nearly all code that a compiler sees is correct. So rustc does not write down facts from which somebody
computes the answer. It writes down the answer: for each lifetime the places where it matters, for each loan the places where
it can be used. That is the *outline*, a list of numbers. The quick check goes through it once and verifies that nothing is
missing. That is much less work than computing it, and the proof says: if the check is satisfied, then the function has no
errors by the official rules. If it is not satisfied, that means nothing yet.

**The exact checker.** Sometimes an access seems to be in conflict with a loan. That is so in every function with a
borrow error, and in some correct ones. Then the quick check proves that everything else is fine: if there is any error,
it is one of these *suspects*. For each of them, rustc writes down facts about an *excerpt* of the function: the loan, a
way from there to the access, and the way on to where the reference is used next. If the exact checker finds the error
there, then that settles the matter, because an error in an excerpt is one in the function. For the accesses that are
left, it gets everything that their loans can reach. From that, it finds exactly the errors that the rules define: first
by the official rules, then, only for the accesses that these forbid, by the rules of `-Zpolonius=next`. What both
forbid is an error.

**Closures.** A closure can need a relation between two lifetimes that only the function around it can prove. Then the quick
check accepts it *under conditions*, and rustc checks these conditions in the function around it. If there is an error
anywhere, all of this is forgotten and done once more with the exact checker, which knows more precisely what a closure
needs.

[verified-polonius/rustc/README.md](../verified-polonius/rustc/README.md) describes the changes to rustc in detail, and
[DESIGN.md](../verified-polonius/docs/DESIGN.md) how the two checks work and why they are fast.

## From Lean to a part of rustc

The checker is written in Lean, a programming language in which you can also prove things about programs. There is no second
version of it: the function that the theorems are about is the one that runs.

```mermaid
flowchart LR
    lean["lean/VP/*.lean<br>checker and proofs"] -->|"Lean checks the proofs,<br>and compiles to C"| lib["static library"]
    lib --> crate["Rust crate<br>rust/verified-polonius"]
    shim["capi/vp_shim.c<br>passes tables in and out"] --> crate
    crate --> borrowck["rustc_borrowck of Rust 1.101.0<br>+ borrowck.patch + rustc/src"]
    borrowck --> vp["vp-rustc"]
    release["official rustc 1.101.0<br>(downloaded)"] --> vp
```

[build.sh](../verified-polonius/rustc/build.sh) does all of this. It downloads the released compiler with its libraries and
sources, compiles one of rustc's crates once more with the changes, and links it with the rest of the released compiler. So
it takes a minute, and not the hours that it takes to build a compiler from nothing.

## What the proofs connect

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 500, "rankSpacing": 35}}}%%
flowchart TD
    code["the functions of a program in Rust"] -->|"rustc describes them: tested, not proved"| given["facts, or an outline"]
    given -->|"proved: check_correct, accept_sound, checkBoth_correct"| answer["the answer of the checker: no errors"]
    rules["the rules: Spec.lean, Alpha.lean"] --- answer
    answer -->|"proved: rustc_safe"| safe["the program never goes wrong"]
    lang["a core of Rust, and what running it does: Lang.lean"] --- safe
```

The two halves meet in the rules. The first proof says that the checker's answer is what the rules define. The second one says
that programs without errors by these rules are safe. It uses the first one, so its last theorem speaks about the answer of
the very checker that runs in `vp-rustc`.

For the second proof there is a small language with everything that matters for borrow checking
([Lang.lean](../safety-proof/Safety/Lang.lean)). A tool translates real functions from rustc into this language
([extract/](../safety-proof/extract)), and a verified program finds out whether the theorem applies to them. The theorem is
only about programs in the small language; [guarantees.md](guarantees.md) says what that leaves out.

## The folders

### verified-polonius/

| | |
|---|---|
| [lean/](../verified-polonius/lean) | the checker and its proof, 15,000 lines of Lean. [PROOF.md](../verified-polonius/docs/PROOF.md) is the guide |
| [rustc/](../verified-polonius/rustc) | the patch for rustc 1.101.0, the new files, the script that builds `vp-rustc`, and its tests |
| [rust/](../verified-polonius/rust/verified-polonius), [capi/](../verified-polonius/capi) | the interface for Rust and C. You can use the checker as a library, too |
| [bench/](../verified-polonius/bench) | measurements: against the official engine, inside of rustc, and with `cargo check` |
| [factgen/](../verified-polonius/factgen) | random tests: invents facts and compares the checker with the official engine and with a simple evaluator |
| [corpus/](../verified-polonius/corpus) | collects the facts of real packages, for tests and measurements |
| [harness/](../verified-polonius/harness) | tools for files with facts; [FORMAT.md](../verified-polonius/docs/FORMAT.md) describes them |
| [scripts/](../verified-polonius/scripts) | the audit of the proof; the checker for a crate of yours, outside of rustc |
| [vendor/](../verified-polonius/vendor) | the official engine and the three crates that it needs, unchanged |

### safety-proof/

| | |
|---|---|
| [Safety/](../safety-proof/Safety) | the language, the theorem and its proof, 15,800 lines of Lean. The table in its [README](../safety-proof/README.md) says what is in which file |
| [Testing/](../safety-proof/Testing) | tests of the definitions: random programs, compared with rustc and with real runs |
| [extract/](../safety-proof/extract) | the tool that translates functions from rustc into the language, 2,000 lines of Rust |
| [scripts/](../safety-proof/scripts) | the audit, the tests, and `check-project.sh`, which applies the theorem to a cargo project of yours |

`safety-proof` uses the Lean files of `verified-polonius/lean` through links in `safety-proof/deps/vp`. If you copy one of the
two folders alone, the other one will be missing.

### results/ and verified-polonius-build/

[results/](../results/README.md) has what the tests and measurements printed. `verified-polonius-build/` is where the scripts
put everything that they download or build; git ignores its contents.
