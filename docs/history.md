# How this came about

The question at the beginning was whether one can build a borrow checker for Rust that is mathematically verified *and* much
faster. "Faster" meant faster than the official engine of Polonius, which can take minutes for one function. The work was done
by Claude, an AI model, often in several sessions at the same time, from 25 to 29 December 2026.

| | |
|---|---|
| 25 December | The rules of the official engine in Lean, the exact checker, and the proof. An AI session that had not written the rules compared them with the engine |
| 26 December | The checker inside of rustc: first for Rust 1.98.1, then for 1.101.0. Repairs of the facts that rustc prepares. Faster parts of rustc's own borrow checker. The quick check, and the rules of `-Zpolonius=next` |
| 26 and 27 December | Tests with the 20,000 most used packages of crates.io and with the programs from 2,635 bug reports |
| 26 to 29 December | The proof that the rules are enough: first for single functions, then with structs and enums, calls, generic functions, panics, destructors, closures, lists and trees |
| 28 and 29 December | Packages that were slow. The end of a function, and the last hole in the facts for `impl Trait` |

Only the last state is in this repository. The three builds of `vp-rustc` before it accept some wrong programs.

## The ideas behind it

**Most questions have a cheap answer that is good enough.** The official engine computes everything that follows from the
rules, for each lifetime at each place. Hardly any of that is ever needed. The exact checker first asks coarser questions that
can only err on the safe side. These settle most loans, and only the rest is decided exactly. That alone made it about 200
times as fast as the engine.

**Verifying is easier than computing.** Then the checker was so fast that it hardly mattered any more. What took time was
writing down the facts for it. But rustc already knows an answer before Polonius starts: that of the default borrow checker,
which is nearly always enough. So rustc now writes down that answer, and the quick check verifies it. It settles 99.98 % of
all functions.

**Replace one step, keep the rest.** `vp-rustc` is the released compiler with one of its queries replaced. So it needs a minute
to build, its messages are those of rustc, and what it prints can be compared with the released compiler, line by line.

**A test has to be able to fail.** Every test was also tried on versions that were broken on purpose: 124 of the checker, 491 of
the rules, 34 of the facts in the safety proof, and 11 of its model of the machine. A test that notices none of them is worth
nothing.

## What went wrong

* The facts from which the checker starts had holes, and some of our repairs were wrong or incomplete.
  [guarantees.md](guarantees.md#what-went-wrong-so-far) has the story. All of these mistakes were in parts without a proof.
* The first quick check said no to some large functions without need. Then the exact checker had to do all the work, and
  packages like `wesl` took more than twice as long as with Rust itself. There were several reasons, among them closures that
  need something from the function around them, and functions with more than 32 lifetimes. Now the proof covers both.
* Earlier builds crashed on some wrong programs, because rustc could not explain an error that followed only from a repaired
  fact. Now the message names the mistake behind it.
* Tests on real packages look impressive and say little about safety. None of the 20,000 packages showed the hole that
  mattered most. It was found by asking, for each borrow, what rustc's own code looks for at the end of a function, and
  whether the facts say the same.
