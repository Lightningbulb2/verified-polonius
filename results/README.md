# Results

What the tests and measurements printed, so that you can compare it with what the documentation says. Paths of temporary
folders were taken out, some files got a heading, and some have fewer columns or lines than what was printed. In two files,
the numbers of libraries and of inserted errors were corrected afterwards, and the files say how. Nothing else was changed.

The tables say which script made a file. How to run the scripts: [docs/usage.md](../docs/usage.md#repeating-the-tests-and-measurements).

## The proofs

| | |
|---|---|
| [proof-audit.txt](proof-audit.txt) | `verified-polonius/scripts/audit.sh`: the checker follows the rules |
| [safety-proof/audit.txt](safety-proof/audit.txt) | `safety-proof/scripts/audit.sh`: programs without errors are safe |

## `vp-rustc`

| | |
|---|---|
| [accepted.txt](accepted.txt) | `bench/accepted.sh`: how many of rustc's own programs for Polonius does each compiler accept? |
| [speed.txt](speed.txt) | times of borrow checking and of `cargo check`: medians of several runs. The work for each library |
| [unusual-programs.txt](unusual-programs.txt) | `bench/unusual.sh`: the work for 48 programs with very large functions, each as it is and with six kinds of mistakes |
| [speed-errors.txt](speed-errors.txt) | `bench/errors.sh crates`: the work for real libraries with a mistake in every second place where that is possible |
| [speed-per-crate.txt](speed-per-crate.txt) | `bench/in-rustc.sh`: borrow checking of each well-known crate, in all modes, also with the official engine |
| [repairs.txt](repairs.txt) | `rustc/test.py`: the tests for our repairs, with `vp-rustc` and with all modes of the released compiler |
| [compare-ui.txt](compare-ui.txt), [compare-lines.txt](compare-lines.txt) | `rustc/compare-ui.py`: all of rustc's own tests with several compilers. Which programs do they accept, and in which lines do they find errors? |
| [compare-crates.txt](compare-crates.txt) | `rustc/compare.sh crates`: every function of 1,289 packages, checked in the fast way and in the usual one |
| [many-packages.txt](many-packages.txt) | the 20,000 most used packages: do both compilers say the same about them, and how much work does each one take? |
| [compare-wrong-programs.txt](compare-wrong-programs.txt) | the same for rustc's own tests, and for real libraries with inserted errors |
| [inserted-errors.txt](inserted-errors.txt) | `rustc/insert-errors.sh crates`: errors inserted into real libraries. Do both compilers find them? |
| [bug-reports.txt](bug-reports.txt) | programs from 2,635 bug reports of the Rust project: where do the compilers disagree, and who is right? |
| [random-functions.txt](random-functions.txt) | random functions with many ways to end, against `-Zpolonius=next` and against the same functions written in another way |

## The exact checker by itself

These are about the program that finds the errors, outside of rustc.

| | |
|---|---|
| [benchmark.txt](exact-checker/benchmark.txt) | `bench/run.sh`: against the official engine |
| [random-tests-seed-*.txt](exact-checker) | `factgen/fuzz.sh`: random facts, valid and malformed |
| [all-tiny-inputs.txt](exact-checker/all-tiny-inputs.txt) | all inputs of some tiny shapes |
| [four-evaluators.txt](exact-checker/four-evaluators.txt) | the three official algorithms and our own simple evaluator |
| [broken-checkers-tests.txt](exact-checker/broken-checkers-tests.txt), [broken-checkers-proofs.txt](exact-checker/broken-checkers-proofs.txt) | `factgen/broken/hunt.py`: 125 checkers that were broken on purpose. Do the tests notice, and does Lean? |
| [changed-rules.txt](exact-checker/changed-rules.txt) | the same for changes to the rules |
| [library-tests.txt](exact-checker/library-tests.txt) | `cargo test` in `rust/verified-polonius` |

## The rules

[rules-check/](rules-check/README.md): are the rules that everything is proved about really those of the official engine? The report
of an independent comparison, with the program that did it.

## The safety proof

| | |
|---|---|
| [fuzz.txt](safety-proof/fuzz.txt) | `scripts/fuzz.sh`: 80,000 random programs run in the model. No accepted one goes wrong |
| [wrong-definitions.txt](safety-proof/wrong-definitions.txt) | the same with 79 wrong versions of the definitions. Is there an accepted program then that goes wrong? |
| [native.txt](safety-proof/native.txt) | `scripts/native.sh`: does the model do the same as the real machine? |
| [against-rustc.txt](safety-proof/against-rustc.txt) | `scripts/against-rustc.sh`: are the facts and errors those of rustc? |
| [examples.txt](safety-proof/examples.txt) | `scripts/examples.sh`: small programs with the real compilers |
| [link.txt](safety-proof/link.txt) | `scripts/link.sh`: whole programs to which the theorem applies |
| [real-functions.txt](safety-proof/real-functions.txt) | `scripts/real-crates.sh`: to how many functions of real crates does the theorem apply, and what do the others need? |
| [mir-shape.txt](safety-proof/mir-shape.txt) | `scripts/mir-shape.sh`: do real crates look as the theorem takes it for granted? |
