# Test data

Facts written by rustc 1.98.1 (`-Znll-facts`) and packed into bundles of the compact form
(`docs/FORMAT.md`): one file for a collection, or a folder with one for each package (`crates`). None of
the data is part of the project; the scripts make it again.

| collection | functions | rows for the official engine | compact | what | made by |
|---|---|---|---|---|---|
| `mini` | 8,585 | 20.8 million | 3.2 million | seven well-known crates: memchr, miniz_oxide, regex-automata, regex-syntax, ttf-parser, weezl, winnow | `build.sh mini` |
| `crates` | 914,941 | 6.5 billion | 0.4 billion | 1,279 packages from crates.io: 306 popular ones and what they depend on, exact versions in `crates/Cargo.lock` | `build.sh crates` |
| `ui` | 16,098 | 5.7 million | 2.3 million | rustc's own tests for the borrow checker and its surroundings (`tests/ui`), most of them meant to fail | `ui.py`, then `pack --compact` |

A function is a body that rustc borrow-checks: also a closure, an async block, a constant.

* `build.sh crates` needs network access, about an hour of a fast machine and 75 GB of scratch
  space, of which it keeps 3.4 GB. Ten packages have no facts because rustc failed to write them; the
  script lists them when it is done. In `libc` and `oxc_*` (six packages) rustc crashes over a statement
  that this part of it does not expect (`ConstEvalCounter`, which `vp-rustc` handles); others
  have paths that are too long for the file system. Packages from the lock file that are for other
  systems are missing, too.
* `ui.py` needs a checkout of the Rust repository at the version of the compiler. The tests are
  compiled, never run. Dumps that repeat an earlier one of the same function are dropped.
* `rustc-facts.sh` is the compiler wrapper that both `build.sh` and `scripts/check-crate.sh` use.
* `baseline.sh` measures all four algorithms of the official engine and compares their answers;
  `report.py` turns that into tables. For a comparison with this checker use `bench/`.

## Errors in code that compiles

All of `crates` compiles, and yet both engines find something in 21,750 of its functions. rustc does
not turn every row of the answer into an error message (`rustc_borrowck` in 1.98.1):

* **Undeclared lifetime relations**, 14,557 functions. All of them are closures, async bodies and
  inline constants. There rustc passes the relation on to the enclosing function instead of reporting
  it (`try_propagate_universal_region_error`).
* **Possibly uninitialized paths**, 7,104 functions. rustc never reads this part of the answer; it
  has an analysis of its own for moves.
* **Conflicting accesses**, 532 functions. rustc takes them as candidates and checks each access
  again, with one more exception than the facts know: a two-phase borrow may be reserved while
  shared borrows of the same place are live (`check_access_for_conflict`). That leaves two functions that
  rustc rejects with `-Zpolonius=legacy`, in `hashbrown` 0.17.2 and `ariadne` 0.6.0. There the facts are
  wrong: they say that a borrow is still in use when it is not ([rustc/README.md](../rustc/README.md)
  has the details and the repair).
