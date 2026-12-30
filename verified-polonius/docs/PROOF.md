# Reading the proof

The proof is about 15,000 lines of Lean 4, code included, and uses nothing but Lean's own library.
`scripts/audit.sh` checks all of it again.

## Where to start

1. [Spec.lean](../lean/VP/Spec.lean): the rules, and what a correct answer is. The theorems are only
   worth as much as this file. It contains no algorithm.
2. [Check.lean](../lean/VP/Check.lean): the checker, twenty lines that call the stages, and the three
   main theorems.
3. [Outline.lean](../lean/VP/Outline.lean): what the quick check assumes about its input, and what a condition is.
   Its theorem, `accept_sound` in [QuickScope.lean](../lean/VP/QuickScope.lean), is only worth as much as this file.
4. [Alpha.lean](../lean/VP/Alpha.lean): the rules of `-Zpolonius=next`. The theorem for both rule sets together is
   `checkBoth_correct` in [AlphaCheck.lean](../lean/VP/AlphaCheck.lean). [Split.lean](../lean/VP/Split.lean) joins it
   with the quick check: only what this suspects can be wrong (`suspected`), and an excerpt or a part of the function is
   enough to find out (`errors_confirmed`, `errors_correct`).
5. [DESIGN.md](DESIGN.md): how the stages work and why they miss nothing.
6. [Theory.lean](../lean/VP/Theory.lean): the arguments of the design as theorems about the rules.

## The files

Each file uses only what the theorems of the files before it say, not how they are proved.

| file | code | what is proved |
|---|---|---|
| `Spec.lean` | | nothing: these are the definitions |
| `Sanity.lean` | | evidence that `Spec.lean` means what it should; the checker does not need it |
| `Prim.lean` | arrays that never fail, lists of rows by key | what they contain |
| `Theory.lean` | | the filters lose no error; each relation of the rules is a reachability problem |
| `Word.lean` | sets of 63 items in a number | what each loop does to each bit |
| `Rows.lean` | reading the raw tables | the result is exactly the rows; `none` means an id out of range |
| `Subsets.lean` | pairs that hold everywhere and rows of `subset_base`, taken together | what they are read as; that pairs mean the same as the rows they stand for; that other facts about loans change nothing for the rest |
| `Fixpoint.lean` | one loop for all reachability problems, and a faster one for long chains | a bit is set exactly where it can be reached; the loops end |
| `Paths.lean` | facts about a path, applied to everything below it | a path is marked at a point exactly if it, or one above it, has a row there |
| `Moves.lean` | stage M | exactly the move errors |
| `Live.lean` | which loans or slots belong to a live origin | exactly those |
| `Filter.lean` | stages S and L | no error is missed, and every flagged access is a real one |
| `Solve.lean` | the solver | the least table closed under its rules; it ends |
| `Compress.lean` | | the solver's table on slots says the same as the rules on origins |
| `Slots.lean` | giving origins slots | origins present at the same point have different slots |
| `Init.lean` | the solver's input | all chains of rows at a point between present origins |
| `Exact.lean` | the exact stage | exactly the errors among those the filters listed |
| `Check.lean` | `check` | `check_correct`, `check_written_out`, `check_total` |
| `Alpha.lean` | | nothing: the definitions of the other rule set |
| `AlphaSanity.lean` | | evidence that `Alpha.lean` means what it should; `check` and `accept` do not need it |
| `AlphaCheck.lean` | `checkBoth`: which illegal accesses are also illegal for alpha | `checkBoth_correct`, `checkBoth_total` |
| `Outline.lean` | | nothing: what an outline is, and what has to be true of it |
| `Quick.lean` | `accept`, the quick check | only that every access to memory is in bounds, and that the loops end |
| `QuickRead.lean` | | what the reads of the quick check mean |
| `QuickRegions.lean` | | the constraints hold; every undeclared relation between universal regions is a condition |
| `QuickFlow.lean` | | a set of locations that the check accepts is not left by control flow |
| `QuickLive.lean` | | wherever a loan is live, its region matters |
| `QuickScope.lean` | | no illegal access; `accept_sound`, and `no_errors` if conditions are not allowed |
| `Excerpt.lean` | | what an excerpt is; errors in it are errors of the function, also if an edge stands for a way where nothing happens |
| `Part.lean` | | what the part is that some loans can get to; the accesses that it mentions are errors there if they are errors of the function |
| `Split.lean` | | the answer for a function that the quick check does not accept: only what it suspects can be wrong (`suspected`), and that is wrong if the exact checker finds it in an excerpt (`error_confirmed`, `errors_confirmed`, `relations_confirmed`) or in a part (`errors_correct`, `relations_correct`) |
| `OutlineTest.lean` | `describes`, for `outlinetest` | `describes_sound`: what it accepts describes the function. `describes_iff`: and it accepts every outline that does, if each path belongs to one variable, as in all facts of rustc |

`Ffi.lean`, `QuickFfi.lean` and `Bundle.lean` pass tables in and the answer out. They are not covered by the
theorems.

## Names that come up everywhere

* `r.Has x y`: the table `r` has the row `(x, y)`, read from its bytes.
* `rd a i` is `a[i]`, or 0 if there is no such entry. `wr a i v` changes nothing in that case.
* `(rd x p).testBit b = true`: item `b` is in the set stored for point `p`.
* `Reach seed adj expand enter y`: `y` can be reached from a `seed` along `adj`, leaving only what
  satisfies `expand` and entering only what satisfies `enter`. All searches are instances of it.
* `Cell n r T p a b`: in the table `T` of the solver, row `a` at point `p` has column `b`.
* `c.Describes f`: the outline `c` belongs to the function with the facts `f`, and leaves nothing out.
* `f.Only S f'`: `f'` are the facts `f`, but with only the loans in `S`.
* `c.Condition a b`: according to the outline `c`, universal region `a` has to outlive `b`, but this is not known.
* `c.Matters r k`: the outline says that region `r` matters at location `k`, which is at the points `2k` and `2k+1`.
* `f_some` and `f_none`: what it means that the function `f` returned a result, or gave up.

## Rules for changes

* `Spec.lean` changes only if it disagrees with the official engine, or if the input gets another form.
  In that case a theorem has to say that the form makes no difference, as `check_written_out` does.
* No `sorry`, no axiom beyond Lean's three standard ones, nothing that replaces proved code by other
  code (`implemented_by`, `extern`, `csimp`, `native_decide`, ..). `scripts/audit.sh` enforces this.
* Proof arguments in the code cost nothing, because they are erased. Almost anything else in a hot
  loop does: measure before and after with `vpcheck FILE.vpb --repeat 9`.
