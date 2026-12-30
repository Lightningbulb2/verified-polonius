# Is `lean/VP/Spec.lean` what the official engine does?

The theorems of the project are about the rules in [`Spec.lean`](../../verified-polonius/lean/VP/Spec.lean). This is the
report of a separate AI session that had not written that file and compared it with `Algorithm::Naive` of
`polonius-engine` 0.13.0. It is shortened, and otherwise as written. **Result: no difference**, neither in the reading nor
in 18.5 million test inputs.

The report was made on 2026-12-25, on an earlier revision of the file. The second point under "Differences found" was fixed.
Since then the file has got one more table, `subset_everywhere`, for the compact form of the input: with the
definition `SubsetBase`, which rule 1 for `Subset` now reads in place of `subset_base`, and with one line in
`Facts.WF`. No other rule has changed. Where the new table is empty, `SubsetBase` is `subset_base`, and the rules
are those examined here. Where it is not, `check_written_out` in `lean/VP/Check.lean` proves that the answer is
right for the same function with all rows written out, and there the table is empty.

**The tests were repeated on 2026-12-29 with the present file**, again without a difference:

| | what it does |
|---|---|
| `differ/` | reads the rules from `Spec.lean`, evaluates them, and compares the result with the official engine |
| `small-inputs.txt` | 1,500,000 tiny random inputs, errors and all intermediate relations |
| `larger-inputs.txt` | 60,000 inputs with 10 to 39 points |
| `all-tiny-inputs.txt` | every input of five tiny shapes, 16,908,288 |
| `changed-rules.txt` | 491 small changes to the rules: which of them change an error on some input? |
| `other-algorithms.txt` | the official algorithms `DatafrogOpt` and `Hybrid` against `Naive` (see "Differences found") |

```bash
source verified-polonius/scripts/env.sh; cd results/rules-check/differ; cargo build --release
```

```bash
"$CARGO_TARGET_DIR/release/differ" ../../../verified-polonius/lean/VP/Spec.lean diff 1 1500000 8
```

In place of `diff 1 1500000 8` (the seed, the number of inputs, and how many threads): `medium 1 60000 8`,
`mutants 3 120000 8`, `variants 1 1000000 8`, or `all live 8`, with `init`, `drop`, `loans` or `closure` in place of `live`.

The report also speaks of proofs and of an evaluator in Lean. They belong to the earlier revision and are not in this
repository.

## 1. Rules
"Fired" is the number of inputs, of 1,500,000, where the rule derived something (base / recursive). "Matters" is the number, of 120,000, where dropping the rule changes a reported error.

| Rule | Official source | Verdict | Fired | Matters |
|---|---|---|---|---|
| AncestorPath | initialization.rs:52, 70-74 | same | 1,259,838 / 881,895 | 14,473 / 0 (redundant) |
| PathMovedAt | :55, 80-82 | same | 1,260,414 / 766,608 | 38,936 / 9,593 |
| PathAssignedAt | :58, 88-90 | same | 1,260,355 / 766,335 | 4,992 / 1,142 |
| PathAccessedAt | :61, 97-99 | same | 1,259,550 / 765,358 | 38,888 / 10,720 |
| PathBeginsWithVar | :64, 104-108 | same | 1,265,515 / 825,347 | 1,299 / 73 |
| PathMaybeInitializedOnExit | :153, 163-170; `!moved` at the edge's target | same | 1,260,355 / 788,455 | 1,299 / 290 |
| PathMaybeUninitializedOnExit | :156, 176-183; `!assigned` at the target | same | 1,260,414 / 789,072 | 38,888 / 9,167 |
| VarMaybePartlyInitializedOnExit | :188-192 | same | 917,299 | – |
| VarMaybePartlyInitializedOnEntry | liveness.rs:63-67 | same | 704,200 | – |
| MoveError | initialization.rs:198-206 | same | 488,642 | – |
| VarLiveOnEntry | liveness.rs:58, 101-108; `!defined` at the source | same | 1,260,207 / 799,401 | 7,907 / 1,736 |
| VarDropLiveOnEntry | :72-76, 115-123; `!defined` and init-on-exit at the source | same | 341,584 / 250,776 | 1,299 / 402 |
| CfgNode, OriginLiveOnEntry | mod.rs:203-213, liveness.rs:82-95, 157-170 | same | 1,366,153; 1,366,440 | drop 1,299, use 7,907, universal 26,623 |
| Subset (rules 1-3) | naive.rs:97, 141-145, 154-162 | same | 1,265,024 / trans 941,833 / step 653,135 | 17,482 / 2,163 / 8,891 |
| OriginContainsLoanOnEntry (rules 4-6) | :103, 171-175, 184-192; `!killed` at the source, liveness at the target | same | 1,260,100 / 650,876 / 591,992 | 41,103 / 2,113 / 14,844 |
| LoanLiveAt (rule 7) | :200-204 | same | 892,561 | – |
| LoanError (rule 8) | :218-222; `loan_invalidated_at` is flipped in mod.rs:232-237 | same | 510,775 | – |
| KnownPlaceholderSubset | mod.rs:426-450 | same | 1,246,185 / 670,513 | 3,147 / 85 |
| SubsetError (rule 9) | naive.rs:234-247 | same | 193,741 | – |

- All 18 input relations have the column order of `facts.rs`. Neither side has an extra rule.
- `Naive` has no early exit and drops no error relation; stopping after move errors is only a FIXME (mod.rs:180-182).
- The vendored crates are identical to the published ones; their checksums equal those in rustc's `Cargo.lock`.

## 2. Tuples with equal origins
Deleting them cannot change an error.
- Transitivity through `(a,a,p)` returns the other premise.
- Rule 3 keeps the origin pair, and rule 5 with `(o,o,p)` adds nothing.
- Rule 9 requires different origins.

`Sanity.lean` proves this without `sorry`. 884,949 of the 1.5 million inputs had such a tuple.

## 3. Negation
It is only applied to inputs (`var_defined_at`, `loan_killed_at`) or to finished relations (`path_moved_at`, `path_assigned_at`, the closure of `known_placeholder_subset`). The inductive reading is right.

## 4. Encoding and output
- **Encoding:** it matches the real memory of `Vec<(u32,u32,u32)>` on x86_64 with rustc 1.98.1. Rust does not promise tuple field order: `(u32, NonZeroU32, u32)` has offsets 4, 0, 8 here. This does no harm, because `rust/verified-polonius/src/lib.rs` copies column by column. I compared its order with `Ffi.lean` for all 18 relations.
- **Output:** `Output.Correct` is an "if and only if" for all three kinds of errors. It says nothing about order or repeated rows; the official lists are sorted without duplicates.
- **rustc 1.98.1 (source read, not run):** it uses only `errors_at` (put in a bit set) and `subset_errors` (sorted and deduplicated by rustc). It never reads Polonius's `move_errors`. Nothing it uses to decide on an error is left out.

## 5. Is the promise meaningful?
Yes. I proved these in Lean without `sorry`:
- Any table content is well-formed if the counts are large enough, so `WF` never excludes a table.
- A checker that always returns `none` breaks the promise, and so does one that always returns "no errors".
- One concrete input has a loan, a subset and a move error.

The statements depend on 96 project constants, all from `Spec.lean`, and on no axiom. Counts that are too small can only lead to `none`, never to a wrong answer.

## Differences found
None between `Spec.lean` and `Naive`. Two things nearby:
1. **rustc's default algorithm is `Hybrid`, not `Naive`.** They differ if `placeholder` facts are missing. With `universal_region [0,1]`, `subset_base [(0,1,3)]` and no `placeholder` rows, `Naive` and the specification report subset error `(0,1,3)`; `Hybrid` reports nothing. This happened on 45,877 of 2,000,000 inputs with random placeholder facts, and on 0 of 2,000,000 with placeholder facts as rustc emits them. `DatafrogOpt` never differed.
2. **`Counts::of` in the Rust wrapper computes `id + 1`,** which overflows for id `u32::MAX`. By reading only: a panic in debug builds, a count that is too small in release builds. rustc's ids end at `0xFFFF_FF00`, so it cannot happen there.

## Tests
All with 0 mismatches.

| Test | Inputs |
|---|---|
| Direct evaluators vs `Naive`, tiny random inputs, errors and all intermediate relations the engine can dump | 1,520,000 |
| Same, every input of five tiny domains | 16,908,288 |
| Same, 10-39 points, ids spread over all of `u32` | 60,600 |
| Naive evaluator proved equal to `Spec.lean` in Lean, and the compiled `check`, vs `Naive` | 602,000 |
| Same, plus stray trailing bytes, counts too small and long runs in `subset_base`; current tree | 390,000 |
| Same, with the finished `Rows.lean` | 390,000 |

- **Not empty:** the 1.5 million inputs gave 716,318 loan, 771,495 move and 604,538 subset errors; 29,694 inputs had all three kinds.
- **Sensitive:** I made 491 one-point changes to the rules (premise dropped, negation flipped, column swapped and so on). 477 were detected. The other 14 are equivalent definitions; I argued that by hand, not in Lean.
- **`check`:** it never gave a wrong answer and never refused a well-formed input.

## Not checked
- rustc running with this replacement, and the Lean and C compilers and runtime (covered only by the tests above).
- Functions with more than about 40 points, big-endian or 32-bit machines.
- Whether Polonius's own rules are right.
- That the specification equals `Naive` on all inputs cannot be proved. It rests on the reading and these tests, and I consider it settled.
