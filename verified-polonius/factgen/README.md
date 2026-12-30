# factgen: tests that try to break the checker

The proofs in `lean/` show that the checker follows the rules in `lean/VP/Spec.lean`. They cannot
show that these rules are the ones the official engine follows, that the compiled program does what
the Lean code says, or that nobody proved something too weak. This directory looks for such mistakes:

* it makes up borrow-check facts, nasty ones on purpose;
* it runs the official `Naive` algorithm on them, whose answer counts as right, and compares it with
  the official `DatafrogOpt` and `Hybrid`, with an evaluator of its own (`oracle`) and with the Lean
  checker;
* it breaks the evaluator and the checker on purpose and looks whether that gets noticed.

**Result:** the Lean checker, the oracle and `DatafrogOpt` have given the same answers as `Naive` on
every input so far. `Hybrid` misses errors on some inputs that rustc never produces
([below](#hybrid-misses-some-subset-errors)).

## Running it

```sh
factgen/fuzz.sh                          # builds everything, then tests for about a minute
factgen/fuzz.sh --seed 7 --seconds 600   # other functions, for longer
```

Then this goes through all inputs of a small shape (see below), 8,388,608 in less than a minute:

```sh
source scripts/env.sh
"$VP_SCRATCH/target-gen/release/fuzz" run --kinds exh1 --count 8388608 --checker "$VP_SCRATCH/fuzz-work/vpraw"
```

It ends with status 0 if nothing was wrong. Otherwise it prints the smallest input it could find
for each kind of failure, with the right answer and what each program said. Everything it builds
goes to `$VP_SCRATCH`; at most 8 processes run, with low priority and a memory limit.

The programs by themselves (`cargo build --release` after `source scripts/env.sh`):

| command | what it does |
|---|---|
| `gen <kind> --seed N --count K [-o x.vpb]` | writes generated functions as a bundle, or as text with `--text` |
| `oracle x.vpb --results x.res` | evaluates a bundle straight from the rules |
| `selfcheck run <kind> --seed N --count K` | compares the three official algorithms and the oracle |
| `selfcheck file x.vpb` | the same for the functions of a bundle, or of a text file |
| `selfcheck scenarios` | 26 well-known Rust examples whose answers were worked out by hand |
| `selfcheck mutants` | which kinds of input notice which mistake in the oracle |
| `fuzz run`, `fuzz evolve`, `fuzz bundles` | the three stages of `fuzz.sh` |
| `fuzz one <kind>:<seed>:<index>`, `fuzz file x.txt` | one function, every program, answers printed |
| `broken/hunt.py tests`, `broken/hunt.py proofs` | is a broken Lean checker noticed, by the tests and by Lean? |
| `repro/hybrid.sh`, `repro/limits.sh` | the findings below, reproduced |

`hunt.py` needs the tools that `scripts/env.sh` finds and the fuzzer that `fuzz.sh` builds:

```bash
source scripts/env.sh
python3 -I factgen/broken/hunt.py tests lean "$VP_SCRATCH/hunt" "$VP_SCRATCH/target-gen/release/fuzz"
python3 -I factgen/broken/hunt.py proofs lean "$VP_SCRATCH/hunt-proofs"
```

A function is fixed by its kind, seed and index, on every machine. Only `fuzz evolve` depends on
timing.

`oracle` is meant to be obviously right, not fast: hash sets, and every rule repeated until nothing
changes. It shares no code with the engines. Where the comments in the official source leave
something open, it does what the official code does: a region is never an undeclared subset of itself;
universal regions are live only at points that occur in `cfg_edge`; `placeholder` plays no part.

`vpraw/` builds three programs from the C code that Lean generated for the checker. All read functions
from a pipe, which is much faster than going through files: `vpraw` has the very object files of
`vpcheck`; `vpraw-checked` stops at any access outside an array; `vpraw-cov` counts the branches that
ran. `vpcheck` itself gets every fourth batch.

## Kinds of input

| kind | what it is |
|---|---|
| `tiny` | up to 4 points, 3 origins and 2 loans, densely filled. Best at finding a wrong rule |
| `raw` | random relations of every odd shape: duplicates, self-loops, unreachable points, points outside the control flow, subset cycles, cyclic path trees, loans issued twice or never, missing `placeholder` facts, empty tables, zero points |
| `mir` | random programs in a small MIR, with the facts rustc would emit for them |
| `exh1` … `exh8` | every input of a small fixed shape, 2^21 to 2^23 each: loans and kills; subsets through a dying origin; declared subsets; variables; path trees; straight-line code; tables of subsets; pairs that hold everywhere beside rows |
| `fz-mix` | `tiny`, `raw` and `mir`, renumbered, shuffled, with repeated rows and unused ids |
| `fz-line` | straight code with jumps into the middle, paths assigned, moved and used close together |
| `fz-rows` | `subset_base` pairs at all points, all but one, twice, or out of order |
| `fz-slots` | many origins that come and go, few or more than 63 at the same point |
| `fz-wide` | about 63 or 126 paths, variables, loans or origins at a time |
| `fz-many` | about 63, 126 or 189 items in one numbering, each of which changes the answer by itself; several groups of 63 loans; more than 63 slots with few relations that meet where branches join |
| `bad` | valid functions with something broken: ids out of range, wrong counts, tables cut off in the middle of a row |

The `fz-` kinds aim at the design of the checker, which packs items into words of 63 bits.

The checker also reads a compact form, in which a pair of origins in the table `subset_everywhere` stands for a
row of `subset_base` at every point ([docs/FORMAT.md](../docs/FORMAT.md)). In 60% of the random functions of every
kind, the last step (`src/pairs.rs`) puts pairs there: those that had a row at every point, and in some functions
others as well, up to a hundred. The official engine and the oracle get these rows written out.

For malformed input the expectation is: an answer is exactly right for the complete rows that are there;
a refusal is allowed only if some id is out of range.

## What was run

On 2026-12-25 with the finished checker, all without a disagreement, crash or hang:

* **4 405 750 random functions** in two runs of `fuzz.sh --seconds 240` (seeds 2 and 3). Each went to `Naive` and
  the checker; 1 432 952 also to `vpraw-checked`, 1 054 191 to `vpcheck` itself, 252 451 to the oracle. The same runs
  tried 36 191 evolved functions and 35 554 damaged bundle files.
* **60 817 408 functions of `exh1` to `exh8`**, that is, all there are.
* `selfcheck`, official algorithms and oracle: 7 000 000 `tiny`, 1 000 000 `raw`, 64 000 `mir` and 194 000 `fz-` functions,
  and all 8 388 608 of `exh8`; the only differences are those of `Hybrid` described below.

Earlier versions of the checker, most of them without the compact form, went through 15 million random functions,
633 000 evolved ones and `exh1` to `exh7`. The tests never found a wrong answer there, either.

The random functions were not trivial. The last three columns are about those that also ran in
the counting build (every fourth):

| kind | functions | loan errors | subset errors | move errors | no error | refused | > 63 paths | loan stage | exact stage |
|---|---|---|---|---|---|---|---|---|---|
| `tiny` | 1 128 704 | 32% | 17% | 20% | 50% | – | 0% | 55% | 41% |
| `raw` | 828 608 | 38% | 21% | 23% | 40% | – | 0% | 73% | 52% |
| `mir` | 109 967 | 53% | 21% | 15% | 33% | – | 0% | 80% | 63% |
| `fz-mix` | 520 922 | 31% | 16% | 19% | 50% | – | 5% | 58% | 41% |
| `fz-line` | 107 136 | 17% | 0% | 82% | 15% | – | 83% | 42% | 17% |
| `fz-rows` | 869 952 | 49% | 21% | 0% | 42% | – | 0% | 63% | 59% |
| `fz-slots` | 226 912 | 64% | 12% | 0% | 33% | – | 0% | 84% | 82% |
| `fz-wide` | 70 416 | 62% | 51% | 59% | 5% | – | 27% | 77% | 86% |
| `fz-many` | 101 116 | 62% | 40% | 11% | 14% | – | 7% | 72% | 80% |
| `bad` | 442 017 | 39% | 16% | 20% | 39% | 59% | 12% | 34% | 18% |
| all | 4 405 750 | 40% | 19% | 17% | 42% | 6% | 4% | 61% | 48% |

Of `bad`, 319 775 functions had an id out of range; 259 999 were refused, rightly, and the others answered,
rightly. Of the 1 101 435 functions in the counting build, so many had exactly this number of

| | 62 | 63 | 64 | 65 | 126 | 127 | 128 | 129 |
|---|---|---|---|---|---|---|---|---|
| points | 1 217 | 149 | 1 125 | 183 | 360 | 376 | 271 | 50 |
| origins | 3 664 | 3 951 | 4 127 | 4 336 | 3 846 | 4 142 | 4 312 | 1 062 |
| loans | 1 041 | 1 143 | 1 303 | 1 259 | 1 061 | 1 622 | 1 223 | 639 |
| variables | 4 175 | 4 379 | 4 198 | 4 263 | 4 140 | 4 141 | 4 163 | 285 |
| paths | 312 | 400 | 493 | 506 | 394 | 465 | 469 | 191 |
| universal origins | 579 | 575 | 629 | 591 | 613 | 650 | 617 | 21 |
| origins in the exact stage | 364 | 365 | 434 | 401 | 87 | 195 | 172 | 139 |
| slots | 152 | 137 | 249 | 228 | 35 | 128 | 126 | 122 |

and so many had

* no error: 41.6%
* 10 to 99 errors: 10.0%
* 100 errors or more: 1.3%
* a table with a row twice: 73.0%
* a point that is its own successor: 28.1%
* a point not reachable from the first: 22.2%
* loans or subsets at a point without edges: 27.3%
* universal origin without any other fact: 0.8%
* universal origin without `placeholder`: 7.7%
* loan killed where it is issued: 24.1%
* loan issued more than once: 37.8%
* rows of a subset at every point but one: 9.4%
* a pair that holds everywhere: 41.9%
* a pair that holds everywhere and has rows as well: 13.5%
* path assigned and moved at one point: 17.1%

All kinds together ran 500 of the 743 branches in the C code of the checker. The other 243 were read
one by one. They belong to array accesses that turn out to be in range, to comparisons that cannot fail, to
variants for shared data that Lean generates, to code for tables larger than a machine index can address,
which cannot exist, and to tables with 2^32 rows or more, which were not tested.

## Hybrid misses some subset errors

`factgen/repro/hybrid.sh` shows it. The smallest input:

```
function hybrid-missing-placeholder points=1 origins=2 loans=0 vars=0 paths=0
  universal_region(0)
  universal_region(1)
  subset_base(1, 0, 0)
end
```

Region 1 flows into region 0 and nobody declared that. `Naive`, `DatafrogOpt`, the oracle and the Lean
checker report `S 0 1 0`; `Hybrid` reports nothing.

**Why.** `Hybrid` first runs a pre-pass without regard to points and stops if that suspects nothing
(`vendor/polonius-engine/src/output/mod.rs:304-323`). The pre-pass suspects region 1 only if a
`placeholder` loan of region 1 arrives in region 0 and region 0 is not known to contain that loan
(`location_insensitive.rs:105-120`). Here region 1 has no such loan. The same happens if both regions
share one placeholder loan: region 0 then "knows" it already. `Naive` and `DatafrogOpt` never look at
`placeholder`.

**When** (from reading the source; the last sentence was also tested). An undeclared subset `(a, b)` is overlooked exactly if every placeholder loan of `a` (possibly
none) also belongs to `b` or to a region declared to flow into `b`. `Hybrid` differs from `Naive`
exactly if all subset errors of the function are overlooked and the pre-pass suspects nothing else.
Loan errors and move errors are never missed. If every universal region has a placeholder loan that no
other region has, there is no difference: `selfcheck`
found none on 1 240 779 functions with subset errors of that sort.

**Does it matter for Rust?** No. rustc gives every universal region a placeholder loan of its own
(`emit_universal_region_facts`, `compiler/rustc_borrowck/src/polonius/legacy/mod.rs`), and
`repro/placeholders.py` found no exception in 124 271 functions extracted from real crates and from
rustc's tests.

## Limits of the checker

`factgen/repro/limits.sh` shows both. The answers are right, but:

* **Time.** The checker goes through the list of edges in the given order until nothing changes. If the
  edges of a long straight line are listed backwards, every pass gets only one step further: for 10 000 points
  that is 1.5 s instead of 0.01 s, and four times that for 20 000. `Naive` needs 0.02 s in any order.
  Real functions are not like that: of 804 946 functions from crates.io, half need at most 3 passes and 99.9% at
  most 15. The most is 877 (`from_str` in `num-format`, a `match` on a long list of strings with 10 554 points). That takes 40 ms,
  and `Hybrid` 5.9 s. The solver of the exact stage never needed more than 9.
* **Memory** grows with the *declared* number of ids, not with those in use. A tiny function that
  declares 10 million points takes 1.5 GB, with 10 million loans 0.4 GB. When memory runs
  out, the program stops with a message and without an answer.

## Do the tests notice mistakes?

### In the rules

`selfcheck mutants` changes one rule of the oracle at a time. The numbers say which function was the
first to show the difference and what share of all functions does. `exh` lists the exhaustive
families that show it.

Of 54 real mistakes `tiny` notices 54, `raw` 54 and `mir` 44.

| mutant | `tiny` | `raw` | `mir` | `exh` |
|---|---|---|---|---|
| `NoKill`: loans are never killed | 17 (2.3%) | 4 (9.6%) | 6 (24.4%) | 1, 2, 8 |
| `KillAtTarget`: a kill at the target of an edge stops the loan, not one at its source | 152 (3.1%) | 4 (8.9%) | 10 (5.7%) | 1, 2, 8 |
| `LoansFlowBackward`: loans propagate against the cfg edges | 14 (15.5%) | 2 (26.4%) | 1 (44.9%) | 1, 2, 3, 8 |
| `LoanFlowIgnoresLiveness`: loans propagate into origins that are dead at the target | 428 (0.5%) | 193 (2.5%) | 4 (1.1%) | 1, 2, 3, 8 |
| `LoanLiveIgnoresLiveness`: a loan is live as soon as any origin holds it, dead or not | 2 (20.0%) | 12 (13.7%) | – | 1, 2, 3, 4, 5, 8 |
| `NoLoanThroughSubset`: loans do not flow along subsets | 24 (2.0%) | 11 (3.2%) | 1 (38.2%) | 1, 2, 3, 8 |
| `LoansNotAlongEdges`: loans never leave the point where they were issued | 5 (14.9%) | 2 (22.9%) | 1 (38.2%) | 1, 2, 3, 8 |
| `KillHidesError`: a loan is not reported at a point where it is killed | 17 (5.8%) | 3 (10.0%) | – | 1, 2, 8 |
| `KillSparesFreshLoan`: a kill does not stop a loan issued at the same point | 17 (1.9%) | 6 (6.9%) | 10 (5.7%) | 1, 2, 8 |
| `IssueNeedsLiveOrigin`: a loan issued into an origin that is dead there is lost | 24 (2.6%) | 11 (3.4%) | 1 (38.2%) | 1, 2, 3, 8 |
| `LoanFlowNeedsLiveTarget`: loans flow along subsets only into origins that are live there | 256 (0.1%) | 1334 (0.1%) | 4 (27.9%) | 1, 2, 3, 8 |
| `LocationInsensitive`: every subset_base tuple holds at every point | 18 (6.9%) | 4 (18.6%) | 4 (21.2%) | 1, 2, 3, 8 |
| `BackEdgesIgnored`: subsets and loans do not follow cfg edges to earlier points | 13 (5.5%) | 4 (7.6%) | 1 (22.4%) | 1, 2, 3, 8 |
| `NoSubsetTransitivity`: subsets are not closed transitively at a point | 36 (3.6%) | 4 (8.7%) | 12 (19.3%) | 2, 3, 8 |
| `TransitivityNeedsLiveMiddle`: no transitivity through an origin that is dead at the point | 248 (0.9%) | 32 (2.5%) | 12 (15.8%) | 2, 3, 8 |
| `SubsetsNotAlongEdges`: subsets never propagate along the cfg | 36 (6.2%) | 1 (13.1%) | 12 (14.8%) | 1, 2, 3, 8 |
| `SubsetsFlowBackward`: subsets propagate against the cfg edges | 36 (6.2%) | 1 (14.1%) | 12 (18.9%) | 1, 2, 3, 8 |
| `SubsetIgnoresLiveness1`: a subset propagates even if origin1 is dead at the target | 64 (0.3%) | 67 (2.1%) | 130 (1.1%) | 1, 2, 3, 8 |
| `SubsetIgnoresLiveness2`: a subset propagates even if origin2 is dead at the target | 196 (0.1%) | 123 (1.2%) | 288 (0.3%) | 1, 2, 3, 8 |
| `SubsetNeedsLiveAtSource`: a subset propagates only if both origins are live at the source too | 4535 (rare) | 858 (0.1%) | 20 (5.5%) | 1, 2, 3, 8 |
| `PairsIgnored`: pairs of `subset_everywhere` hold nowhere | 16 (7.1%) | 6 (7.8%) | 12 (17.1%) | 8 |
| `PairsReversed`: pairs of `subset_everywhere` are read backwards | 16 (5.9%) | 6 (7.3%) | 12 (11.7%) | 8 |
| `PairsNeedControlFlow`: pairs of `subset_everywhere` hold only at points with an edge | 16 (3.1%) | 32 (2.6%) | – | 8 |
| `PairsAtFirstPoint`: pairs of `subset_everywhere` hold only at the first point | 16 (1.8%) | 32 (4.2%) | 12 (10.5%) | 8 |
| `PairsReplaceRows`: a pair in `subset_everywhere` makes the table `subset_base` count as empty | 24 (2.7%) | 6 (5.3%) | 4 (24.0%) | 8 |
| `KnownNotTransitive`: declared subsets are not closed transitively | 522 (0.5%) | 389 (0.4%) | 414 (0.1%) | 3 |
| `KnownReversed`: a declared `a: b` allows b <= a instead of a <= b | 18 (3.5%) | 4 (5.8%) | 2 (28.3%) | 3, 8 |
| `KnownSymmetric`: a declared `a: b` allows both directions | 18 (2.7%) | 29 (4.2%) | 12 (13.4%) | 3 |
| `ReflexiveSubsetError`: a universal region that is a subset of itself is an error | 5 (29.2%) | 1 (27.8%) | 1 (93.0%) | 3, 8 |
| `SubsetErrorNeedsPlaceholderFact`: universal regions without a `placeholder` fact are skipped | 69 (2.5%) | 1 (5.5%) | – | 8 |
| `SubsetErrorOnlyFirstUniversal`: origin2 of a subset error need not be universal | 24 (7.6%) | 2 (22.6%) | 1 (97.1%) | 3, 8 |
| `UniversalNotLive`: universal regions are not kept live | 5 (16.6%) | 1 (22.1%) | 12 (21.1%) | 3, 8 |
| `UniversalLiveEverywhere`: universal regions are live at all points, not only cfg nodes | 19 (5.4%) | 12 (1.9%) | – | 3, 8 |
| `UniversalLiveAtSourcesOnly`: universal regions are live at sources of cfg edges only | 36 (8.1%) | 1 (12.9%) | 12 (14.4%) | 3, 8 |
| `DefinitionIgnored`: a definition does not end the liveness of a variable | 63 (2.1%) | 20 (3.3%) | 4 (4.8%) | 1, 2, 3, 4, 8 |
| `DefinitionAtTarget`: a definition at the target of an edge ends liveness, not at its source | 590 (0.1%) | 5 (2.0%) | 55 (0.9%) | 4 |
| `DefinitionBeatsUse`: a variable used and defined at one point is not live there | 25 (10.3%) | 5 (7.9%) | 55 (0.9%) | 1, 2, 3, 4, 8 |
| `LivenessIgnoresBackEdges`: liveness does not follow cfg edges to earlier points | 329 (0.2%) | 162 (1.0%) | 110 (2.9%) | 4 |
| `DropIgnoresInitialization`: a drop makes a variable live even if it is certainly moved | 127 (1.9%) | 141 (1.7%) | – | 4, 5 |
| `DropUsesInitOnExit`: a drop looks at initialization on exit of its own point, not on entry | 127 (0.2%) | 220 (0.2%) | – | 4, 5 |
| `DropFlowIgnoresInitialization`: drop-liveness flows back through points where the variable is uninitialized | 9151 (rare) | 1256 (0.1%) | 1790 (rare) | 4 |
| `DropIgnoresDefinition`: drop-liveness flows back through definitions | 63 (rare) | 20 (0.4%) | 3702 (rare) | 4 |
| `DropUsesUseOrigins`: a drop touches the origins of a use | 163 (0.3%) | 333 (0.6%) | 921 (0.1%) | 4, 5 |
| `UseUsesDropOrigins`: a use touches only the origins of a drop | 49 (8.2%) | 5 (10.9%) | 4 (30.8%) | 1, 2, 3, 4, 8 |
| `MoveOnlyExactPath`: moving a path does not move its children | 30 (3.2%) | 7 (8.7%) | 1553 (rare) | 4, 5 |
| `AssignOnlyExactPath`: assigning a path does not initialize its children | 24 (0.3%) | 2 (1.8%) | 7 (2.1%) | 4, 5 |
| `AccessOnlyExactPath`: accessing a path does not access its children | 14 (3.6%) | 7 (8.9%) | 1553 (rare) | – |
| `OnlyDirectChildren`: operations reach children but not grandchildren | 78 (0.6%) | 7 (4.4%) | – | 5 |
| `VarOnlyRootPath`: a variable is initialized only through its root path | 3438 (rare) | 658 (0.1%) | – | 4, 5 |
| `MoveErrorUsesOwnExit`: a move error looks at the exit of the accessing point, not of its predecessors | 9 (23.0%) | 7 (16.1%) | 4 (60.5%) | 4, 5 |
| `AssignDoesNotReinitialize`: an assignment does not stop a path from being uninitialized | 24 (2.1%) | 2 (4.1%) | 2 (83.9%) | 4 |
| `MoveDoesNotDeinitialize`: a move does not stop a path from being initialized | 9151 (rare) | 1422 (rare) | 1790 (rare) | 4 |
| `InitIgnoresBackEdges`: initialization does not follow cfg edges to earlier points | 113 (1.6%) | 113 (2.0%) | 52 (3.3%) | 4 |
| `MoveAtSource`: a move at the source of an edge stops initialization, not one at its target | 7604 (rare) | 1422 (rare) | – | 4 |
| `AncestorsNotClosed`: `ancestor_path` holds only direct parents | – | – | – | – |

`AncestorsNotClosed` cannot be noticed because it changes nothing: the operations on paths are closed
under "child of" anyway. What `mir` misses needs facts that its miniature programs never have, such as
paths more than one level deep, a region without a placeholder loan, or a loan killed at the very
point where it is invalidated. `tiny` and `raw` have all of these.

### In the checker

`broken/mutants.py` has 124 small changes that break the Lean checker. "First noticed by" says how
many functions of which kind it took (the three quickest); the last column is the first place where
Lean rejects the changed checker if proofs are on. The unchanged checker passes both. That Lean rejects
a change means that the proofs do not go through any more. A theorem that said too little would let some
of these pass.

The tests notice 124 of 124, and Lean rejects all of them: 117 in a theorem, 7 in a definition that
contains proofs itself. By kind: `tiny` 73, `raw` 81, `mir` 55, `fz-mix` 89, `fz-line` 58, `fz-rows` 68,
`fz-slots` 83, `fz-wide` 111, `fz-many` 110, `bad` 118.

At first the tests missed five of them. Four (`loan-tables-earlier`, `loan-tables-stale`,
`solve-empty-first-word`, `solve-sum-first-word`) are in code for more than 63 loans or slots, although every
branch there had run; the last two generators of `fz-many` were added for that. The fifth, `pairs-range`,
overlooks an invalid id in a pair, which shows only if other rows use the same id; `bad` now makes such input.

| mutant | first noticed by | rejected in |
|---|---|---|
| `word-64-items`: groups of 64 items, although only 63 have a bit | `fz-many` 1, `fz-slots` 2, `fz-wide` 2 | `testBit_pow2` |
| `word-62-bits`: the last item of a full group has no bit | `fz-many` 1, `fz-slots` 2, `fz-wide` 2 | `testBit_pow2` |
| `word-unit-drops-last`: the last item of every group is lost | `fz-many` 1, `fz-wide` 1, `mir` 1 | `testBit_unitBits` |
| `word-image-cache`: the cached image belongs to another word | `fz-line` 3, `fz-mix` 3, `fz-wide` 5 | `testBit_orImage` |
| `flow-self-loop`: no second pass when the point read last has changed | `fz-wide` 5, `fz-slots` 9, `fz-line` 11 | `flowGo_done` |
| `flow-one-pass`: forward flow stops after one pass over the edges | `fz-many` 1, `mir` 1, `fz-line` 2 | `flowGo_done` |
| `flowback-low`: backward flow: no second pass when the point read last has changed | `fz-many` 37, `fz-line` 41, `bad` 110 | `flowBackGo_done` |
| `flowback-one-pass`: backward flow stops after one pass | `mir` 1, `fz-mix` 3, `fz-many` 9 | `flowBackGo_steps` |
| `moves-jumps-ignored`: code that is jumped into counts as straight | `fz-line` 19, `fz-wide` 28, `fz-many` 108 | `heads_spec` |
| `moves-self-loop-straight`: a self-loop counts as straight code | `fz-wide` 46, `fz-many` 160, `fz-line` 683 | `of_starts_eq_zero` |
| `moves-same-point`: a move at the point of the assignment is taken for an earlier one | `fz-line` 15, `fz-many` 16, `fz-wide` 20 | `flags?_some` |
| `moves-limit-late`: an access right after the move is cleared | `bad` 14, `fz-many` 16, `fz-wide` 20 | `flags?_some` |
| `moves-at-assignment`: an access at the assignment itself is cleared | `fz-wide` 1, `fz-line` 9, `fz-many` 16 | `flags?_some` |
| `moves-head`: the assignment may be just before the straight code | `fz-wide` 1, `fz-line` 11, `bad` 38 | `flags?_some` |
| `moves-never`: a path that is only moved before it is assigned counts as never moved | `fz-wide` 1, `fz-line` 14, `fz-many` 16 | `flags?_some` |
| `moves-tree-parents`: a path with children is treated like one without | `fz-mix` 2 703, `raw` 11 487 | `flags?_some` |
| `moves-tree-children`: a path with a parent is treated like one without | `fz-mix` 905, `bad` 1 723, `raw` 12 611 | `flags?_some` |
| `moves-tree-access`: accessing a path no longer flags its descendants | `fz-wide` 3, `fz-mix` 431, `fz-many` 562 | `flags?_some` |
| `moves-64-direct`: 64 paths in one word | `fz-wide` 24, `fz-line` 144, `fz-many` 372 | `errors?_some` |
| `moves-skip-between-groups`: one path between two groups is forgotten | `fz-wide` 19, `fz-many` 44, `bad` 1 405 | `chunks?_some` |
| `moves-report-source`: the access is looked up at the wrong end of the edge | `fz-line` 2, `tiny` 2, `mir` 3 | `mem_reportAll` |
| `moves-assign-before`: an assignment takes effect one edge late | `fz-line` 2, `raw` 2, `tiny` 3 | `chunk?_some` |
| `live-no-kill`: definitions do not end liveness | `fz-slots` 1, `fz-many` 3, `mir` 4 | `useChunk?_some` |
| `live-def-kills-use`: a variable used and defined at one point is not live there | `fz-slots` 1, `fz-mix` 2, `fz-many` 3 | `useChunk?_some` |
| `live-skip-between-groups`: one variable between two groups is forgotten | `fz-wide` 471, `fz-many` 968 | `loops_use` |
| `live-drop-exit`: a drop needs the variable initialized after it, not before | `fz-line` 5, `fz-many` 17, `fz-mix` 19 | `dropChunk?_some` |
| `live-drop-anywhere`: drop-liveness goes on through points where the variable is moved | `fz-line` 4, `fz-many` 17, `bad` 417 | `dropChunk?_some` |
| `live-drop-moves`: moving a variable leaves it initialized | `fz-line` 12, `fz-many` 17, `bad` 417 | `initChunk?_some` |
| `live-drop-assign`: assignments initialize nothing | `fz-line` 3, `fz-many` 17, `fz-wide` 43 | `initChunk?_some` |
| `live-drop-children`: fields do not count as parts of their variable | `fz-line` 23, `fz-many` 26, `fz-mix` 597 | `dropChunk?_some` |
| `live-drop-skip-between-groups`: one dropped variable between two groups is forgotten | `fz-many` 17 | `loops_drop` |
| `live-init-skip-between-groups`: one path between two groups is forgotten | `fz-many` 46 | `loops_init` |
| `live-universal-source`: universal origins are not live at exits | `fz-many` 1, `fz-slots` 1, `raw` 1 | `testBit_orNodes_from` |
| `live-universal-everywhere`: universal origins are live at points outside the control flow as well | `fz-mix` 7, `raw` 12, `fz-slots` 18 | `image?_some` |
| `subset-two-universals`: two universal origins are too few to look at | `fz-many` 4, `fz-rows` 7, `raw` 9 | `subsets?_some` |
| `subset-any-first`: only the first universal origin is looked at | `fz-many` 1, `raw` 1, `fz-wide` 2 | `anyPair_false` |
| `subset-known-direct`: known subsets are not transitive | `fz-wide` 3, `fz-rows` 9, `fz-many` 15 | `mem_subsetChunk?` |
| `subset-known-reverse`: known subsets are read backwards | `fz-rows` 2, `mir` 2, `fz-wide` 3 | `mem_subsetChunk?` |
| `subset-skip-between-groups`: one universal origin between two groups is forgotten | `fz-many` 1, `fz-wide` 23, `bad` 52 | `subsetChunks?_chunked` |
| `loan-kill-at-target`: a kill takes effect one edge early | `fz-slots` 1, `fz-wide` 2, `raw` 4 | `mem_loanChunk?` |
| `loan-skip-between-groups`: one loan between two groups is forgotten | `fz-slots` 2, `fz-wide` 2, `fz-many` 9 | `mem_loanChunks?` |
| `loan-static-direct`: only the origin a loan is issued in is thought to hold it | `fz-slots` 1, `fz-wide` 1, `mir` 1 | `mem_loanChunk?` |
| `loan-tables-bit`: in the tables for several groups, a loan has the bit of its neighbour | `fz-slots` 2, `fz-wide` 2, `fz-many` 9 | `tables?_some` |
| `loan-tables-start`: the last loan of a group is entered into the table of the next one | `fz-slots` 2, `fz-wide` 2, `fz-many` 9 | `tables?_some` |
| `loan-tables-earlier`: loans of earlier groups are taken for the first loan of this one | `fz-many` 190, `bad` 997 | `tables?_some` |
| `loan-tables-stale`: the next tables are made one group late | `fz-many` 28, `bad` 997 | `mem_loanChunks?` |
| `loan-tables-offset`: every group reads the first table | `fz-slots` 2, `fz-wide` 2, `fz-many` 9 | `mem_loanChunks?` |
| `loan-tables-first-point`: invalidations at point 0 raise no suspicion | `fz-wide` 2, `fz-many` 14, `bad` 52 | `testBit_common` |
| `loan-tables-not-read`: a loan is reported where it is live, invalidated or not | `fz-slots` 2, `fz-wide` 2, `fz-many` 9 | `mem_pointsOf` |
| `rows-skip4-one-more`: a fast scan jumps over the first row of the next pair | `fz-wide` 59, `fz-rows` 2 126, `fz-mix` 2 438 | `skip4_run` |
| `rows-skip4-past-end`: a fast scan reads beyond the last row | `fz-rows` 11, `raw` 21, `fz-wide` 22 | `static?` |
| `rows-skip1-half`: rows with the same first origin are taken for the same pair | `mir` 188, `tiny` 263, `fz-wide` 309 | `skip1_run` |
| `rows-run-any-points`: any n rows of a pair count as all points | `fz-wide` 3, `fz-many` 61, `fz-mix` 343 | `fullRun_run` |
| `rows-run-misses-last`: all points but the last count as all points | `fz-wide` 3, `fz-many` 5, `tiny` 24 | `fullRun_run` |
| `rows-run-past-end`: looking for a complete run goes on after the last row | `fz-wide` 1, `fz-mix` 4, `fz-many` 5 | `fullRun` |
| `rows-skip4-second`: a fast scan jumps over the first row of the next pair | `fz-wide` 45, `fz-slots` 133, `mir` 246 | `skip4_run` |
| `rows-skip4-first`: the same, one row earlier | `fz-wide` 3, `fz-slots` 133, `fz-mix` 220 | `skip4_run` |
| `rows-run-start`: a run may begin at any point | `raw` 25, `bad` 815, `fz-wide` 1 191 | `baseGo` |
| `rows-run-one-more`: the row after a complete run is lost | `fz-wide` 7, `mir` 27, `bad` 52 | `baseGo` |
| `rows-partial-row`: an incomplete last row is read, beyond the end of the table | `bad` 3 | `fold?` |
| `rows-partial-row3`: the same in tables with three columns | `bad` 28 | `fold?` |
| `rows-partial-edge`: the same in tables of edges | `bad` 76 | `edges?` |
| `rows-range-edges`: an edge to a point just out of range is accepted | `bad` 4 | `edgesGo_eq` |
| `rows-refuses-last`: the last origin is refused as out of range | `fz-many` 1, `fz-rows` 1, `raw` 1 | `go_eq` |
| `rows-empty`: a table with one row of three columns counts as empty | `mir` 1, `fz-line` 3, `fz-mix` 4 | `isEmpty_iff` |
| `rows-self-pair`: pairs of neighbours are skipped instead of pairs of equals | `fz-many` 1, `raw` 1, `mir` 4 | `staticGo_answer` |
| `rows-static-forgets-pairs`: the rows of `subset_base` replace the pairs that hold everywhere, instead of joining them | `fz-many` 1, `fz-wide` 2, `fz-mix` 4 | `static?_answer` |
| `rows-base-forgets-pairs`: the same in the exact stage | `fz-many` 1, `fz-wide` 2, `fz-mix` 4 | `base?_answer` |
| `pairs-no-suspicion`: pairs raise no suspicion | `fz-many` 1, `fz-wide` 2, `fz-mix` 4 | `static?_some` |
| `pairs-not-exact`: the exact stage does not see pairs | `fz-many` 1, `fz-wide` 2, `fz-mix` 4 | `base?_some` |
| `pairs-wrong-number`: the exact stage takes an origin for its number | `fz-many` 1, `fz-wide` 2, `mir` 4 | `base?_some` |
| `pairs-reversed`: pairs are read backwards | `fz-many` 1, `fz-rows` 2, `fz-wide` 2 | `everywhere?_some` |
| `pairs-first-origin`: pairs that begin with the first origin are lost | `fz-many` 2, `fz-line` 5, `fz-rows` 6 | `everywhere?_some` |
| `pairs-neighbours`: pairs of neighbours are skipped instead of pairs of equals | `fz-many` 2, `fz-wide` 2, `fz-line` 5 | `everywhere?_some` |
| `pairs-range`: a pair with an origin just out of range is accepted | `bad` 666 | `everywhere?_some` |
| `pairs-one-point`: pairs are ignored in a function with one point | `fz-mix` 9, `bad` 11, `fz-wide` 33 | `everywhere?_some` |
| `pairs-hide-rows`: where there are pairs, the rows of `subset_base` raise no suspicion | `fz-many` 1, `fz-wide` 1, `fz-slots` 3 | `static?_some` |
| `slots-ignore-taken`: seats are not marked as taken | `fz-many` 1, `fz-slots` 1, `raw` 1 | `colorAll_seated` |
| `slots-universal-present`: universal origins have a seat only where they are live | `fz-wide` 3, `fz-many` 4, `fz-mix` 9 | `slots?_upto` |
| `slots-about-to-be-live`: an origin about to be live has no seat yet | `fz-slots` 1, `fz-many` 3, `mir` 3 | `slots?_upto` |
| `slots-groups-clash`: a new group does not see the seats taken by the earlier ones | `fz-many` 1, `fz-wide` 2, `bad` 57 | `slots?_upto` |
| `slots-count`: the number of slots is one too small | `fz-many` 1, `raw` 2, `fz-line` 3 | `colorAll_seated` |
| `slots-live-of-first-group`: liveness of later groups goes to the slots of the first | `fz-many` 1, `fz-wide` 2, `bad` 57 | `slots?_upto` |
| `slots-first-group-only`: origins of later groups are mistaken for the first ones | `fz-many` 1, `fz-wide` 2, `bad` 57 | `foldPresent_push` |
| `init-issue-skipped`: a loan issued where no subset begins is lost | `fz-slots` 2, `raw` 2, `fz-line` 3 | `initRows_upto` |
| `init-base-skipped`: subsets are ignored at points without a new loan | `fz-slots` 1, `raw` 1, `fz-many` 5 | `initRows_upto` |
| `init-edges-stay`: subsets of one point hold at all later ones | `fz-many` 1, `fz-slots` 1, `fz-wide` 1 | `initRows_upto` |
| `init-issue-overwrites`: a loan issued into two origins at once goes only into one | `fz-slots` 1, `fz-wide` 5, `fz-rows` 20 | `initRows_upto` |
| `init-not-transitive`: origins without a seat do not pass anything on | `mir` 1, `fz-many` 4, `fz-wide` 7 | `initRows_upto` |
| `init-only-itself`: an origin's row starts with nothing but the origin itself | `fz-many` 1, `fz-slots` 1, `raw` 1 | `initRows_upto` |
| `init-not-cleared`: what origins reach at one point stays for the next | `fz-slots` 1, `fz-wide` 1, `fz-many` 10 | `initRows_upto` |
| `init-sources-stay`: the same, for origins without a seat | `fz-slots` 1, `fz-wide` 1, `fz-many` 10 | `initRows_upto` |
| `init-present-stay`: the same, for origins without a subset at the point | `fz-slots` 2, `fz-line` 30, `fz-rows` 402 | `initRows_upto` |
| `init-last-decides`: only the last origin decides whether a point can be skipped | `fz-many` 1, `fz-wide` 2, `bad` 57 | `initRows_upto` |
| `init-earlier-parts`: origins of an earlier part are taken for some of this one | `fz-many` 1, `fz-wide` 2, `bad` 89 | `asks_bitsOf` |
| `init-last-part`: the last part is missing | `fz-many` 1, `fz-wide` 2, `bad` 57 | `initialParts_eq` |
| `init-same-part`: every part after the first is the second one | `fz-many` 11, `fz-wide` 58, `bad` 576 | `append_tables` |
| `solve-no-successors`: a change at a point does not reach its successors | `fz-many` 1, `mir` 1, `fz-wide` 2 | `pass_spec` |
| `solve-one-pass`: the solver stops after one pass | `fz-many` 1, `mir` 1, `fz-wide` 2 | `loop_spec` |
| `solve-no-closure`: a row that gets new columns does not get what these contain | `fz-many` 1, `fz-slots` 1, `fz-wide` 2 | `has_addRow` |
| `solve-no-absorb`: rows that contain a row do not get what is added to it | `fz-many` 1, `fz-slots` 3, `mir` 3 | `has_addRow` |
| `solve-loan-rows-open`: the same, for the row of the last loan only | `mir` 3, `fz-many` 27, `fz-slots` 27 | `has_addRow` |
| `solve-always-copy`: rows that flow in are not combined with those present | `fz-many` 1, `fz-wide` 6, `fz-slots` 19 | `visit_spec` |
| `solve-empty-first-word`: rows without one of the first 63 columns count as empty | `fz-many` 1 125 | `visit_spec` |
| `solve-add-first-word`: columns after the first 63 are mistaken for the first ones | `fz-many` 1, `fz-wide` 2, `bad` 57 | `has_addRow` |
| `solve-absorb-first-word`: who contains a row after the first 63 is looked up in the wrong word | `fz-many` 1, `fz-wide` 2, `bad` 89 | `has_addRow` |
| `solve-sum-misses-last`: a change in the last row goes unnoticed | `fz-mix` 6, `fz-many` 8, `fz-rows` 9 | `sumAt_eq` |
| `solve-sum-first-word`: a change after the first 63 columns goes unnoticed | `fz-many` 68 | `sumAt_eq` |
| `solve-dead-columns`: dead origins are carried along | `fz-slots` 2, `fz-many` 3, `mir` 4 | `has_pullRows` |
| `solve-keeps-all`: dead origins and killed loans are carried along | `fz-many` 3, `fz-wide` 5, `fz-rows` 15 | `has_pullRows` |
| `solve-cut-overlaps`: the second word of a row begins with the last column of the first | `fz-many` 11, `fz-wide` 48, `bad` 485 | `rd_split` |
| `exact-kill-at-target`: a kill takes effect one edge early | `fz-slots` 1, `fz-wide` 2, `raw` 4 | `run?_some` |
| `exact-origin1-dead`: a subset goes on although its first origin is dead | `fz-many` 3, `mir` 25, `fz-slots` 32 | `run?_some` |
| `exact-error-when-dead`: a loan held only by dead origins is reported | `fz-slots` 1, `fz-many` 34, `bad` 46 | `meet_iff` |
| `exact-live-first-word`: whether an origin is live is looked up in the first word | `fz-many` 11, `fz-wide` 58, `bad` 576 | `run?_some` |
| `exact-loan-first-word`: a loan held only by origins after the first 63 is not reported | `fz-wide` 8, `fz-many` 17, `fz-slots` 66 | `run?_some` |
| `exact-pair-first-word`: subset errors are looked up in the first word | `fz-many` 1, `fz-wide` 2, `bad` 57 | `run?_some` |
| `exact-last-word`: slots left over after the last full word are dropped | `fz-many` 1, `fz-wide` 2, `bad` 57 | `run?_some` |
| `exact-universal-target`: universal origins that hold a loan are left out | `raw` 2, `fz-wide` 3, `fz-mix` 4 | `members?_some` |
| `exact-drop-target`: origins that are only drop-live are left out | `fz-line` 3, `fz-many` 17, `fz-wide` 43 | `members?_some` |
| `exact-first-point`: subset errors at point 0 are not read | `fz-many` 1, `raw` 1, `fz-wide` 2 | `mem_readPair` |
| `exact-pairs-only-sources`: the second origin of a suspicious pair is left out | `fz-many` 1, `raw` 1, `mir` 12 | `members?_some` |
| `check-either-empty`: with only one kind of suspicion nothing is reported | `fz-many` 1, `fz-wide` 1, `mir` 1 | `check_correct` |
| `check-moves-lost`: move errors are reported only together with others | `fz-line` 2, `tiny` 2, `raw` 7 | `check_correct` |

## A fixed bundle

`fuzz.sh` first tries `$VP_SCRATCH/gen/smoke.vpb`, if it is there: 2 146 small functions of several kinds with 2 087 loan
errors, 3 224 subset errors and 1 190 move errors. The file next to it (`smoke.res`) has the expected results. They are those
of `Naive`, and the other official algorithms and the oracle agree on every one of these functions. This makes both again:

```sh
source scripts/env.sh
"$VP_SCRATCH/target-gen/release/selfcheck" bundle -o "$VP_SCRATCH/gen/smoke.vpb" factgen/special.txt \
    tiny:101:0:950:4 raw:101:0:600:12 exh{1,2,3,4,5,8}:0:0:100:0
```
