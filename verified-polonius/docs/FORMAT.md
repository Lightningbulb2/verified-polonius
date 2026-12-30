# Shared data formats

Every tool in this project (Rust harness, fact generator, Lean checker) reads and
writes the first two formats; the third one is for the quick check. Do not change them without updating
this file.

## 1. Fact bundle (`*.vpb`)

A bundle holds the borrow-check facts of many functions. It is a sequence of
little-endian `u32` words.

```
word 0        magic = 0x31425056            (bytes "VPB1")
              or      0x32425056            (bytes "VPB2", the compact form)
word 1        nFns
then nFns times:
  nameLen     length of the function name in BYTES
  name        ceil(nameLen/4) words, UTF-8 bytes padded with zero bytes
  nPoints nOrigins nLoans nVars nPaths      (5 words: every id used is < its count)
  then relations 1 to 18, or all 19 in the compact form, in this order; each one is
      n                                     number of tuples
      n * arity words                       tuples, row by row
```

| #  | relation                    | columns (in order)      | arity |
|----|-----------------------------|-------------------------|-------|
| 1  | loan_issued_at              | origin, loan, point     | 3 |
| 2  | universal_region            | origin                  | 1 |
| 3  | cfg_edge                    | point1, point2          | 2 |
| 4  | loan_killed_at              | loan, point             | 2 |
| 5  | subset_base                 | origin1, origin2, point | 3 |
| 6  | loan_invalidated_at         | point, loan             | 2 |
| 7  | var_used_at                 | var, point              | 2 |
| 8  | var_defined_at              | var, point              | 2 |
| 9  | var_dropped_at              | var, point              | 2 |
| 10 | use_of_var_derefs_origin    | var, origin             | 2 |
| 11 | drop_of_var_derefs_origin   | var, origin             | 2 |
| 12 | child_path                  | child, parent           | 2 |
| 13 | path_is_var                 | path, var               | 2 |
| 14 | path_assigned_at_base       | path, point             | 2 |
| 15 | path_moved_at_base          | path, point             | 2 |
| 16 | path_accessed_at_base       | path, point             | 2 |
| 17 | known_placeholder_subset    | origin1, origin2        | 2 |
| 18 | placeholder                 | origin, loan            | 2 |
| 19 | subset_everywhere           | origin1, origin2        | 2 |

The first 18 are exactly `polonius_engine::AllFacts`, same field order, same column order.
Tuples keep the order they had in rustc's vectors, duplicates included.

### The compact form

A row `(a, b)` of `subset_everywhere` stands for the rows `(a, b, 0)`, `(a, b, 1)`, .. `(a, b, nPoints - 1)` of
`subset_base`. rustc has one constraint in place of all of these, and only writes the rows because
`AllFacts` has no other way to say it. A pair may be in both tables.

Every tool reads both forms, and what needs the rows writes them out first. `pack` makes bundles of
either form from the other. The compact one does not say where among the other rows of `subset_base`
those of a pair had been; written out, they come last.

### Ids must be rustc's own ids

rustc's `-Znll-facts` text dump prints atoms as strings. The packer must turn them
back into the integers rustc itself passes to the engine, so that sort order (and
so baseline speed) is realistic:

* origins `'?12` -> 12, loans `bw3` -> 3, variables `_7` -> 7, paths `mp5` -> 5
* points `Start(bbB[S])` / `Mid(bbB[S])` -> `before[B] + 2*S + (0 | 1)`, where
  `before[B]` = sum over earlier blocks of `2 * (statements + 1)`; block sizes are
  recovered from the points that occur in the dump (`cfg_edge` mentions them all).

## 2. Result file (text)

One block per function, in bundle order. Errors are sorted and de-duplicated, so
two engines agree exactly when their result files are byte-identical.

```
F <index> <name>
E <point> <loan>             loan error           (illegal access)
S <point> <origin1> <origin2>  subset error       (undeclared lifetime relation)
M <point> <path>             move error           (use of moved/uninitialised path)
```

Within a function: all `E` lines (sorted numerically by point, loan), then all `S`
lines (point, origin1, origin2), then all `M` lines (point, path).
A function that was skipped (timeout / memory cap) prints `X <reason>` instead.

## 3. Outlines (`*.vpo`)

An outline is what the quick check reads, one for each function: a list of little-endian `u32` words.
`rustc/src/region_infer/quick.rs` makes it. Words `2t` and `2t + 1` say at which word table `t` starts and how
many rows it has. [Outline.lean](../lean/VP/Outline.lean) defines what each column means.

| t | table | columns of a row |
|----|-------|---------|
| 0 | constraints | from, to |
| 1 | regions | flags, set of universal regions, first and last + 1 of its intervals |
| 2 | universal regions | region, set of those it is known to outlive |
| 3 | loans | region, location, ranges of the scope, conflicts and kills |
| 4 | holders | ranges of its regions, live intervals, uses, definitions, intervals where it may hold a value, places where it gets one, places where it is moved out |
| 5 | intervals | first location, last location |
| 6 | locations | location |
| 7 | blocks, and one row more | first location, first predecessor, first successor |
| 8, 9 | predecessors, successors | block |
| 10 | block of each location | block |
| 11 | groups of universal regions | first word of their sets for all regions, and for the rows of table 2 |

A range is two words: the first row, and the row after the last one, of table 5 or 6. Location `k` is at the
points `2k` and `2k + 1` of the facts. Tables 3 to 10 are empty if the function has no loans.

A set is a word in which bit `j` stands for row `j` of table 2. The sets in tables 1 and 2 are only about the first 32
universal regions. If there are more, row `g` of table 11 says where the same sets are for the rows from `32g` on, one
word for each region and one for each row of table 2. Row 0 is not used. If there are not more, table 11 is empty.

A `*.vpo` file goes with a `*.vpb` file and has the outlines of the same functions in the same order, each as the
number of its words and then the words. `rustc/compare.sh` makes such pairs, and `outlinetest` reads them.
