# Design

Almost every function is settled by the *quick check*, which is described first. The rest of this document is
about the *exact checker*, which decides about the others.

## The quick check (`Outline.lean`, `Quick.lean`)

Almost all code that a borrow checker sees is correct, and the default borrow checker of rustc accepts it. That
one is finished before Polonius starts, and it knows for every lifetime (*region*) where in the function it may
matter. So `vp-rustc` does not write down facts from which the answer is then computed. It writes down the
answer, and the quick check only verifies that nothing is missing from it.

rustc describes the function in an *outline*, a list of numbers: the constraints between regions; for every
region the places where it matters, and the universal regions that it has to outlive; the variables with their
regions, uses and live ranges; and for every loan its scope, the statements that kill it and the accesses that
conflict with it. The quick check goes through it once:

* `a` outlives `b`: then `a` matters wherever `b` does, and has to outlive whatever `b` has to.
* Where a variable is live, its regions matter. It is live before each use, and before a place where it is live
  unless it is defined there.
* The same goes for a variable whose destructor will run. But that does nothing if the value was moved out before, as
  in a chain of iterators, where each one moves into the next. So here a variable counts only where it may hold a
  value: from the places on where it gets one, wherever control flows, until all of it is moved out.
* A universal region (a lifetime of the caller) only has to outlive what the function declares. In a closure it
  may have to outlive more: these relations are the *conditions* under which the closure is accepted.
* The scope of a loan begins after the borrow and goes on wherever control flows, as long as its region matters
  and nothing kills the loan. No conflicting access is in it.

If all of this holds, the function has no errors, except that the conditions may be missing: `accept_sound`
([QuickScope.lean](../lean/VP/QuickScope.lean)). Verifying is much less work than computing. Nothing is searched for, no
table is built, and memory is only read. rustc writes intervals instead of points, and one that covers a whole block is
verified in one step.

In our largest collection, 968,673 functions, it says yes to every one. But it cannot tell apart what holds only at some
points. So there are correct functions where a conflict seems to remain, and in a wrong one it does remain. Then the
exact checker decides.

**Suspects.** It would take long to do that for all of a function with thousands of borrows and one mistake. So rustc
leaves the accesses that still seem to be in conflict with a loan out of the outline. If the quick check accepts the
rest, then there is no other error (`suspected` in [Split.lean](../lean/VP/Split.lean)). The same goes for relations
between lifetimes that are not declared and cannot be conditions: the outline says which ones may be missing, and
`accept_sound` that there are no others.

**Excerpts.** What is left is to find out whether the suspects are errors. Mostly, a few statements show that: the loan,
a way from there to the access, and a way from the access to where a reference with this loan is used. The way to the
access goes through the statements that put the loan into this reference, and not through one that ends the loan. For a
missing relation, it is a chain of constraints and a way through the statements where they come from, in the order in
which control gets there. rustc looks for such ways and writes down facts about these places only. Each excerpt is about
at most eight loans, because the exact checker follows every loan through all of it. Even so it can be a long way, so
rustc leaves out the points where nothing happens to the variables and loans in question: one edge stands for the whole
way through them. `Facts.Excerpt` ([Excerpt.lean](../lean/VP/Excerpt.lean)) says what has to be true of the result:
everything that it says is true in the function, and at its points no definition, move or kill is missing. Then every
error in it is one in the function. So if the exact checker finds all that is suspected about a loan there, the answer
is complete (`errors_confirmed`, `relations_confirmed`). It does not matter how rustc chose the excerpt. A bad choice
only costs time. For what is not confirmed, rustc tries a second excerpt with more in it.

**Parts.** If the excerpts do not show that an access is an error, then perhaps it is none. So rustc writes down facts
about everything that its loan can get to: the regions that it may flow into, the variables that have such a region, and
the places where one of these is live (`Facts.Part`, [Part.lean](../lean/VP/Part.lean)). Of the accesses, it mentions
only those that are still open. About these, the exact checker finds in the part what it would find in the whole
function. With the errors from the excerpts (`error_confirmed`), that is everything (`errors_correct`).

**Conditions.** A closure often needs a relation between lifetimes which only its creator can prove, the function
around it. rustc then checks that in the creator. Polonius would find out exactly which relations a closure needs. The
quick check only knows that they are among its conditions, which are those of the default borrow checker. Nearly
always the creator fulfills all of them, and that settles it: whoever needs less has no error either. If there is
an error anywhere in the creator or its closures, `vp-rustc` forgets what it did and checks all of them once more,
now with the exact checker for every closure that has conditions. So nothing is rejected because of a condition that
Polonius does not need.

**Many lifetimes.** The sets of universal regions are words with one bit for each. If there are more than 32 of them,
the outline has more such words for each region, one for each *group* of 32. Generated parsers and closures in large
functions need that; the largest that we have seen has 804 lifetimes.

**What the proof assumes.** `Outline.Describes` says what has to be true of the outline: that no constraint, use,
borrow or conflict was left out. It says nothing about the answer in it. A wrong answer cannot do harm, as it is
verified. That rustc's outlines fulfill this cannot be proved in Lean, because Rust code makes them. It is tested:
`OutlineTest.lean` contains a program that finds out whether `Describes` holds for an outline and the facts of
the same function, and a proof that its answer is always right (`describes_iff`). `Facts.Excerpt` and `Facts.Part` say
the same of excerpts and parts. The test for these is a compiler that also asks the exact checker about the whole
function every time, and compares the answers ([compare.rs](../rustc/compare.rs)).

**How it is called.** The code of the quick check needs nothing that Lean's runtime has to prepare, so `vp-rustc` starts
this runtime only when a function needs the exact checker. Lean's own library is not set up even then, because the
checker uses nothing of it that would have to be (`VP_WITHOUT_INIT`). And the quick check does not copy the outline,
which can have hundreds of megabytes: rustc leaves 24 bytes free in front of it, for the header of a Lean object
(`vp_quick` in `capi/vp_shim.c`).

## What the exact checker computes

Input: the facts rustc derives from one function body (`polonius_engine::AllFacts`, or a compact form of it, see below).
Output: three lists of errors. Which errors is defined by the Datalog rules of the official engine's reference algorithm
(`Naive`, with its liveness and initialization stages), transcribed as inductive predicates in `lean/VP/Spec.lean`. The
theorems (`lean/VP/Check.lean`):

* `check_correct`: if `check f = some out`, then `out` lists exactly the errors the rules define.
* `check_written_out`: an answer for the compact form is correct for `AllFacts`, too.
* `check_total`: if `check f = none`, some id in `f` is not below its declared count.

## Why it can be fast

The official engine materializes whole relations: every origin at every point where it is live,
every path at every point where it may be uninitialized, every pair of related origins at every
point. Almost none of that is ever looked at. Two observations replace it:

1. **Most questions have a cheap answer that is good enough.** If two origins are not even related
   when control flow is ignored, no error can follow from them. Filters that ignore part of the
   control flow settle all of the loans and origins of most functions. They may raise false
   alarms but never miss an error; what they flag is then decided exactly.
2. **The questions that remain are searches in the same graph.** "Is variable 17 live here" and
   "is variable 18 live here" walk the same edges, so 63 of them are answered at once, one bit
   each in a machine word (63, because Lean stores numbers below 2^63 without allocating).

## Notation

`p -> q` is a control flow edge. `Live(o, p)`, `Subset(a, b, p)`, `Contains(o, l, p)` are the
relations of the rules. The *static graph* has an edge `a => b` if `subset_base(a, b, p)` holds at
any point `p`; `=>*` is reachability in it.

## The compact input (`Subsets.lean`)

Most constraints between origins hold at every point. The official engine has one table for all of
them, `subset_base`, with rows `(origin1, origin2, point)`, so rustc writes such a constraint out for each
point of the function. That makes 94% of all rows in real code.

This checker has a second table, `subset_everywhere`, in which one row `(origin1, origin2)` stands for all
of these. rustc does not write them, nobody copies or reads them, and what is left of the 6.5 billion
rows of our largest collection are 0.4 billion. `Spec.lean` defines what a pair means: a row of
`subset_base` at every point. `check_written_out` proves that nothing else changes.

Input without pairs works as well. Then the runs of rows are recognized (`Rows.lean`): the static graph
is extracted in one scan that compares 8 bytes per row, and the exact stage turns a run through all
points back into a pair.

## Building blocks

* **Sets as words** (`Word.lean`). A set of up to 63 items is a number; a table of sets is an array
  of numbers.
* **Raw tables** (`Rows.lean`). The input is read directly from the bytes of the fact vectors. Every id
  is compared with its count as it is read.
* **One fixpoint** (`Fixpoint.lean`). `flow` propagates words along the edges until nothing
  changes; a function says which bits may cross an edge. For each bit the result is plain graph
  reachability (`Reach`), and each relation below is proved to be such a reachability problem. It looks at all nodes
  again and again, which is right for control flow, because few rounds are enough there. A long chain of constraints
  can need as many rounds as it has links. So in a static graph with 256 edges or more, `spread` first follows the
  changes from node to node, and then one round of `flow` finds nothing left to do.

| relation | starts at | goes along | not into |
|---|---|---|---|
| variable is live | its uses | edges, backwards | points that define it |
| variable is drop-live | drops where it may be initialized | edges, backwards | points that define it or where it cannot be initialized |
| path may be initialized | its assignments | edges | points that move it |
| path may be uninitialized | its moves | edges | points that assign it |
| origins a loan can reach | origins it is issued in | `=>` | |
| scope of a loan | its issue points | edges, not out of points that kill it | points where no origin it can reach is live |

Moving, assigning or accessing a path does the same to everything below it (`Paths.lean`).

## Stage M: move errors (`Moves.lean`)

An error is a path accessed at `q` that may be uninitialized on exit from a predecessor of `q`.
With at most 63 paths this is one fixpoint. With more, a path is first cleared if each of its
accesses comes after an assignment in the same straight line of code with no move in between; the
others go through the fixpoint 63 at a time.

## Stage S: undeclared relations between universal origins (`Filter.lean`)

Which universal origins reach which in the static graph, minus the declared relations and their
closure. `Subset(a, b, p)` implies `a =>* b`, so nothing is missed. Usually nothing is left.

## Stage L: illegal accesses (`Filter.lean`)

For each invalidated loan, the origins it can reach in the static graph. An invalidation at `p` is
suspicious if one of them is live at `p` (`Live.lean` pushes sets of loans through liveness), and if
`p` is in the scope of the loan. Again nothing is missed.

Loans are handled 63 at a time, and each group needs to know where its loans are invalidated. Some
functions have thousands of loans and very many rows of `loan_invalidated_at`. So with several groups
these rows are not read again for each: one scan makes tables for as many groups as fit into twice the
memory of the rows.

## The exact stage (`Exact.lean`)

What the filters flagged is decided by the original rules, cut down in two ways. Of the 914,941
functions in our largest collection, 15,059 get this far.

**Fewer origins.** Only origins on a static path from a source (the first origin of a flagged pair,
an origin where a flagged loan is issued) to a target (the second origin; any origin that may be
live) can take part. Restricting the rules to this set `K` changes nothing for its members, because
every origin used on the way from one to another is itself in `K` (`Theory.lean`, `Convex`).

**Fewer columns** (`Slots.lean`, `Compress.lean`). `K` can have thousands of members, and one bit
per pair of origins and point would be far too much. But only origins that are live at a point, or
about to be, can carry anything across an edge. Call an origin *present* at `p` if it is live at `p`
or at a successor of `p`, or universal. Origins get slots the way a compiler assigns registers: two
origins share a slot only if they are never present at the same point. The largest `K` that we have
seen has 10,616 origins, and they need 11 slots. Only 26 functions need more than 63.

Origins that are not present at `p` still matter at `p`: a chain of `subset_base` rows at `p` may
run through them. So the solver's initial table already contains, for every point, all chains of
rows at that point between present origins (`Init.lean`).

`Compress.lean` proves, without any code in sight, that the rules for slots give the original relation
on origins.

**The solver** (`Solve.lean`) computes the least table closed under two rules: rows are transitively
closed at every point, and a row crosses an edge if its origin (or loan) and the column allow it.
Loans are extra rows of the same table. Points are visited in order, again and again, until nothing
changes; a point is skipped if nothing has changed at its predecessors.

Closing the rows of a point from scratch at every visit would be the slowest part. Instead they are
closed at all times. When row `a` gets new columns `D`, it also gets all that these contain, and
whatever contains `a` gets the same; after that the rows are closed again. The first rows that arrive
at a point are just copied: a closed table stays closed when rows and columns are left out.

With more than 63 slots a row does not fit into one number below 2^63. The table then has several
parts, each with 63 of the columns. `Init.lean` computes one part after the other, so no number gets
longer than that, and it skips the points where no origin of the part is present.

## Both rule sets together (`Alpha.lean`, `AlphaCheck.lean`)

`-Zpolonius=next`, also called Polonius alpha, has other rules for where a loan matters. Each of the two rule sets
finds conflicts in some correct programs where the other one sees that there is none. `vp-rustc` reports an access
only if both forbid it. `Alpha.lean` states alpha's rules as they are in rustc 1.101.0, and `checkBoth_correct`
says that exactly those errors are reported.

The rules of alpha are about pairs of a region and a point, and a loan moves from one pair to the next. That would
be slow for all functions. But it is only needed for the loans that already have an error by the rules of the
official engine: 63 of these at a time, with a search that visits only pairs a loan gets to.

## Memory

Some functions have hundreds of megabytes of facts. `check_compact` takes them over from rustc and frees them
piece by piece while it copies them, so they are never there twice.

In `vp-rustc`, the memory of the checker comes from rustc's own allocator (`VP_USE_MALLOC` in `capi/vp_shim.c`).

Everywhere else, Lean's runtime manages it with mimalloc 2.2.3. With the usual settings, that version never gives a
block of more than 64 MB back to the system. `capi/vp_shim.c` changes one setting to avoid that, and hands
back the memory of every large function at once.

## Input that breaks the rules

Every id must be below the count of its kind. The checker finds violations itself and returns
`none`, so the theorem has no side condition that someone else would have to guarantee. Tables whose
size does not fit a machine index would be read by a plain loop; there are none, but this way the
theorem does not have to say so.

## What is trusted

Proved: everything `check`, `checkBoth` and `accept` do, from the bytes of the tables to the answer.

Not proved, and therefore trusted:

* Lean's kernel, compiler and runtime (with GMP), and the C compiler;
* that `Spec.lean` says the same as the rules of the official engine (it is short, cites its
  source for every rule, and the answers were compared on 930,981 functions of real code and on
  millions of random ones), and `Alpha.lean` the same as those of `-Zpolonius=next`;
* the glue: cutting a bundle file into tables, or copying them when called from Rust, writing the header of an
  outline, and reading the answer back;
* rustc's own generation of the facts, and that its outlines describe the same function.

The proof says that the rules are followed. It does not say that the rules guarantee memory safety; that is the subject
of [safety-proof](../../safety-proof/README.md).
