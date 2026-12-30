# Working notes (for whoever continues)

State on 2026-12-30: all five stages are complete, and after them black boxes, panics, code of `Drop` implementations, two-phase borrows,
closures, `impl Trait`, arrays, the checks for missing values and for enums, and functions like `mem::swap`. README.md says what is proved. The sections below are in the order in which things were added; the last one says what is open.
These notes were written along the way, for whoever continues, and mostly not changed afterwards. So an early section can say that something
is missing which a later one adds.

- Lean: `lake build` in this folder, with Lean 4.29.0 on `PATH` ([docs/usage.md](../docs/usage.md#lean) says how to get it).
- `omega` does not see through `abbrev`, so `Node`, `Block` etc. are notations for `Nat`.
- The proof uses the rules only through `Laws` in `Safety/System.lean`. `In` (a loan is in a lifetime) and `Le` (one lifetime
  has all loans of another) say what *both* rule sets know. Errors come in only through `not_invalidated`.
- Alpha has no lasting relations. `Le` survives a step only if loans can go back along the smaller lifetime, so only
  behind `&mut`. This is why `Inv.types` and `TyLe` have the flag `full`.
- Alpha's answer depends on points where nothing happens (`goto`), the official one does not. So for a comparison the
  program needs one node for each place in rustc's control flow graph (`asBuilt` in `Testing/Rustc.lean`).
- rustc prints only the first loan for each access, and is silent about a borrow that it has complained about before.
  `Said.compare` allows for that.
- Long runs of `fuzz` print nothing until they end: use at most 100,000 programs per process.

## Paths, memory and the proof

- Paths have the **last step first**: `*(x.0)` is `[deref, fst]`. So "goes through" is `<:+` (suffix), and an induction on
  the list takes one step more. `ρ ++ π` is first `π`, then `ρ`.
- A block holds a value, which is a tree (`Val`). An address is a block and a path in it. `State.val s a` is what is
  there, `none` if the block was freed or the path is not there any more.
- `Alike x y`: the same outermost constructor. Whether a step is possible, and where to, depends only on that. So after a
  change somewhere else it is enough to know that the values are `Alike`; they need not be equal.
- `through` (`Invariant.lean`) is used for every access that destroys something. If `y` is at an address that belongs to
  the accessed place `p`, then `y` went through the address of `p`, or `p` is owned and `y` is this very place.
- `Rvalue.Src e κ x τ` (`Source.lean`): the path `κ` of the new value leads where `(x, τ)` was before. `New`: the path stays in
  the new value, or in the new block of `Box::new`. A new kind of right-hand side needs these two and an `Eval`.
- `Assign.path`: after an assignment, a place is where it was before, or it goes through the written address and is in the
  new value or at a source. All of `Assign.lean` is a case distinction on this for two places.
- `Inv.init` has one exception, `Hole`: between `drop(*r)` or `x = move *r` and `*r = move b`.
- What a variable owns has no reference in its path. That a drop frees no block twice is `Sole` and `tree_of` in
  `Effects.lean`; it follows from `through`, too.
- Sizes of types (`Ty.size_at`) are used to show that nothing contains itself: `At.once`, `no_loop`, `Src.apart`, and a borrow
  does not kill its own loan (`derNew`). With recursive types these need another argument.

## Calls

- **Levels instead of names.** The functions that have begun and not ended are levels 0, 1, 2, … Number `x` of level `i`
  (variable, lifetime or node) is `enc i x` in `Names.lean`. 0 and 1 are not of this form: they are the nodes of the single
  instruction that is looked at (`one` in `Calls.lean`) and of its successor.
- **One system for each situation.** There is no program into which all calls are unfolded. `running` is the system while the
  function on level `k` runs, and `one` has a single instruction of a call or a return. `Laws P n` speaks about the instruction
  at `n` only, and `Inv.move` in `Simulate.lean` carries the invariant from one system to the next.
- A function that waits stands at the **middle point** of its call, and all its lifetimes count as live (`Fn.waiting`). So
  the checks that the rules make at the start of the call have to hold at the middle point, too: `not_invalidated_mid`. A
  call issues no loan, so whatever is in a lifetime at the middle point was in a live one at the start.
- `Flow T I i b`: from the lifetimes in `I` there is a path to lifetime `b` of level `i`. It uses the relations inside of the
  levels and the links `a = inst ρ u` between them. `Flow.push`: a step on the highest level keeps all paths. `Flow.cut`: when
  the highest level goes away, the paths between the others stay, because the function has no `SubsetError`
  (`Fn.Accepted.known`). This is the only place that uses the second condition of the theorem.
- **Lifetimes of the signature move loans only forward in `Alpha.lean`**, even behind `&mut`. The repair is `Fn.Gets` in
  `Rules.lean`: a loan in such a lifetime stays in scope for ever, so nothing has to flow back. `Fn.Both` is "loans go both
  ways, or it is a lifetime of the signature".
- `Snap.left`: loans of the function that has just ended, while its variables are freed one by one.
- `Join.lean`: `join E i s` is one state for the variables of all levels. `step_ren`: a step does the same under other names.
- `Run.lean`: `Stack` says which system belongs to the waiting functions, `MachineInv` is the invariant of the machine.

## Own lifetimes for parameters

- rustc replaces all lifetimes in the types of variables by new ones, also in those of the parameters and of the result
  (`renumber.rs`), and makes these equal to the lifetimes of the signature at all points (`input_output.rs`). `Fn.facts` has the
  lifetimes of the signature there. For `Alpha.lean` this is a difference: loans go backwards along a new lifetime.
- `Split.lean`: every error in the simple facts is one in rustc's, too. `Splits` is the relation between the two, `Link` the
  path through equal lifetimes. `Stands`: for a lifetime of the signature the proof always takes this one itself, because
  it is live everywhere and loans go forward along it.
- `Fn.map σ` replaces lifetimes everywhere in a function. `F'` is what rustc sees, and `F'.map (declaredAs own)` what is written.
- New numbers must not occur in the code. `Fn.regions` does not have all of those: a lifetime argument can be without use
  (`codeRegions` in `Testing/Rustc.lean`).

## For stage 5, and for more of Rust

- Comparing the facts of real functions: `Testing/Rustc.lean` can read facts and MIR dumps, but expects its own programs. The
  generator of the facts is executable, so only a translation of real MIR into `Safety/Lang.lean` is missing.
- What real functions need first: **unwinding** (a call has a second successor; the drops there are ordinary drops, so
  the proof should not care, but the machine needs a way to get there), **two-phase borrows** (a loan that counts as shared
  until it is activated: this changes `invalidates` and the invariant), **generic functions** (a type without structure:
  `int` does not do, because it may contain lifetimes).
- The errors `uninit` and `variant` could be excluded with a check that is computed for each node: which places are known to
  have a value, or to be in which variant.
- Recursive types: a table of named types instead of trees, see the remark about sizes.

## Tests

- Types are written as `(A, B)` and `enum E<A, B>`, or, in half of the programs, every struct and enum gets a name with one
  lifetime for everything in it (`S7<'a>`). Enums have `#[repr(i32)]`, so that the discriminant is an `i32`.
- Wrong version 22 (`Testing/Random.lean`) is too rare for random runs, not found in 100,000 programs: see `wrongSignature`
  in `Testing/Examples.lean`. The comparison with rustc notices all 27 versions with 5,000 programs.
- After "does not live long enough", rustc says nothing about other errors of the same borrow, if it borrows a whole
  variable (`access_place_error_reported`). `silent` in `Said.compare` allows for exactly that.
- A crate can take for ever: rustc 1.101.0 and `vp-rustc` (not `-Zpolonius=next`) hang while they print the error in function
  180 of seed 700221. This is hand-written MIR with `v = f(move v)` and a loop without an exit; the same in Rust does not
  hang. `LIMIT` in `against-rustc.sh` stops them, and then the messages for this crate are missing.

## Stage 5, design (begun on 2026-12-28)

**Goal.** For functions of real crates: translate rustc's MIR into `Safety/Lang.lean`, compare the generator's facts with those that
rustc really made, and count how many functions are covered. Then a proof that a successful comparison is enough: the theorem
holds for rustc's own facts, so assumption 2 of the README goes away for each function that was checked.

- **Tool** `extract/main.rs`: a rustc driver that overrides the query `mir_borrowck` and calls
  `rustc_borrowck::consumers::get_bodies_with_borrowck_facts(.., PoloniusInputFacts)`. This gives MIR and facts with the **same region numbers**, so
  tables can be compared row by row. Build it like `verified-polonius/rustc/build.sh` does, with
  `verified-polonius-build/vp-rustc/1.101.0/toolchain` (has rustc-dev) and `RUSTC_BOOTSTRAP=1`. Only read those folders.
- Run it on crates of `~/.cargo/registry` without dependencies, as in `scripts/mir-shape.sh`: only compile, run no code of the crates.
- First only **statistics**: for each function the *set* of reasons why it is not covered. Then decide what to add to the language.
- **Proof.** `Splits` in `Split.lean` uses its fields `edge, killed, invalidated, used, defined` in one direction only. With implications in place
  of `↔` it says: rustc's facts `R` have at least our rows for edges, loans, invalidations, uses, relations, and at most ours for kills and
  definitions. Then every error of ours is one in `R`. A Bool check for this (`covers`) and `checkBoth R` without errors give the theorem.
- Universal regions of rustc are 0..n-1 ('static is 0, the function body the last), as our lifetimes of the signature. The late-bound lifetimes of a
  call do not occur in the body, only in `subset_base` at the call: the tool or Lean has to find `ρ` from these rows.
- **What real MIR needs that the language does not have**: `switch` with any number of targets, `unreachable`, `FalseEdge` (is `switch (const 0) real
  imaginary`), `FakeRead`/`PlaceMention` (a use without an access), second successor for `drop`, `call`, `assert` (cleanup), `UnwindResume`, results
  of arithmetic as unknown numbers (`calc`, takes an input). If a panic stops the program, as with `panic=abort`, then cleanup
  edges matter only for the facts and the proof hardly changes. Two-phase borrows: treat them as ordinary `&mut`; the theorem applies if the
  function is accepted that way, too. Generic functions need a real extension.

**State of stage 5** (2026-12-28)
- Done: `extract/main.rs` (survey only so far), `scripts/build-extract.sh`, `scripts/survey.sh`, `scripts/survey.py`. Result for the 240 crates in
  `~/.cargo/registry` without dependencies: 73,818 functions, 3,087 covered (4.2 %), 8,191 (11.1 %) with all "small" things, about 45 % with
  generics, library types as opaque types, calls of unknown functions and cleanup.
- Done: `Safety/Covers.lean` (rustc's facts `R` may have more or fewer rows in the harmless direction; `covers` checks it, proved) and
  `rustc_safe` in `Safety/Main.lean`.
- Next: language changes in one go: `switch` with many targets, `stop`, `calc` (arithmetic: evaluates operands, gives unknown numbers),
  `tag p values`, unwinding (`call`/`assert` with a cleanup node, `resume`), then `Ty.opaque name copy co inv` for type parameters and library types
  (an instance replaces it by a type of the language: only the facts have to be compared, `Covers` does it). Then the translation in the tool:
  a struct with fields a, b, c is `pair a (pair b (pair c int))`, an enum `sum V0 (sum V1 (… int))`, one node for each MIR location with the same
  number. False edges, mentions, type annotations are `goto`: rustc has more rows there.
- Done: the language has `switch` with many targets, `unreachable`, `resume` (after a panic; for now the program ends there, the
  callers are not unwound), `compute` (arithmetic), `tag p values`.
  `Testing/*.lean` and `Testing/Examples.lean` still have to be adapted to that (`add` is gone, `switch o a b` is `switch o [(0, a)] b`).
- Written: `extract/translate.rs` (MIR to `Safety/Lang.lean`, prints numbers), `Testing/Real.lean` (reads them, runs the check of `rustc_safe`).
  `scripts/survey.sh` keeps the lists of functions with `KEEP=FOLDER`. Next: run it on all crates, look at "invalid" and "differs".
- **Stage 5 done for the present language** (2026-12-28): 21,723 of 73,669 functions pass (`scripts/real-crates.sh`), 35 differ (17 `defined`,
  6 `killed`, 8 `subset`, 4 `invalidated`, not looked into), 0 rejected. After the change of the language, `against-rustc.sh 40 900001` passed.
- Open: unwinding into callers (`call` needs a cleanup node; `resume` = end of the callee with an uninit result), `Ty.opaque` for type
  parameters and library types with an instance theorem through `Covers`, constants with references, two-phase borrows.

## Black boxes: type parameters and library types (begun on 2026-12-29)

**Design**
- `Ty.named name co inv`: only a name and lifetimes, no values. All old proofs hold with it (`lake build Safety` passes).
- `Safety/Generic.lean` (definitions): `Filling` says what takes the place of the black boxes: a type for each name (its lifetimes: first those of the
  black box, then new ones that the type parameters bring in), and for each call the function and its lifetimes. `Fn.fill` makes the instance.
- The last `params` lifetimes of a signature are "ghosts": `T: 'a` is written `('t, 'a)`, and `'t` is in no type. In the instance this is one relation for each
  new lifetime in the type for `T`. rustc checks `T: 'a` outside of the Polonius facts, so the tool adds rows for ghosts to rustc's facts.
- Theorem to prove (`Safety/Instance.lean`): if the generic function passes the check, so does every instance. Idea: every row of the instance is one of the
  generic function under `rename`, or relates new lifetimes among each other, or goes from a new lifetime to an ordinary one where the ghost does.
  Nothing flows from an ordinary lifetime into a new one, except from `'static`; for that the generic facts need `(0, b)` wherever they have `(ghost, b)`.
- Real programs need `'static: 'r` for every lifetime of every called function, and no "function body" lifetime in signatures. The tool must handle both,
  otherwise the checked functions do not fit together (this was wrong in stage 5: the README claimed that they do).
- Operations that the language does not have (unsizing casts, string constants, making a closure) can be calls of unknown functions.

**State on 2026-12-29** (done; the README has the results)
- Definitions: `Safety/Generic.lean` (`Generic`, `Filling`, `Filling.fn`, `Filling.fits`, `Generic.clean`). `Real` (in `Covers.lean`) has the fields `params` and `sigs`; `Real.context` is
  the function with its stubs, `Real.known` their signatures, `Real.generic` the function as a `Generic`, `Real.passes` (in `Main.lean`) the check.
- Proof: `Safety/Instance.lean`, by the plan below. The end is `Filling.accepted`, which `rustc_safe` uses.
- The tool: `extract/types.rs` (types, black boxes, normalizing with lifetimes, `T: 'a`) and `extract/translate.rs`. rustc's facts are changed so that they can be compared (README).
  `EXTRACT_LINK=1` adds what `Testing/Link.lean` needs, `EXTRACT_OPEN=crate,...` writes out the types of these libraries.
- `scripts/link.sh` is the test that was missing in stage 5: it shows that the conditions of the theorem can be met by a whole program.
- Two causes of false errors were found in the last count: fake borrows of match guards (their loans are left out now), and kills of loans that `Facts.lean` does not have (`covers` ignores them now).
- Ideas for next steps: `T: 'a` is declared for the callee as a pair with a lifetime for `T`. The same could be done for the relations that a closure needs from the function around it (425
  functions): rustc has them as `ClosureOutlivesRequirement`; the closure's own signature would declare them, and the function that makes the closure would have to prove them.

### Plan of the proof (`Safety/Instance.lean`), worked out on 2026-12-29

Notation: `G = r.generic`, `W = G.fn`, `ctx = r.context`, `F = φ.fn G`, `S = F.facts K` (instance), `M = W.facts ctx` (generic), `m = G.ordinary`, `σ = φ.region G`.
A lifetime of the instance is *new* (`m ≤ x < m + new`) or `x = σ a` with `a` ordinary (`a < m ∨ lifetimes ≤ a`); `σ` is injective on those. `rep x` = 0 for new ones, else `a`.

1. **Loan errors.** Under `rep` every row of `S` is one of `M` or an equality. So generalize `Covers` (in `Covers.lean`) by a map on lifetimes:
   `subset : SubsetBase S a b p → Link R p (rep a) (rep b)`, `type : S.type x a → R.type x (rep a) ∨ R.universal (rep a)`, `signature : S.universal a ↔ R.universal (rep a)`,
   `issued` with `rep a`, `forward : dR.forward_only (rep a) → S.universal a ∨ dS.forward_only a ∨ ∀ x, ¬ S.type x a` (a black box need not use its lifetimes). `Covers.both` then
   gives "error in S → error in M". The field `declared` belongs only to `Covers.undeclared` (rep = id), put it apart.
2. **Undeclared relations.** Induction over `Subset S a b p` with this statement `Good p a b` (or `a = b`):
   old/old: `Subset M a' b' p`; old/new: `a' = 0 ∨ Subset M a' 0 p`; new/old: `(b' = 0 ∨ Subset M 0 b' p) ∧ ∃ g y, y ∈ parts g ∧ (a = y ∨ known_S a y) ∧ Subset M g b' p`;
   new/new: `known_S a b ∨ ∃ g y, y ∈ parts g ∧ (a = y ∨ known_S a y) ∧ Subset M g 0 p`. It is closed under composition and under steps (`g` and 0 are live everywhere).
   At the end `M` has no `SubsetError`, so `g → b'` is known in `M`; every row of `known_M` has an ordinary right side, so the chain lifts to `known_S y b`.
3. **Rows.** `Ty.fill` commutes with `at`, `owned`, `mutable`, `reborrow` on paths that exist in the generic type (all paths in a valid function do). `sub_fill`: for types with equal `erase` and
   `fits`, every pair in `(fill s).sub inv (fill t)` is `(a, a)` or `(σ a, σ b)` with `(a, b) ∈ s.sub inv t`. `fits` depends only on `erase`. Regions of `fill t`: `σ a`, new, or 0; the same for
   `mutRegions`. `e.ty` in the instance is `fill` of that in the generic function (needs that the instance is valid, because of `isCopy`). Calls: `fitsSig` gives equal types; for the
   bounds the cases of its definition; `clean` gives the row `(0, b)` for a ghost row `(g, b)`.

State of the proof on 2026-12-29, 03:00: `Covers` has a map on lifetimes now; the part about undeclared relations (`Fills.undeclared`) is proved. Left: point 3 (rows).

**2026-12-29, 04:00: the proof is complete** (`Filling.accepted` in `Safety/Instance.lean`, `Real.passes` and the new `rustc_safe` in `Safety/Main.lean`). Left: a linking test (real small programs
whose functions, with fillings, meet the conditions of `rustc_safe`), the count, the audit, README, hand-over.

## Panics that unwind into the callers (begun on 2026-12-29, 02:00)

**Design**
- `Instr.call d f ρ args next unwind` with `unwind : Option Node`: where the caller goes on after a panic in `f`. `none`: a panic ends the program there (abort; also for
  the unknown functions that stand for operations, which never panic). rustc's MIR for borrowck has `UnwindAction::Cleanup(b)` at every call that can unwind, also if
  there is nothing to clean up (then `b` is only a `resume`; `scope.rs`, `diverge_from` adds an entry point for each call). This matters: at `resume` all loans of
  variables are invalidated. For `UnwindAction::Continue` this would be missing, so the tool must refuse it (or show that it does not occur).
- `Machine.step` at `resume`: no caller: the program ends. `unwind = none`: it ends, too. Otherwise like `ret`, but the variable `d` for the result has no value then
  (Miri does the same: the place for the result is made uninit when the call begins), and the caller goes on at `unwind`.
- Facts: `Instr.succs` of a call is `next :: unwind.toList`. Nothing else changes: `resume` invalidates loans like `ret` already, kills and definitions at a call count for
  both ways, as in rustc (`loan_kills.rs`, `accesses.rs`).
- Proof: a panic is a return without a result. The return is taken apart into instructions in `Calls.lean`; the same without the assignment of the result, but `d` has to lose its value.
- `drop` never panics in the model, since the code of `Drop` is not run; rustc's facts have the additional edge, which is harmless. `Box::new` does not panic either.
- Tests: random programs with cleanup blocks (custom MIR: `UnwindCleanup(bb)`, `bb (cleanup) = {..}`), wrong versions (no edge for the panic; `resume` invalidates nothing), examples
  where the caller uses in its cleanup what the callee changed before it panicked, the linking test with a panic.
- An important example for the README: `fn f<'a>(slot: &mut &'a i32) -> ! { let x = 1; *slot = &x; panic!() }`.

**State on 2026-12-29, after the proof**: definitions and proofs are done (`lake build Safety` passes, no `sorry`). New: `State` step `forget` and `alone` in `Step.lean`,
`end_laws` (replaces `ret_laws`; for both ways to end), `finish`, `final`, `step_next` with `to` in `Calls.lean`; `one_forget`, `final_holds`, `end_holds`, `panic_step` in `Simulate.lean`;
case `resume` in `machine_step`. Next: `Testing/*` (the parser and the printers need the new field), random programs with cleanup nodes, the tool.

**Tests done**: 29 wrong versions (28: no edge for panics, 29: `resume` invalidates nothing), random programs have a function that panics and cleanup nodes, three examples under
"Panics" in `Testing/Examples.lean`. `against-rustc.sh` for seeds 101 to 156 and 301 to 340: 4,836 functions, 0 different, all 29 noticed. 6,000 random runs: none goes wrong. Next: the tool
(`extract/translate.rs`: print `unwind` as a list with 0 or 1 nodes behind `next`), then count, link test with a panic, audit, README.

**Done on 2026-12-29** (README has the results). Tool: `UnwindAction::Cleanup(b)` is written as `1 b` behind `next`, `Terminate` and `Unreachable` as `0`, `Continue` is refused (it never occurs in
63,859 functions). The new count is the same function by function as the one before (51,673 pass). In addition, `real-crates.sh` now checks the functions of a slow crate one by one: the crate `xkeysym` was
missing before, although the README said that a part of it was counted. With it 51,718 of 63,859 pass; one function with 23,180 nodes takes too long.
- Linking test: `last` in `Testing/link/main.rs` panics through four functions. `run` in `Testing/Link.lean` counts the functions that go on after a panic.
- Comparison with rustc: at the ends of a function, `vp-rustc` has to print exactly what the rules say. `Said.compare` allows for functions with several ends.
- Not noticed by seeds 601 to 664: version 18. It is noticed by 101 to 156 and by 301 to 340.
- Ideas for next steps. **Own `Drop`**: a drop of such a type is a call of `drop(&mut p)` and then the drop of its fields; the call can panic. The tool would have to make these calls out of `Drop` terminators,
  and rustc's facts have only an access of depth `drop` and `drop_of_var_derefs_origin` for them, so `covers` needs a rule of its own. **Closures**: see above. **Two-phase borrows**: 105 functions.

## The code of `Drop` implementations (2026-12-29)

rustc writes drops out only after borrow checking (`elaborate_drop.rs`). The facts have one access for the whole drop. So the tool
does the same as rustc's later pass (`drop_code` in `extract/translate.rs`), and all of it is ordinary code of the language, with one new instruction:
- `test p yes no` is a drop flag: is there a value in `p`? It uses nothing and accesses nothing in the facts. That is right only for what a variable owns (`looksBehind` in the examples
  shows why), so `wellTyped` asks for this.
- A value with code of its own: `test p`, then `x = &mut p; Drop::drop(move x)`, then its parts in order, each with its own `test`. There is a second ladder for the case that a drop panics.
  A black box: `test p`, then a call of the unknown function `drop of T`, which gets the value.
- The new nodes come after those of rustc. `Real.extend` in `Testing/Read.lean` adds the rows for them. Nobody has to trust it: `covers` checks that there are enough, and the checker
  that there is no error.
- For the facts, the drop of a variable that was moved away is still a use of it. rustc avoids this with its analysis of moves. The tool writes `StorageDead`, `StorageLive` behind such a move (`emptied`).
- The variable `x` for the borrow gets lifetimes of its own that are equal to the old ones only at the borrow. Otherwise the old ones would have to be alive until the drop has ended.
- Exceptions, with a remark: a library type that promises not to use a lifetime in its drop (`may_dangle`, as in `Vec<&'a T>`) and whose lifetime has ended; and a drop behind a reference
  (`*r = v`): there the language cannot take the value out.

**Parts without the rest** (`Place.plain`, `Instr.needs` in `Facts.lean`). In drop code one part is moved or borrowed while a lifetime in another part may have ended:
`Result<&'a T, Error>` after `'a`. rustc counts any use of a variable as a use of all lifetimes in its type. Now the facts that the theorem asks for have such a use only if the part is behind a
reference, or has a lifetime that is not one of the signature. rustc's facts have more uses, which is fine for `covers`.
- `Plain` in `System.lean`, `Known` in `Invariant.lean`: a place is known if its variable is live *or* it lies inside of a plain part. `Inv.types` compares types per part `κ` for this reason: a write
  through a reference can hit a variable of which only one part is still known.
- A simpler version, "no lifetime at all in the type of the part", was given up: a black box without lifetimes can get some when it is filled, and `Instance.lean` would be false.
- `Testing/Rustc.lean` compares with rustc's rule (`Instr.uses`, `wholeUses`), not with this one.
- `likeRustc` in `Testing/Random.lean` has a second rule of rustc that the theorem does not need: `Box::new::<T>` is a call, so `T` has to be well-formed (`prove_clauses` in
  `type_check/mod.rs`). It matters rarely: in the first 10,000 programs never, with the generator of the check for enums in one of 2,500 (seed 52). Without it, rustc had an undeclared relation
  more than `Facts.lean`.

## In the tool only (2026-12-29)

- **Two-phase borrows.** If something can read the variable between the borrow and its first use, also through an older reference, then the borrow is made at a new node directly before the first use. The
  old node does nothing, and rustc's accesses at it are left out (`late`).
- **Closures.** rustc makes the function around a closure prove relations that the closure needs. Here the closure declares them (`Real.ask`), and the theorem asks for them wherever it is called. Compared
  with rustc's own list (`#[rustc_regions]`) for 8 closures: the same, one asks for `T: 'a` in addition.
- **`impl Trait`** in the result: the function itself sees the type behind it (`Types.reveal`), its callers a black box. rustc does not put into the facts what it finds out about the lifetimes of this type, so the
  tool adds the relations.
- **Arrays** (`extract/arrays.rs`). An array that is only taken apart is a tuple. Otherwise `a[i]` is `*r`, where `r` is the result of an unknown function that turns `&mut a` into `&mut a[i]`.
- **Borrows for match guards** (`&fake`) are left out together with all uses of their variables. A use without a definition would keep the lifetimes alive everywhere before.

## Types that contain themselves (2026-12-29)

- **Form.** `Ty.recur defs i`: number `i` of the definitions `defs` (written as nested pairs), and `Ty.var j` inside of `defs`. All types in one `defs` contain each other, everything else in them is closed. So a type is always written in the same way, also after a step into it (with a single `μ` for each type this would be false for types that contain each other). A table of definitions next to the program was the other idea: it needs an argument in every definition, conditions for the number and the variance of lifetimes, and filling a black box in a definition changes how many lifetimes it has.
- **One look into the definition.** Only `Ty.unfold` looks inside, and only if there is a struct or an enum. `Ty.proj` uses it for fields and variants, not for `deref`. A new struct or enum has the type of the definition, so `wellTyped` and `subsets` compare it with `e.goal t`. Two types fit if they are the same after one look into each (`Ty.Like`).
- **Variance.** If a definition contains one of the others behind `&mut` (`varViaMut`), all lifetimes in `defs` are invariant, as in rustc. No program is known that needs this (wrong versions 33 and 34 of the facts), but the proof does.
- **Memory never leads back to itself**: `Acyclic s` is a part of the invariant and about memory alone. Before, the proof used that a type is not a part of itself. Instructions that only remove pointers keep it. For the assignment `d = e`, a circle would lead from a source of `e` to a part of `d`. If this is another place than `d` itself, `order` gives a loan that the instruction violates. If it is `d`, then `d` was moved away, or is behind a shared reference, or `e` borrows something that `d` is a part of: `x.0 = &x`. This is excluded by `Rvalue.around` in `wellTyped`; no real function has it.
- **A bound for `check` and `dropVal`.** They follow the value, and at most `s.next` boxes; beyond that the program would stop with the error `.loop`. This never happens (`Enough` in `Effects.lean`): all boxes on a path are different blocks. So `.loop` is one of the errors that the theorem excludes.
- **Black boxes in definitions**: what takes the place of a black box has to be `closed`, so that filling and unfolding can change places (`Ty.fill_unfold`). A definition that is only a black box is not looked into, before and after filling: `Ty.fill_unfold` is about structs and enums only.
- **Tool** (`extract/types.rs`): Tarjan's algorithm finds the types that contain each other. Those that have another one of them as an argument (`Option<Box<Node>>`) are written out, the others are the definitions, sorted by name. Reason: `Option<&'static Node>` can contain itself where `Option<&'a Node>` does not, and both need the same form. A type that contains itself with other lifetimes is a black box. The drop of a value with code in it is the call of a function that gets the value, as in rustc. If the function moves a part of this value away somewhere (`Translate::opened`), the drop is written out for its parts instead, one level deep. Otherwise the call would find a value with a part missing, and the run would stop with `uninit`, where the real program goes on. In `Testing/link/main.rs`, functions like `drop_list` use this to have the code of the drop that rustc writes.
- **Size.** The limit for a type was 400 parts and is 10,000 now. This made a larger difference for the count than lists and trees: `glow` has a struct with more than a thousand function pointers.

## Places without a value: the errors `uninit` (2026-12-29)

Goal: a check for each function (`Fn.fills`), so that a program whose functions pass it never ends with `uninit`. It is rustc's analysis of moves:
which places *may* be empty at each node.

- **Gaps.** `Gaps` = the variables that surely have storage, and the places that a variable owns and that may be `uninit`, each exactly at the place itself (an
  `uninit` has no parts). Moves and drops add a place, an assignment removes all places below its target, `storageLive` adds the variable, the yes-branch of `test p`
  removes all places on the way to `p`. Where paths meet: the union. The check needs no types, so it is the same for an instance of a generic function.
- **`Filled P E g s`** (`Safety/Filled.lean`): every owned place with `uninit` is in `g`, except at the address `E`: something behind a reference was dropped, and the next
  instruction fills it again (`Hole`, only if its target is not owned). It is no part of `Inv`, but uses it: owned places never share an address (`Inv.order`), new values are
  complete (`Assign.new`), and a value that is moved is not the hole (the loan that shows where the reference comes from would be invalidated: `through`).
- **Calls.** `Holds` in `Simulate.lean` gets a second part: `K.Filled -> Filled ...` for the variables of all levels, with one `Gaps` per level. Each single instruction of a call
  (`one_step`) then also carries this along. A waiting function has the gaps after its arguments were moved.
- **Solution and check** (`Safety/Gaps.lean`): the solver is not proved. `Fn.fills g` checks a given solution `g : Node -> Option Gaps` (`none`: never reached).
- **In the proof** everything about missing values begins with `W ->`, where `W` says that the check succeeded for all functions and that `main` has no parameters. So
  `accepted_safe` still holds without the check, and there is only one simulation proof (`accepted_step` gives `Allowed W e` for each error `e` of a step).
- **Results.** All 53,358 real functions that passed before also pass this check (the slowest one takes 76 s, 75 s without the check: more than the limit of 60 s in
  `real-crates.sh` on a busy machine). The union of two lists has to be made in one pass (`Place.merge`): inserting one by one took 9 s for one function.
- **Tests.** 21 wrong versions (`Testing/Gaps.lean`); random programs find 18 of them (number 111 only after some minutes), the examples the other three (105, 106, 117).

## A run never goes wrong: the errors `variant` and `invalid` (2026-12-29)

Goal: no error is left, so `rustc_safe` can say that each step has a next one. This needs one more check for each function (`Fn.tests`) and a proof that well typed programs make
progress.

- **The check** (`Safety/Variants.lean`). `Found` = what is known at a node: `ways` (places that end with a step into a variant in which the enum surely is, if it has a value), `tag`
  (`t` has just got the number of the variant of `p`), `free` (variables that surely have no storage). `switch t` after `t = tag p` tells the variant, the yes-branch of `test p` all
  variants on the way to `p`. An assignment to `p`, a call that stores its result in `p`, and `&mut p` forget everything below `p`. Where paths meet: what both have in common. The
  solver `Fn.search` is not proved, `Fn.tests g` checks a given solution. Like `Fn.fills` it needs no types, so it is the same for an instance of a generic function.
- **In the proof** the rules do not know this check. `System` has a field `sure : Node -> Sure`, which may say anything that instructions keep right (`Sure.Leads`). `Safety/Found.lean` makes one
  from a solution (`Found.sure`, `Fn.sure`, `Fn.sure_leads`), `Sure.nothing` is always possible.
- **Why it stays right** (`Sure.Right` in `Inv`). If `x` is `fixed` (something is known about what is in it), then nothing that counts and may change it is derived from `x`: this is the last part
  of `Der` (`kind`). Reading the number of the variant makes sure of it, because a live `&mut` loan of `x` would be invalidated, and only `&mut x` can end it. If something is written at the same
  address through another place, then `order` says that one is derived from the other. If `x` is derived, its loan is invalidated, and `x` does not count any more. The other way is excluded by
  `kind`.
- **Progress** (`Safety/Progress.lean`): `Sure.Enough k i` = what the instruction `i` needs is certain. `step_sure`: then no step ends with `Odd e` (`variant` or `invalid`). For `invalid` this is a
  walk through all instructions with `Typed` (`Fits.steps`: a value has the parts that its type has, or it has no value, or it is in another variant).
- **Calls.** `Holds` has a third part, like the one for `Filled`: `V -> ...` with `V := K ≠ [] ∧ K.Tests`. A function that waits keeps what it knew before the call, without what is below
  the variable for the result (`Sure.Sub`, `Calling.after_tagged`, `Calling.after_sub`). `K ≠ []` is needed because the machine starts in function 0.
- **Encoding of enums.** `A, B, C` is `A + (B + C)` now (before: `A + (B + i32)`), because `tag` with `n` numbers takes the last one without a further test. An enum with one variant is its struct.
- **After a call that never returns** rustc has no next node. The translation lets the call go on at its clean-up node, so there is no `unreachable` that the check could not explain.
- **Results.** Of 63,813 functions, 53,280 pass. 78 do not, all because of `unreachable`: 59 have a type without values, 8 test ranges of numbers, 7 look at an enum again after
  several paths met, 4 test truth values. The slowest function takes 100 s on a busy machine.
- **Tests.** 23 wrong versions (`Testing/Variants.lean`), all found by random programs. The first generator hardly ever looked into enums. So now it keeps some variants certain (`Ctx.certain`), a
  third of the programs consists of two whole matches (`randEnums`), and `settled` replaces by jumps what the last two checks refuse.

## Real runs (2026-12-29)

`Testing/Native.lean` and `scripts/native.sh`: random programs that pass all checks run on this machine, and the model has to say in advance what they print.

- **One node = some blocks of MIR.** The first one prints `f.n`, then comes the instruction, then the value that was stored is shown. A global allocator knows the boxes of the program, overwrites
  what is freed and does not use it again. The program ends itself after 150 nodes.
- **`#[custom_mir(dialect = "analysis", phase = "initial")]`**: `vp-rustc` still checks the borrows, and all later passes run (drops, `Derefer`, optimizations). `phase = "post-cleanup"` does
  not work, because then nobody takes `**p` apart.
- MIR has no nested right-hand sides. If a later part needs a statement of its own, the earlier parts need one, too, or the order changes.
- `Drop` of a part needs a move path, and rustc only makes one if the part is moved somewhere. So there are blocks that are never reached (`m0`, …) with `moved(Move(part))`.
- `*r = x` with something to drop is a call of `drop_in_place`, as `Drop` cannot be used behind a reference.
- **Left out** (`usual`, `dropsTwice`, `wholeEnums`): `x = f(move x)` and `x = (1, x.0)`; normal code that goes on in clean-up code, and clean-up code that is not a tree (rustc's validator
  stops); a second drop without a new value (rustc does not clear its flag); looking for the variant of an enum whose content was moved away (E0381 for rustc). `scripts/mir-shape.sh` looks for the
  first and the third in real crates: there are none.
- The linker must be called `gcc` on Guix.

## Your own project (2026-12-29)

`scripts/check-project.sh`: cargo with `vp-rustc`, and `RUSTC_WORKSPACE_WRAPPER` for the crates of the project.

- The wrapper first runs the tool that translates, into a folder that is thrown away, and then `vp-rustc`. The tool has today's borrow checker, so it ends with an error for functions that only Polonius
  accepts. But it still writes down all functions (`"rejected":true`: today's borrow checker reports something).
- `CARGO_INCREMENTAL=0`: with `-C incremental` rustc 1.101.0 stops with "region variables should not be hashed" if somebody asks for the facts.
- `RUSTC_BOOTSTRAP=1` only for the tool. For everything else it would change what build scripts find out about the compiler.
- `scripts/judge.sh` is the common second half of this script and of `real-crates.sh`.

## Moving a value out from behind a reference (2026-12-30)

`x = move *r` is allowed if the next instruction is `*r = e` and `e` copies nothing (`Rvalue.taken`, `Program.filled`). `drop(*r)` already had this condition. It is enough for `mem::swap`,
`mem::replace`, `mem::take`, `Option::take` and `Option::replace` (`Safety/Library.lean`).

- **Why there is no instruction `swap p q`**: it would change two places at once and need a case of its own nearly everywhere. This way the invariant did not change at all: `Hole` was already there.
- **For the loans** it is a move like any other: a deep write to `*r`, which ends all that was derived from it. So nothing that counts leads into the old value. New is only that something behind a
  reference has no value for one step. It is at the address to which the next instruction writes (`taken_ok`, `Refill` in `Filled.lean`).
- **What rustc has**: after inlining, `mem::replace` is `_0 = copy (*_1); (*_1) = copy _2; return`, and `Option::take` has `None` in place of `_2`. The second statement drops nothing, just as an assignment
  in the core language. `mem::swap` is built in (`typed_swap_nonoverlapping`).
- **`library_safe`**: `Generic.Good` is all that `rustc_safe` needs to know about a function. `Real.good` says that a function that passes the check is good, and `library_good` that the five are. The kernel
  cannot run the whole check in reasonable time (hash tables), so `no_errors_without_borrows` and `tests_without_enums` take the place of the parts that search. If one runs the check, it passes, too.
- `mem::take` calls `T::default` first. If that panics, nothing has been moved yet (the third program of `scripts/link.sh`).
- **Tests**: random programs with such pairs of instructions (`randSwaps`, `Gen.refill`). `native.sh` writes them as calls of the real `mem::replace` where this is the same (`replaces`: the result goes to a whole
  variable that is not in the new value), otherwise with `ptr::read`. rustc rejects these moves in ordinary MIR (E0507), so `against-rustc.sh` has none. Version 35 of the facts allows them without a new value.
- **How many functions**: 138 of those that pass call one of the five. 14 others use `Option::get_or_insert_with`, which needs nothing new, or give `mem::take` to `map`.

## What is open

- **Drops with code behind a reference** (121 functions, where the code is left out so far): `*r = v` could now be `x = move *r; *r = move v; drop(x)`. rustc runs the destructor before it writes `v`, but nobody
  can see the difference: the destructor gets a `&mut` to the old value, wherever that is, and if it panics, rustc writes `v` all the same.
- **Cells and locks** (224 functions): a type whose value may also be changed behind a `&`, by the same two instructions. Its lifetimes cannot be made shorter, like those behind a `&mut`, and no place may lead into
  it through a `&`. `order` in `Safety/Invariant.lean` needs a new case: two places at the same address that both go through a `&`, and one of them may change it, although neither was derived from the other.
- **`Rc`, `Arc`** (365 functions): boxes with several owners, so memory is no tree any more, and with cells in them a box can be inside of itself. That changes the most.
  (These numbers were counted once with a changed copy of `extract/` that also writes down the types at each call. Together they are 566 functions. In all of them the check itself passes.)
- **Types without values** as a type of the language: then 59 of the 78 functions would pass.
- **`catch_unwind`, `async`**, statics and threads.
- **`unsafe`**: a different kind of proof (RustBelt).
