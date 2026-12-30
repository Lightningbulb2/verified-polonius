/-
# Specification

The Polonius borrow-check rules, transcribed from the reference (`Naive`) algorithm of
`polonius-engine` 0.13.0. Everything the final theorem claims is stated in terms of this
file, so this is the file to read critically. It contains no algorithm.

Source of each rule, in `vendor/polonius-engine/src/output/`:
* initialization and move errors : `initialization.rs`
* liveness                       : `liveness.rs`
* subsets, loans, errors         : `naive.rs`
* known subset closure           : `mod.rs`, `compute_known_placeholder_subset`
-/

namespace VP

/-! ## Input facts

Every relation is a table of little-endian `u32` words stored row by row, the way Rust lays
out a `Vec<(u32, u32)>`. Nothing is decoded before the checker sees it, so the theorem
covers reading the input as well. -/

/-- The byte at index `i`, or 0 past the end. -/
def byteAt (b : ByteArray) (i : Nat) : Nat := (b.data.getD i 0).toNat

/-- The little-endian `u32` at byte offset `i`. -/
def u32At (b : ByteArray) (i : Nat) : Nat :=
  byteAt b i + 256 * byteAt b (i + 1) + 65536 * byteAt b (i + 2) + 16777216 * byteAt b (i + 3)

/-- A unary relation: 4 bytes per row. -/
structure Rel1 where
  bytes : ByteArray
deriving Inhabited

/-- A binary relation: 8 bytes per row. -/
structure Rel2 where
  bytes : ByteArray
deriving Inhabited

/-- A ternary relation: 12 bytes per row. -/
structure Rel3 where
  bytes : ByteArray
deriving Inhabited

/-- Number of complete rows. -/
def Rel1.rows (r : Rel1) : Nat := r.bytes.size / 4
@[inherit_doc Rel1.rows] def Rel2.rows (r : Rel2) : Nat := r.bytes.size / 8
@[inherit_doc Rel1.rows] def Rel3.rows (r : Rel3) : Nat := r.bytes.size / 12

/-- Some row of `r` is `x`. -/
def Rel1.Has (r : Rel1) (x : Nat) : Prop :=
  ∃ i, i < r.rows ∧ u32At r.bytes (4 * i) = x

/-- Some row of `r` is `(x, y)`. -/
def Rel2.Has (r : Rel2) (x y : Nat) : Prop :=
  ∃ i, i < r.rows ∧ u32At r.bytes (8 * i) = x ∧ u32At r.bytes (8 * i + 4) = y

/-- Some row of `r` is `(x, y, z)`. -/
def Rel3.Has (r : Rel3) (x y z : Nat) : Prop :=
  ∃ i, i < r.rows ∧ u32At r.bytes (12 * i) = x ∧ u32At r.bytes (12 * i + 4) = y ∧
    u32At r.bytes (12 * i + 8) = z

/-- The input of the borrow checker: `polonius_engine::AllFacts`, with the same relations
and the same column order, and one table more, `subset_everywhere`. The five counts bound the ids
in use. -/
structure Facts where
  nPoints  : Nat
  nOrigins : Nat
  nLoans   : Nat
  nVars    : Nat
  nPaths   : Nat
  /-- `(origin, loan, point)` -/
  loan_issued_at : Rel3
  /-- `(origin)` -/
  universal_region : Rel1
  /-- `(point1, point2)` -/
  cfg_edge : Rel2
  /-- `(loan, point)` -/
  loan_killed_at : Rel2
  /-- `(origin1, origin2, point)` -/
  subset_base : Rel3
  /-- `(origin1, origin2)`: short for a row `(origin1, origin2, point)` of `subset_base` at every
  point. Not in `AllFacts`: rustc gives the official engine all these rows. `check_written_out` in
  `Check.lean` says that the answer is the same. -/
  subset_everywhere : Rel2
  /-- `(point, loan)` -/
  loan_invalidated_at : Rel2
  /-- `(var, point)` -/
  var_used_at : Rel2
  /-- `(var, point)` -/
  var_defined_at : Rel2
  /-- `(var, point)` -/
  var_dropped_at : Rel2
  /-- `(var, origin)` -/
  use_of_var_derefs_origin : Rel2
  /-- `(var, origin)` -/
  drop_of_var_derefs_origin : Rel2
  /-- `(child, parent)` -/
  child_path : Rel2
  /-- `(path, var)` -/
  path_is_var : Rel2
  /-- `(path, point)` -/
  path_assigned_at_base : Rel2
  /-- `(path, point)` -/
  path_moved_at_base : Rel2
  /-- `(path, point)` -/
  path_accessed_at_base : Rel2
  /-- `(origin1, origin2)` -/
  known_placeholder_subset : Rel2
  /-- `(origin, loan)`. Not used by the reference rules; kept for fidelity. -/
  placeholder : Rel2
deriving Inhabited

namespace Spec
variable (f : Facts)

/-! ## Initialization (`initialization.rs`) -/

/-- `ancestor_path(Parent, Child)`: transitive closure of `child_path`. -/
inductive AncestorPath : Nat → Nat → Prop
  /-- `ancestor_path(Parent, Child) :- child_path(Child, Parent).` -/
  | base {parent child} :
      f.child_path.Has child parent → AncestorPath parent child
  /-- `ancestor_path(Grandparent, Child) :- ancestor_path(Parent, Child),
      child_path(Parent, Grandparent).` -/
  | step {parent child grandparent} :
      AncestorPath parent child → f.child_path.Has parent grandparent →
      AncestorPath grandparent child

/-- `path_moved_at(Path, Point)`: moving a path moves its children. -/
inductive PathMovedAt : Nat → Nat → Prop
  | base {path point} :
      f.path_moved_at_base.Has path point → PathMovedAt path point
  | child {parent child point} :
      PathMovedAt parent point → AncestorPath f parent child → PathMovedAt child point

/-- `path_assigned_at(Path, Point)`: assigning a path assigns its children. -/
inductive PathAssignedAt : Nat → Nat → Prop
  | base {path point} :
      f.path_assigned_at_base.Has path point → PathAssignedAt path point
  | child {parent child point} :
      PathAssignedAt parent point → AncestorPath f parent child → PathAssignedAt child point

/-- `path_accessed_at(Path, Point)`: accessing a path accesses its children. -/
inductive PathAccessedAt : Nat → Nat → Prop
  | base {path point} :
      f.path_accessed_at_base.Has path point → PathAccessedAt path point
  | child {parent child point} :
      PathAccessedAt parent point → AncestorPath f parent child → PathAccessedAt child point

/-- `path_begins_with_var(Path, Var)`. -/
inductive PathBeginsWithVar : Nat → Nat → Prop
  | base {path var} :
      f.path_is_var.Has path var → PathBeginsWithVar path var
  | child {parent child var} :
      PathBeginsWithVar parent var → AncestorPath f parent child → PathBeginsWithVar child var

/-- `path_maybe_initialized_on_exit(Path, Point)`. -/
inductive PathMaybeInitializedOnExit : Nat → Nat → Prop
  | base {path point} :
      PathAssignedAt f path point → PathMaybeInitializedOnExit path point
  /-- `:- path_maybe_initialized_on_exit(path, point1), cfg_edge(point1, point2),
      !path_moved_at(path, point2).` -/
  | step {path point1 point2} :
      PathMaybeInitializedOnExit path point1 → f.cfg_edge.Has point1 point2 →
      ¬ PathMovedAt f path point2 → PathMaybeInitializedOnExit path point2

/-- `path_maybe_uninitialized_on_exit(Path, Point)`. -/
inductive PathMaybeUninitializedOnExit : Nat → Nat → Prop
  | base {path point} :
      PathMovedAt f path point → PathMaybeUninitializedOnExit path point
  /-- `:- path_maybe_uninitialized_on_exit(path, point1), cfg_edge(point1, point2),
      !path_assigned_at(path, point2).` -/
  | step {path point1 point2} :
      PathMaybeUninitializedOnExit path point1 → f.cfg_edge.Has point1 point2 →
      ¬ PathAssignedAt f path point2 → PathMaybeUninitializedOnExit path point2

/-- `var_maybe_partly_initialized_on_exit(var, point) :-
     path_maybe_initialized_on_exit(path, point), path_begins_with_var(path, var).` -/
def VarMaybePartlyInitializedOnExit (var point : Nat) : Prop :=
  ∃ path, PathMaybeInitializedOnExit f path point ∧ PathBeginsWithVar f path var

/-- `move_error(Path, TargetNode) :- path_maybe_uninitialized_on_exit(Path, SourceNode),
     cfg_edge(SourceNode, TargetNode), path_accessed_at(Path, TargetNode).` -/
def MoveError (path target : Nat) : Prop :=
  ∃ source, PathMaybeUninitializedOnExit f path source ∧ f.cfg_edge.Has source target ∧
    PathAccessedAt f path target

/-! ## Liveness (`liveness.rs`) -/

/-- `var_maybe_partly_initialized_on_entry(var, point2) :-
     var_maybe_partly_initialized_on_exit(var, point1), cfg_edge(point1, point2).` -/
def VarMaybePartlyInitializedOnEntry (var point2 : Nat) : Prop :=
  ∃ point1, VarMaybePartlyInitializedOnExit f var point1 ∧ f.cfg_edge.Has point1 point2

/-- `var_live_on_entry(var, point)`. -/
inductive VarLiveOnEntry : Nat → Nat → Prop
  | base {var point} :
      f.var_used_at.Has var point → VarLiveOnEntry var point
  /-- `:- var_live_on_entry(var, point2), cfg_edge(point1, point2),
      !var_defined(var, point1).` -/
  | step {var point1 point2} :
      VarLiveOnEntry var point2 → f.cfg_edge.Has point1 point2 →
      ¬ f.var_defined_at.Has var point1 → VarLiveOnEntry var point1

/-- `var_drop_live_on_entry(var, point)`. -/
inductive VarDropLiveOnEntry : Nat → Nat → Prop
  | base {var point} :
      f.var_dropped_at.Has var point → VarMaybePartlyInitializedOnEntry f var point →
      VarDropLiveOnEntry var point
  /-- `:- var_drop_live_on_entry(Var, TargetNode), cfg_edge(SourceNode, TargetNode),
      !var_defined_at(Var, SourceNode),
      var_maybe_partly_initialized_on_exit(Var, SourceNode).` -/
  | step {var source target} :
      VarDropLiveOnEntry var target → f.cfg_edge.Has source target →
      ¬ f.var_defined_at.Has var source → VarMaybePartlyInitializedOnExit f var source →
      VarDropLiveOnEntry var source

/-- A point that occurs in `cfg_edge`. -/
def CfgNode (point : Nat) : Prop :=
  ∃ other, f.cfg_edge.Has point other ∨ f.cfg_edge.Has other point

/-- `origin_live_on_entry(origin, point)`; universal regions are live at every cfg node
(`make_universal_regions_live`). -/
def OriginLiveOnEntry (origin point : Nat) : Prop :=
  (∃ var, VarDropLiveOnEntry f var point ∧ f.drop_of_var_derefs_origin.Has var origin) ∨
  (∃ var, VarLiveOnEntry f var point ∧ f.use_of_var_derefs_origin.Has var origin) ∨
  (f.universal_region.Has origin ∧ CfgNode f point)

/-! ## Borrow checking (`naive.rs`) -/

/-- `subset_base(Origin1, Origin2, Point)`, with the rows that `subset_everywhere` is short for. -/
def SubsetBase (origin1 origin2 point : Nat) : Prop :=
  f.subset_base.Has origin1 origin2 point ∨
  (f.subset_everywhere.Has origin1 origin2 ∧ point < f.nPoints)

/-- `subset(Origin1, Origin2, Point)`: rules 1 to 3.

The engine also deletes tuples with `Origin1 = Origin2` as it goes. That is a pure
optimisation: such tuples cannot contribute to any error (see
`loanError_irrefl_iff` and `subsetError_irrefl_iff` in `Sanity.lean`). -/
inductive Subset : Nat → Nat → Nat → Prop
  /-- Rule 1. -/
  | base {origin1 origin2 point} :
      SubsetBase f origin1 origin2 point → Subset origin1 origin2 point
  /-- Rule 2. -/
  | trans {origin1 origin2 origin3 point} :
      Subset origin1 origin2 point → Subset origin2 origin3 point →
      Subset origin1 origin3 point
  /-- Rule 3. -/
  | step {origin1 origin2 point1 point2} :
      Subset origin1 origin2 point1 → f.cfg_edge.Has point1 point2 →
      OriginLiveOnEntry f origin1 point2 → OriginLiveOnEntry f origin2 point2 →
      Subset origin1 origin2 point2

/-- `origin_contains_loan_on_entry(Origin, Loan, Point)`: rules 4 to 6. -/
inductive OriginContainsLoanOnEntry : Nat → Nat → Nat → Prop
  /-- Rule 4. -/
  | base {origin loan point} :
      f.loan_issued_at.Has origin loan point → OriginContainsLoanOnEntry origin loan point
  /-- Rule 5. -/
  | subset {origin1 origin2 loan point} :
      OriginContainsLoanOnEntry origin1 loan point → Subset f origin1 origin2 point →
      OriginContainsLoanOnEntry origin2 loan point
  /-- Rule 6. -/
  | step {origin loan point1 point2} :
      OriginContainsLoanOnEntry origin loan point1 → ¬ f.loan_killed_at.Has loan point1 →
      f.cfg_edge.Has point1 point2 → OriginLiveOnEntry f origin point2 →
      OriginContainsLoanOnEntry origin loan point2

/-- Rule 7: `loan_live_at(Loan, Point)`. -/
def LoanLiveAt (loan point : Nat) : Prop :=
  ∃ origin, OriginContainsLoanOnEntry f origin loan point ∧ OriginLiveOnEntry f origin point

/-- Rule 8: `errors(Loan, Point)`, an illegal access. -/
def LoanError (loan point : Nat) : Prop :=
  f.loan_invalidated_at.Has point loan ∧ LoanLiveAt f loan point

/-- Transitive closure of `known_placeholder_subset` (`mod.rs`). -/
inductive KnownPlaceholderSubset : Nat → Nat → Prop
  | base {origin1 origin2} :
      f.known_placeholder_subset.Has origin1 origin2 → KnownPlaceholderSubset origin1 origin2
  | step {origin1 origin2 origin3} :
      KnownPlaceholderSubset origin1 origin2 → f.known_placeholder_subset.Has origin2 origin3 →
      KnownPlaceholderSubset origin1 origin3

/-- Rule 9: `subset_error(Origin1, Origin2, Point)`, an undeclared relation between two
universal (placeholder) origins. -/
def SubsetError (origin1 origin2 point : Nat) : Prop :=
  Subset f origin1 origin2 point ∧
  f.universal_region.Has origin1 ∧ f.universal_region.Has origin2 ∧
  ¬ KnownPlaceholderSubset f origin1 origin2 ∧ origin1 ≠ origin2

end Spec

/-! ## Output -/

/-- What the checker returns. Rows may repeat; only membership matters. -/
structure Output where
  /-- `(loan, point)` -/
  loanErrors : Array (Nat × Nat)
  /-- `(origin1, origin2, point)` -/
  subsetErrors : Array (Nat × Nat × Nat)
  /-- `(path, point)` -/
  moveErrors : Array (Nat × Nat)
deriving Inhabited

/-- `out` lists exactly the errors defined by the rules for `f`. -/
structure Output.Correct (f : Facts) (out : Output) : Prop where
  loan : ∀ l p, (l, p) ∈ out.loanErrors ↔ Spec.LoanError f l p
  subset : ∀ o1 o2 p, (o1, o2, p) ∈ out.subsetErrors ↔ Spec.SubsetError f o1 o2 p
  move : ∀ m p, (m, p) ∈ out.moveErrors ↔ Spec.MoveError f m p

/-- Every id is below the corresponding count. (`placeholder` is not constrained because the
reference rules never read it.) -/
structure Facts.WF (f : Facts) : Prop where
  loan_issued_at : ∀ o l p, f.loan_issued_at.Has o l p →
    o < f.nOrigins ∧ l < f.nLoans ∧ p < f.nPoints
  universal_region : ∀ o, f.universal_region.Has o → o < f.nOrigins
  cfg_edge : ∀ p q, f.cfg_edge.Has p q → p < f.nPoints ∧ q < f.nPoints
  loan_killed_at : ∀ l p, f.loan_killed_at.Has l p → l < f.nLoans ∧ p < f.nPoints
  subset_base : ∀ a b p, f.subset_base.Has a b p → a < f.nOrigins ∧ b < f.nOrigins ∧ p < f.nPoints
  subset_everywhere : ∀ a b, f.subset_everywhere.Has a b → a < f.nOrigins ∧ b < f.nOrigins
  loan_invalidated_at : ∀ p l, f.loan_invalidated_at.Has p l → p < f.nPoints ∧ l < f.nLoans
  var_used_at : ∀ v p, f.var_used_at.Has v p → v < f.nVars ∧ p < f.nPoints
  var_defined_at : ∀ v p, f.var_defined_at.Has v p → v < f.nVars ∧ p < f.nPoints
  var_dropped_at : ∀ v p, f.var_dropped_at.Has v p → v < f.nVars ∧ p < f.nPoints
  use_of_var_derefs_origin : ∀ v o, f.use_of_var_derefs_origin.Has v o →
    v < f.nVars ∧ o < f.nOrigins
  drop_of_var_derefs_origin : ∀ v o, f.drop_of_var_derefs_origin.Has v o →
    v < f.nVars ∧ o < f.nOrigins
  child_path : ∀ c m, f.child_path.Has c m → c < f.nPaths ∧ m < f.nPaths
  path_is_var : ∀ m v, f.path_is_var.Has m v → m < f.nPaths ∧ v < f.nVars
  path_assigned_at_base : ∀ m p, f.path_assigned_at_base.Has m p → m < f.nPaths ∧ p < f.nPoints
  path_moved_at_base : ∀ m p, f.path_moved_at_base.Has m p → m < f.nPaths ∧ p < f.nPoints
  path_accessed_at_base : ∀ m p, f.path_accessed_at_base.Has m p → m < f.nPaths ∧ p < f.nPoints
  known_placeholder_subset : ∀ a b, f.known_placeholder_subset.Has a b →
    a < f.nOrigins ∧ b < f.nOrigins

end VP
