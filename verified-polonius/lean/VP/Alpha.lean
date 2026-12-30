/-
# The rules of Polonius alpha, and the union of both

`-Zpolonius=next` in rustc 1.101.0 decides otherwise than the official engine where a loan matters.
It asks where the loan can get to in a graph whose nodes are pairs of an origin and a point
(`rustc_borrowck/src/polonius/constraints.rs`, `LocalizedConstraintGraph::traverse`), and then
follows the control flow from the borrow as long as the loan is live and not killed (`dataflow.rs`,
`PoloniusOutOfScopePrecomputer` and `Borrows`). Each of the two sometimes finds a conflict where the
other one sees that there is none. An access is an error here only if both say so.

Both work on the same facts (`Spec.lean`). Alpha needs one thing more: in which direction loans can
move along with an origin, which depends on the variance of the type that has it.
-/
import VP.Spec

namespace VP

/-- In which direction loans move with an origin. Those that are in neither table move in both. -/
structure Directions where
  /-- Origins that occur only in covariant positions. -/
  forward_only : Rel1
  /-- Origins that occur only in contravariant positions. -/
  backward_only : Rel1
deriving Inhabited

namespace Alpha
variable (f : Facts) (d : Directions)

/-- Loan `loan` gets to `origin` at `point`. -/
inductive Reaches (loan : Nat) : Nat → Nat → Prop
  | issue {origin point} :
      f.loan_issued_at.Has origin loan point → Reaches loan origin point
  /-- Edges 1 and "logical edges": from one origin to another at the same point. -/
  | subset {origin1 origin2 point} :
      Reaches loan origin1 point → Spec.SubsetBase f origin1 origin2 point →
      Reaches loan origin2 point
  /-- Edges 2a: to the next point, if the origin is live there. -/
  | forward {origin point1 point2} :
      Reaches loan origin point1 → f.cfg_edge.Has point1 point2 →
      Spec.OriginLiveOnEntry f origin point2 →
      (d.backward_only.Has origin → f.universal_region.Has origin) → Reaches loan origin point2
  /-- Edges 2b: to the previous point, if the origin is live here. Universal regions move forward
  and only forward, whatever `d` says about them (`RegionLiveness::new` in `liveness.rs`). -/
  | backward {origin point1 point2} :
      Reaches loan origin point2 → f.cfg_edge.Has point1 point2 →
      Spec.OriginLiveOnEntry f origin point2 → ¬ d.forward_only.Has origin →
      ¬ f.universal_region.Has origin → Reaches loan origin point1

/-- `is_loan_live_at`: some origin that the loan gets to at `point` is live there. -/
def Live (loan point : Nat) : Prop :=
  ∃ origin, Reaches f d loan origin point ∧ Spec.OriginLiveOnEntry f origin point

/-- The loan is in scope at `point`: control gets there from the borrow, the loan is live all the
way, and nothing kills it. -/
inductive InScope (loan : Nat) : Nat → Prop
  | issue {origin point1 point2} :
      f.loan_issued_at.Has origin loan point1 → ¬ f.loan_killed_at.Has loan point1 →
      f.cfg_edge.Has point1 point2 → Live f d loan point2 → InScope loan point2
  | step {point1 point2} :
      InScope loan point1 → ¬ f.loan_killed_at.Has loan point1 →
      f.cfg_edge.Has point1 point2 → Live f d loan point2 → InScope loan point2

/-- An illegal access according to Polonius alpha. -/
def LoanError (loan point : Nat) : Prop :=
  f.loan_invalidated_at.Has point loan ∧ InScope f d loan point

/-- An illegal access according to both. -/
def BothError (loan point : Nat) : Prop :=
  Spec.LoanError f loan point ∧ LoanError f d loan point

end Alpha
end VP
