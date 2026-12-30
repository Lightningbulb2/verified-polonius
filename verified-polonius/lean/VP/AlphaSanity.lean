/-
# Where the two rule sets differ

Tiny programs on which full Polonius (`Spec.lean`) and Polonius alpha (`Alpha.lean`) decide
differently or alike. `check` and `keep?` compute the answers; `check_correct` and `keep?_some` say
that these are the answers of the rules.
-/
import VP.AlphaCheck
import VP.Sanity

namespace VP.Alpha.Sanity
open VP.Sanity (tab1 tab2 tab3)

/-- Six points and one loan, which is issued into the type of variable `a`. Variables `a` and `b`
are 0 and 1, and so are the origins in their types. -/
def base : Facts := { VP.Sanity.line with
  nPoints := 6
  nOrigins := 2
  nLoans := 1
  nVars := 2
  nPaths := 0
  use_of_var_derefs_origin := tab2 [(0, 0), (1, 1)] }

/-- The points of illegal accesses: according to full Polonius, to alpha, and to both. -/
def answers (f : Facts) (d : Directions) : Option (List Nat × List Nat × List Nat) := do
  let accesses ← f.loan_invalidated_at.edges? f.nPoints f.nLoans
  let full ← check f
  let alpha ← keep? f d (accesses.dst.zip accesses.src)
  let both ← checkBoth f d
  return (points full.loanErrors, points alpha, points both.loanErrors)
where points (errors : Array (Nat × Nat)) : List Nat := errors.toList.map (·.2)

/-- `a` moves loans both ways, or only forward. -/
def bothWays : Directions := ⟨tab1 [], tab1 []⟩
@[inherit_doc bothWays] def forward : Directions := ⟨tab1 [0], tab1 []⟩

/-- Only full Polonius reports the assignment to `y`. It carries the relation of 0, "`b` has the
loans of `a`", along the way over 2 up to 3, where `a` has the loan that it got on the way over 1.
Alpha asks where the loan gets to: from 1 to 3, and not into `b`, unless loans can also move
backward with `a`.
```text
0:  let b = a; if c { goto 1 } else { goto 2 }
1:  a = &y;       issues the loan
2:  ...
3:  use(a);
4:  y = 1;        invalidates the loan
5:  use(b);
```
-/
def copiedBefore : Facts := { base with
  cfg_edge := tab2 [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
  subset_base := tab3 [(0, 1, 0)]
  loan_issued_at := tab3 [(0, 0, 1)]
  loan_invalidated_at := tab2 [(4, 0)]
  var_defined_at := tab2 [(1, 0), (0, 1)]
  var_used_at := tab2 [(0, 3), (1, 5)] }

#guard answers copiedBefore forward = some ([4], [], [])
#guard answers copiedBefore bothWays = some ([4], [4], [4])

/-- Only alpha reports the access at 3. On the way over 1, `b` gets the loan, but then `p` points
elsewhere; on the way over 2 the loan is not killed, but `b` does not get it. Alpha asks where the
loan is live and where it is not killed one after the other, and does not see that these are
different ways.
```text
0:  let a = &mut *p; if c { goto 1 } else { goto 2 }
1:  b = a; p = q;    kills the loan
2:  use(a);
3:  *p = 1;          invalidates the loan
4:  use(b);
```
-/
def killedOnOneWay : Facts := { base with
  cfg_edge := tab2 [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)]
  subset_base := tab3 [(0, 1, 1)]
  loan_issued_at := tab3 [(0, 0, 0)]
  loan_killed_at := tab2 [(0, 1)]
  loan_invalidated_at := tab2 [(3, 0)]
  var_defined_at := tab2 [(0, 0), (1, 1)]
  var_used_at := tab2 [(0, 1), (0, 2), (1, 4)] }

#guard answers killedOnOneWay bothWays = some ([], [3], [])
#guard answers killedOnOneWay forward = some ([], [3], [])

/-- Both report a real conflict: `a` still has the loan.
```text
0:  let a = &mut x;
1:  x = 1;           invalidates the loan
2:  use(a);
```
-/
def conflict : Facts := { base with
  cfg_edge := tab2 [(0, 1), (1, 2)]
  loan_issued_at := tab3 [(0, 0, 0)]
  loan_invalidated_at := tab2 [(1, 0)]
  var_defined_at := tab2 [(0, 0)]
  var_used_at := tab2 [(0, 2)] }

#guard answers conflict bothWays = some ([1], [1], [1])
#guard answers conflict forward = some ([1], [1], [1])

/-- Both report the assignment to `x`: the loan gets into the universal origin 2, which moves
forward even if it occurs only contravariantly, as in `fn f<'a>(g: fn(&'a u32))`.
```text
0:  g(&x);      issues the loan, which has to last for 'a
1:  x = 1;      invalidates the loan
```
-/
def intoSignature : Facts := { base with
  nOrigins := 3
  universal_region := tab1 [2]
  cfg_edge := tab2 [(0, 1)]
  subset_base := tab3 [(0, 2, 0)]
  loan_issued_at := tab3 [(0, 0, 0)]
  loan_invalidated_at := tab2 [(1, 0)] }

#guard answers intoSignature ⟨tab1 [], tab1 [2]⟩ = some ([1], [1], [1])
#guard answers intoSignature bothWays = some ([1], [1], [1])

end VP.Alpha.Sanity
