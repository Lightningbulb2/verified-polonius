/-
# Calling the checker from C or Rust

Trusted glue: passes tables through unchanged and serialises the answer.
-/
import VP.AlphaCheck

namespace VP.Ffi

def pushWord (b : ByteArray) (n : Nat) : ByteArray :=
  let w := n.toUInt32
  (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/-- Word 0 is 1 for malformed input. Otherwise 0, followed by three tables, each as a row
count and its rows: `(loan, point)`, `(origin1, origin2, point)`, `(path, point)`. -/
def encode : Option Output → ByteArray
  | none => pushWord .empty 1
  | some out =>
    let b := pushWord .empty 0
    let b := out.loanErrors.foldl (fun b (l, p) => pushWord (pushWord b l) p)
      (pushWord b out.loanErrors.size)
    let b := out.subsetErrors.foldl (fun b (o1, o2, p) => pushWord (pushWord (pushWord b o1) o2) p)
      (pushWord b out.subsetErrors.size)
    out.moveErrors.foldl (fun b (m, p) => pushWord (pushWord b m) p)
      (pushWord b out.moveErrors.size)

/-- Tables in the order of docs/FORMAT.md; `subset_everywhere` comes last. -/
@[inline] def facts (nPoints nOrigins nLoans nVars nPaths : UInt32)
    (loan_issued_at universal_region cfg_edge loan_killed_at subset_base loan_invalidated_at
      var_used_at var_defined_at var_dropped_at use_of_var_derefs_origin
      drop_of_var_derefs_origin child_path path_is_var path_assigned_at_base
      path_moved_at_base path_accessed_at_base known_placeholder_subset placeholder
      subset_everywhere : ByteArray) : Facts := {
    nPoints := nPoints.toNat, nOrigins := nOrigins.toNat, nLoans := nLoans.toNat
    nVars := nVars.toNat, nPaths := nPaths.toNat
    loan_issued_at := ⟨loan_issued_at⟩, universal_region := ⟨universal_region⟩
    cfg_edge := ⟨cfg_edge⟩, loan_killed_at := ⟨loan_killed_at⟩, subset_base := ⟨subset_base⟩
    loan_invalidated_at := ⟨loan_invalidated_at⟩, var_used_at := ⟨var_used_at⟩
    var_defined_at := ⟨var_defined_at⟩, var_dropped_at := ⟨var_dropped_at⟩
    use_of_var_derefs_origin := ⟨use_of_var_derefs_origin⟩
    drop_of_var_derefs_origin := ⟨drop_of_var_derefs_origin⟩, child_path := ⟨child_path⟩
    path_is_var := ⟨path_is_var⟩, path_assigned_at_base := ⟨path_assigned_at_base⟩
    path_moved_at_base := ⟨path_moved_at_base⟩
    path_accessed_at_base := ⟨path_accessed_at_base⟩
    known_placeholder_subset := ⟨known_placeholder_subset⟩, placeholder := ⟨placeholder⟩
    subset_everywhere := ⟨subset_everywhere⟩ }

@[export vp_check_raw]
def checkRaw (nPoints nOrigins nLoans nVars nPaths : UInt32)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 : ByteArray) : ByteArray :=
  encode (check (facts nPoints nOrigins nLoans nVars nPaths
    t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18))

/-- The same for `checkBoth`, with the two tables of `Directions` at the end. -/
@[export vp_check_both_raw]
def checkBothRaw (nPoints nOrigins nLoans nVars nPaths : UInt32)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
      forward_only backward_only : ByteArray) : ByteArray :=
  encode (Alpha.checkBoth (facts nPoints nOrigins nLoans nVars nPaths
    t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18)
    { forward_only := ⟨forward_only⟩, backward_only := ⟨backward_only⟩ })

end VP.Ffi
