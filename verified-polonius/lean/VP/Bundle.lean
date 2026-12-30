/-
# Reading fact bundles (docs/FORMAT.md)

Trusted glue, not covered by the correctness theorem: it only cuts the file into tables. The
tables themselves are decoded by the verified checker.
-/
import VP.Spec

namespace VP.Bundle

/-- Word `w` (little-endian u32) of the file. -/
@[inline] def word (b : ByteArray) (w : Nat) : Nat :=
  let i := 4 * w
  (b.get! i).toNat + (b.get! (i + 1)).toNat * 256 + (b.get! (i + 2)).toNat * 65536 +
    (b.get! (i + 3)).toNat * 16777216

abbrev Reader := StateT Nat (ReaderT ByteArray (Except String))

def next : Reader Nat := do
  let p ← get
  if 4 * p + 4 > (← read).size then throw s!"file ends early at word {p}"
  set (p + 1)
  return word (← read) p

/-- The raw bytes of the next table, whose rows have `arity` words. -/
def table (arity : Nat) : Reader ByteArray := do
  let n ← next
  let p ← get
  let q := p + n * arity
  if 4 * q > (← read).size then throw s!"table of {n} rows runs past the end"
  set q
  return (← read).extract (4 * p) (4 * q)

def rel1 : Reader Rel1 := return ⟨← table 1⟩
def rel2 : Reader Rel2 := return ⟨← table 2⟩
def rel3 : Reader Rel3 := return ⟨← table 3⟩

/-- The next function; bundles of version 1 have no table `subset_everywhere`. -/
def function (version : Nat) : Reader (String × Facts) := do
  let len ← next
  let p ← get
  let b ← read
  let words := (len + 3) / 4
  if 4 * (p + words) > b.size then throw "name runs past the end"
  set (p + words)
  let name := (String.fromUTF8? (b.extract (4 * p) (4 * p + len))).getD "<bad utf-8>"
  let nPoints ← next; let nOrigins ← next; let nLoans ← next
  let nVars ← next; let nPaths ← next
  let loan_issued_at ← rel3
  let universal_region ← rel1
  let cfg_edge ← rel2
  let loan_killed_at ← rel2
  let subset_base ← rel3
  let loan_invalidated_at ← rel2
  let var_used_at ← rel2
  let var_defined_at ← rel2
  let var_dropped_at ← rel2
  let use_of_var_derefs_origin ← rel2
  let drop_of_var_derefs_origin ← rel2
  let child_path ← rel2
  let path_is_var ← rel2
  let path_assigned_at_base ← rel2
  let path_moved_at_base ← rel2
  let path_accessed_at_base ← rel2
  let known_placeholder_subset ← rel2
  let placeholder ← rel2
  let subset_everywhere ← if version = 1 then pure ⟨.empty⟩ else rel2
  return (name, {
    nPoints, nOrigins, nLoans, nVars, nPaths, loan_issued_at, universal_region, cfg_edge,
    loan_killed_at, subset_base, loan_invalidated_at, var_used_at, var_defined_at,
    var_dropped_at, use_of_var_derefs_origin, drop_of_var_derefs_origin, child_path,
    path_is_var, path_assigned_at_base, path_moved_at_base, path_accessed_at_base,
    known_placeholder_subset, placeholder, subset_everywhere })

/-- The version of the format, 1 or 2, and the number of functions. -/
def header : Reader (Nat × Nat) := do
  let version ← match ← next with
    | 0x31425056 => pure 1 -- "VPB1"
    | 0x32425056 => pure 2 -- "VPB2"
    | _ => throw "not a fact bundle"
  return (version, ← next)

end VP.Bundle
