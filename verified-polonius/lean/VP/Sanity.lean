/-
# Sanity checks on the specification

Nothing here is used by the checker. These theorems are evidence that `Spec.lean` means what
the engine means, and that it is not vacuous:

1. deleting `subset(o, o, p)` on the fly, as the engine does, changes no error;
2. a table decodes to exactly the rows that were written into it;
3. there is a table with exactly the rows that `subset_base` and `subset_everywhere` stand for;
4. tiny programs have exactly the errors one expects.

`Facts.placeholder` (origin, loan) is not used by the reference rules. `mod.rs` reads it in two
places: to compute `known_contains`, the placeholder loans each universal origin is declared to
contain, and to build `placeholder_loan`, the same relation with its columns swapped. Both are
read only by `location_insensitive.rs`; `naive.rs` and `datafrog_opt.rs` mention neither. (The
engine also copies `known_contains` into its dump.) There, each origin starts out
containing its placeholder loan, and a subset error is suspected when such a loan reaches a
universal origin that is not declared to contain it. `Hybrid` runs that analysis first; if it
suspects neither a loan error nor a subset error, `Hybrid` reports none. So when some universal
origin has no placeholder loan of its own, `Hybrid` can miss subset errors that `Naive`, and
hence this specification, reports. rustc gives every universal origin its own, also in every
function of the collections described in corpus/README.md, so on its facts the two agree.
-/
import VP.Theory
import VP.Rows

namespace VP.Sanity
open VP VP.Spec VP.Theory

/-! ## 1. Reflexive subsets -/

section Irrefl
variable (f : Facts)

/-- `subset` as the engine maintains it. The "cleanup step" at the top of each round deletes
tuples with `Origin1 = Origin2` before any rule reads them. -/
inductive SubsetIrrefl : Nat → Nat → Nat → Prop
  | base {a b p} : SubsetBase f a b p → a ≠ b → SubsetIrrefl a b p
  | trans {a b c p} : SubsetIrrefl a b p → SubsetIrrefl b c p → a ≠ c → SubsetIrrefl a c p
  | step {a b p q} : SubsetIrrefl a b p → f.cfg_edge.Has p q →
      OriginLiveOnEntry f a q → OriginLiveOnEntry f b q → SubsetIrrefl a b q

/-- `origin_contains_loan_on_entry` computed from the cleaned-up `subset`. -/
inductive ContainsIrrefl : Nat → Nat → Nat → Prop
  | base {o l p} : f.loan_issued_at.Has o l p → ContainsIrrefl o l p
  | subset {a b l p} : ContainsIrrefl a l p → SubsetIrrefl f a b p → ContainsIrrefl b l p
  | step {o l p q} : ContainsIrrefl o l p → ¬ f.loan_killed_at.Has l p → f.cfg_edge.Has p q →
      OriginLiveOnEntry f o q → ContainsIrrefl o l q

/-- `errors` computed from the cleaned-up `subset`. -/
def LoanErrorIrrefl (l p : Nat) : Prop :=
  f.loan_invalidated_at.Has p l ∧ ∃ o, ContainsIrrefl f o l p ∧ OriginLiveOnEntry f o p

/-- `subset_error` computed from the cleaned-up `subset`. -/
def SubsetErrorIrrefl (a b p : Nat) : Prop :=
  SubsetIrrefl f a b p ∧ f.universal_region.Has a ∧ f.universal_region.Has b ∧
  ¬ KnownPlaceholderSubset f a b ∧ a ≠ b

/-- The cleanup deletes the reflexive tuples and nothing else. -/
theorem subset_irrefl_iff {a b p : Nat} : SubsetIrrefl f a b p ↔ Subset f a b p ∧ a ≠ b := by
  constructor
  · intro h
    induction h with
    | base h hne => exact ⟨.base h, hne⟩
    | trans _ _ hne ih₁ ih₂ => exact ⟨.trans ih₁.1 ih₂.1, hne⟩
    | step _ he h₁ h₂ ih => exact ⟨.step ih.1 he h₁ h₂, ih.2⟩
  · rintro ⟨h, hne⟩
    induction h with
    | base h => exact .base h hne
    | @trans a b c p _ _ ih₁ ih₂ =>
      by_cases hab : a = b
      · exact hab ▸ ih₂ (hab ▸ hne)
      · by_cases hbc : b = c
        · exact hbc ▸ ih₁ hab
        · exact .trans (ih₁ hab) (ih₂ hbc) hne
    | step _ he h₁ h₂ ih => exact .step (ih hne) he h₁ h₂

/-- The cleanup does not change which origins contain which loans. -/
theorem contains_irrefl_iff {o l p : Nat} :
    ContainsIrrefl f o l p ↔ OriginContainsLoanOnEntry f o l p := by
  constructor
  · intro h
    induction h with
    | base h => exact .base h
    | subset _ hs ih => exact .subset ih ((subset_irrefl_iff f).1 hs).1
    | step _ hk he hl ih => exact .step ih hk he hl
  · intro h
    induction h with
    | base h => exact .base h
    | @subset a b l p _ hs ih =>
      by_cases hab : a = b
      · exact hab ▸ ih
      · exact .subset ih ((subset_irrefl_iff f).2 ⟨hs, hab⟩)
    | step _ hk he hl ih => exact .step ih hk he hl

/-- The cleanup does not change the loan errors. -/
theorem loanError_irrefl_iff {l p : Nat} : LoanErrorIrrefl f l p ↔ LoanError f l p := by
  simp only [LoanErrorIrrefl, LoanError, LoanLiveAt, contains_irrefl_iff]

/-- The cleanup does not change the subset errors. -/
theorem subsetError_irrefl_iff {a b p : Nat} : SubsetErrorIrrefl f a b p ↔ SubsetError f a b p := by
  simp only [SubsetErrorIrrefl, SubsetError, subset_irrefl_iff]
  exact ⟨fun ⟨⟨h, _⟩, r⟩ => ⟨h, r⟩, fun ⟨h, r⟩ => ⟨⟨h, r.2.2.2⟩, r⟩⟩

end Irrefl

/-! ## 2. Tables decode to the rows they were built from

For each arity: write rows of words in order, least significant byte first, then possibly some
bytes that do not make up a whole row. `Has` finds exactly the rows written. This pins down
the byte order, the order of columns, the row width, and that an incomplete last row is ignored. -/

/-- The bytes of a `u32`, least significant first (Rust's `u32::to_le_bytes`). -/
def le32 (w : Nat) : List UInt8 :=
  [.ofNat w, .ofNat (w / 256), .ofNat (w / 65536), .ofNat (w / 16777216)]

/-- Collect bytes. -/
def ofBytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- Its size is the number of bytes. -/
theorem size_ofBytes (l : List UInt8) : (ofBytes l).size = l.length := rfl

/-- Reading a byte is indexing the list. -/
theorem byteAt_ofBytes (l : List UInt8) (i : Nat) :
    byteAt (ofBytes l) i = (l[i]?.getD 0).toNat := by
  simp [byteAt, ofBytes, Array.getD_eq_getD_getElem?]

/-- Reading past a prefix. -/
theorem u32At_append {l₁ l₂ : List UInt8} {i j : Nat} (h : j = l₁.length + i) :
    u32At (ofBytes (l₁ ++ l₂)) j = u32At (ofBytes l₂) i := by
  have shift : ∀ k, (l₁ ++ l₂)[l₁.length + k]? = l₂[k]? := fun k => by
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  simp only [u32At, byteAt_ofBytes, h, Nat.add_assoc, shift]

/-- Reading the word at the front. -/
theorem u32At_le32 {w : Nat} (hw : w < 2 ^ 32) (l : List UInt8) :
    u32At (ofBytes (le32 w ++ l)) 0 = w := by
  simp [u32At, byteAt_ofBytes, le32]
  omega

/-- Skipping the word at the front. -/
theorem u32At_skip (w : Nat) (l : List UInt8) (i : Nat) :
    u32At (ofBytes (le32 w ++ l)) (i + 4) = u32At (ofBytes l) i :=
  u32At_append (Nat.add_comm ..)

/-- The rows of a table that starts with the complete row `r` are `r` and the rows after it.
A row is seen through the function that reads the word at a given offset inside it. -/
theorem rows_cons {k : Nat} {r l : List UInt8} (hk : 0 < k) (hr : r.length = k)
    (P : (Nat → Nat) → Prop) :
    (∃ i, i < (ofBytes (r ++ l)).size / k ∧ P fun c => u32At (ofBytes (r ++ l)) (k * i + c)) ↔
      P (u32At (ofBytes (r ++ l))) ∨
      ∃ i, i < (ofBytes l).size / k ∧ P fun c => u32At (ofBytes l) (k * i + c) := by
  have hs : (ofBytes (r ++ l)).size / k = (ofBytes l).size / k + 1 := by
    simp only [size_ofBytes, List.length_append, hr, Nat.add_div_left _ hk]
  have h0 : (fun c => u32At (ofBytes (r ++ l)) (k * 0 + c)) = u32At (ofBytes (r ++ l)) := by
    funext c; rw [Nat.mul_zero, Nat.zero_add]
  have hn : ∀ i, (fun c => u32At (ofBytes (r ++ l)) (k * (i + 1) + c)) =
      fun c => u32At (ofBytes l) (k * i + c) := fun i => by
    funext c; exact u32At_append (by rw [hr, Nat.mul_succ]; omega)
  rw [hs]
  constructor
  · rintro ⟨_ | i, hi, h⟩
    · exact .inl (by rwa [h0] at h)
    · exact .inr ⟨i, Nat.lt_of_succ_lt_succ hi, by rwa [hn] at h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨0, Nat.succ_pos _, by rwa [h0]⟩
    · exact ⟨i + 1, Nat.succ_lt_succ hi, by rwa [hn]⟩

/-- Complete rows lie inside their table, so the 0 that `byteAt` returns past the end is never
part of a row. -/
theorem rows_inside : (∀ (r : Rel1) i, i < r.rows → 4 * i + 4 ≤ r.bytes.size) ∧
    (∀ (r : Rel2) i, i < r.rows → 8 * i + 8 ≤ r.bytes.size) ∧
    (∀ (r : Rel3) i, i < r.rows → 12 * i + 12 ≤ r.bytes.size) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r i h <;> simp only [Rel1.rows, Rel2.rows, Rel3.rows] at h <;>
    omega

/-- The table with the given rows, followed by the bytes `junk`. -/
def tab1 (rows : List Nat) (junk : List UInt8 := []) : Rel1 :=
  ⟨ofBytes (rows.flatMap le32 ++ junk)⟩
@[inherit_doc tab1] def tab2 (rows : List (Nat × Nat)) (junk : List UInt8 := []) : Rel2 :=
  ⟨ofBytes (rows.flatMap (fun r => le32 r.1 ++ le32 r.2) ++ junk)⟩
@[inherit_doc tab1] def tab3 (rows : List (Nat × Nat × Nat)) (junk : List UInt8 := []) : Rel3 :=
  ⟨ofBytes (rows.flatMap (fun r => le32 r.1 ++ (le32 r.2.1 ++ le32 r.2.2)) ++ junk)⟩

/-- A unary table holds the rows written into it, and `junk` adds none. -/
theorem tab1_has {rows : List Nat} {junk : List UInt8} (hj : junk.length < 4)
    (hw : ∀ r ∈ rows, r < 2 ^ 32) {x : Nat} : (tab1 rows junk).Has x ↔ x ∈ rows := by
  induction rows with
  | nil => simp [Rel1.Has, Rel1.rows, tab1, size_ofBytes, Nat.div_eq_of_lt hj]
  | cons r rows ih =>
    have h₁ := hw r (.head _)
    have key : (tab1 (r :: rows) junk).Has x ↔ r = x ∨ (tab1 rows junk).Has x := by
      simp only [tab1, List.flatMap_cons, List.append_assoc]
      refine (rows_cons (k := 4) (by decide) rfl fun w => w 0 = x).trans (or_congr_left ?_)
      rw [u32At_le32 h₁]
    rw [key, ih fun r hr => hw r (.tail _ hr), List.mem_cons, eq_comm]

/-- A binary table holds the rows written into it, and `junk` adds none. -/
theorem tab2_has {rows : List (Nat × Nat)} {junk : List UInt8} (hj : junk.length < 8)
    (hw : ∀ r ∈ rows, r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32) {x y : Nat} :
    (tab2 rows junk).Has x y ↔ (x, y) ∈ rows := by
  induction rows with
  | nil => simp [Rel2.Has, Rel2.rows, tab2, size_ofBytes, Nat.div_eq_of_lt hj]
  | cons r rows ih =>
    obtain ⟨h₁, h₂⟩ := hw r (.head _)
    have key : (tab2 (r :: rows) junk).Has x y ↔ r = (x, y) ∨ (tab2 rows junk).Has x y := by
      simp only [tab2, List.flatMap_cons]
      rw [List.append_assoc]
      refine (rows_cons (k := 8) (by decide) rfl fun w => w 0 = x ∧ w 4 = y).trans
        (or_congr_left ?_)
      rw [List.append_assoc, u32At_le32 h₁, u32At_skip, u32At_le32 h₂, Prod.ext_iff]
    rw [key, ih fun r hr => hw r (.tail _ hr), List.mem_cons, eq_comm]

/-- A ternary table holds the rows written into it, and `junk` adds none. -/
theorem tab3_has {rows : List (Nat × Nat × Nat)} {junk : List UInt8} (hj : junk.length < 12)
    (hw : ∀ r ∈ rows, r.1 < 2 ^ 32 ∧ r.2.1 < 2 ^ 32 ∧ r.2.2 < 2 ^ 32) {x y z : Nat} :
    (tab3 rows junk).Has x y z ↔ (x, y, z) ∈ rows := by
  induction rows with
  | nil => simp [Rel3.Has, Rel3.rows, tab3, size_ofBytes, Nat.div_eq_of_lt hj]
  | cons r rows ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hw r (.head _)
    have key : (tab3 (r :: rows) junk).Has x y z ↔
        r = (x, y, z) ∨ (tab3 rows junk).Has x y z := by
      simp only [tab3, List.flatMap_cons]
      rw [List.append_assoc]
      refine (rows_cons (k := 12) (by decide) rfl fun w => w 0 = x ∧ w 4 = y ∧ w 8 = z).trans
        (or_congr_left ?_)
      rw [List.append_assoc, u32At_le32 h₁, u32At_skip, u32At_skip, List.append_assoc,
        u32At_le32 h₂, u32At_skip, u32At_le32 h₃, Prod.ext_iff, Prod.ext_iff]
    rw [key, ih fun r hr => hw r (.tail _ hr), List.mem_cons, eq_comm]

/-! ## 3. The compact form of `subset_base` -/

/-- `subset_base` as rustc writes it for the official engine: a pair of `subset_everywhere` has a
row for every point. -/
def writtenOut (f : Facts) : Rel3 :=
  tab3 (f.subset_base.toList ++
    f.subset_everywhere.toList.flatMap fun r => (List.range f.nPoints).map fun p => (r.1, r.2, p))

/-- It has the rows that the two tables stand for. So `check_written_out` in `Check.lean` is not
about nothing. (A number of points is a `u32`.) -/
theorem written_out {f : Facts} (hp : f.nPoints ≤ 2 ^ 32) {a b p : Nat} :
    (writtenOut f).Has a b p ↔ SubsetBase f a b p := by
  rw [writtenOut, tab3_has (by decide) ?_]
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, Prod.ext_iff,
      Rel3.mem_toList, SubsetBase, ← Rel2.mem_toList]
    grind
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    rintro _ (h | ⟨r, h, q, hq, rfl⟩)
    · obtain ⟨i, -, h₁, h₂, h₃⟩ := Rel3.mem_toList.1 h
      exact ⟨h₁ ▸ u32At_lt .., h₂ ▸ u32At_lt .., h₃ ▸ u32At_lt ..⟩
    · obtain ⟨i, -, h₁, h₂⟩ := Rel2.mem_toList.1 h
      exact ⟨h₁ ▸ u32At_lt .., h₂ ▸ u32At_lt .., Nat.lt_of_lt_of_le hq hp⟩

/-! ## 4. Tiny programs

Ids of different kinds never coincide (origins 10 and 11, loan 20, variable 30, paths 40 and
41, points 0 to 3), so a mix-up of columns anywhere would break these proofs. -/

section Examples
attribute [local simp] tab1_has tab2_has tab3_has

/-- Four points in a row and no other facts. -/
def line : Facts where
  nPoints := 4
  nOrigins := 12
  nLoans := 21
  nVars := 31
  nPaths := 42
  loan_issued_at := tab3 []
  universal_region := tab1 []
  cfg_edge := tab2 [(0, 1), (1, 2), (2, 3)]
  loan_killed_at := tab2 []
  subset_base := tab3 []
  subset_everywhere := tab2 []
  loan_invalidated_at := tab2 []
  var_used_at := tab2 []
  var_defined_at := tab2 []
  var_dropped_at := tab2 []
  use_of_var_derefs_origin := tab2 []
  drop_of_var_derefs_origin := tab2 []
  child_path := tab2 []
  path_is_var := tab2 []
  path_assigned_at_base := tab2 []
  path_moved_at_base := tab2 []
  path_accessed_at_base := tab2 []
  known_placeholder_subset := tab2 []
  placeholder := tab2 []

/-- A loan, held by the variable `r`.
```text
0:  let r = &mut *b;    issues loan 20 into origin 10, part of the type of r (variable 30)
1:  ...
2:  *b = 1;             invalidates loan 20
3:  ...
```
`uses` holds the rows of `var_used_at`, `kills` those of `loan_killed_at`. -/
def borrow (uses kills : List (Nat × Nat)) : Facts := { line with
  loan_issued_at := tab3 [(10, 20, 0)]
  loan_invalidated_at := tab2 [(2, 20)]
  loan_killed_at := tab2 kills
  var_defined_at := tab2 [(30, 0)]
  var_used_at := tab2 uses
  use_of_var_derefs_origin := tab2 [(30, 10)] }

/-- `r` is used at point 3, after `*b` was written: that write is the one error. -/
theorem borrow_error {l p : Nat} : LoanError (borrow [(30, 3)] []) l p ↔ l = 20 ∧ p = 2 := by
  constructor
  · rintro ⟨h, _⟩
    simp [borrow] at h
    exact ⟨h.2, h.1⟩
  · rintro ⟨rfl, rfl⟩
    have v₃ : VarLiveOnEntry (borrow [(30, 3)] []) 30 3 := .base (by simp [borrow])
    have v₂ := v₃.step (point1 := 2) (by simp [borrow, line]) (by simp [borrow])
    have v₁ := v₂.step (point1 := 1) (by simp [borrow, line]) (by simp [borrow])
    have live : ∀ {p}, VarLiveOnEntry (borrow [(30, 3)] []) 30 p →
        OriginLiveOnEntry (borrow [(30, 3)] []) 10 p :=
      fun h => .inr (.inl ⟨30, h, by simp [borrow]⟩)
    have c₀ : OriginContainsLoanOnEntry (borrow [(30, 3)] []) 10 20 0 := .base (by simp [borrow])
    have c₁ := c₀.step (by simp [borrow]) (by simp [borrow, line]) (live v₁)
    have c₂ := c₁.step (by simp [borrow]) (by simp [borrow, line]) (live v₂)
    exact ⟨by simp [borrow], 10, c₂, live v₂⟩

/-- The same program, but point 1 is `b = other`: from then on `*b` is a different place, so the
loan is killed there and the write is fine. -/
theorem borrow_killed {l p : Nat} : ¬ LoanError (borrow [(30, 3)] [(20, 1)]) l p := by
  have early : ∀ {o l p}, OriginContainsLoanOnEntry (borrow [(30, 3)] [(20, 1)]) o l p →
      l = 20 ∧ p ≤ 1 := by
    intro o l p h
    induction h with
    | base h => simp [borrow] at h; omega
    | subset _ _ ih => exact ih
    | step _ hk he _ ih => simp [borrow, line] at hk he; omega
  rintro ⟨h, o, hc, _⟩
  have := early hc
  simp [borrow] at h
  omega

/-- The same program, but `r` is last used at point 1, so nothing holds the loan at point 2. -/
theorem borrow_dead {l p : Nat} : ¬ LoanError (borrow [(30, 1)] []) l p := by
  have early : ∀ {v p}, VarLiveOnEntry (borrow [(30, 1)] []) v p → p ≤ 1 := by
    intro v p h
    induction h with
    | base h => simp [borrow] at h; omega
    | step _ he _ ih => simp [borrow, line] at he; omega
  rintro ⟨h, o, _, ⟨v, _, hd⟩ | ⟨v, hv, _⟩ | ⟨hu, _⟩⟩
  · simp [borrow, line] at hd
  · have := early hv
    simp [borrow] at h
    omega
  · simp [borrow, line] at hu

/-- Moving a struct, then using a field.
```text
0:  let x = make();    assigns x, path 40
1:  drop(x);           moves x
2:  ...
3:  use(x.f);          accesses x.f, path 41, a child of x
```
`assigns` holds the rows of `path_assigned_at_base`. -/
def move (assigns : List (Nat × Nat)) : Facts := { line with
  child_path := tab2 [(41, 40)]
  path_assigned_at_base := tab2 assigns
  path_moved_at_base := tab2 [(40, 1)]
  path_accessed_at_base := tab2 [(41, 3)] }

/-- `x` is the only ancestor, of `x.f`. -/
theorem ancestor_move {assigns : List (Nat × Nat)} {a m : Nat} :
    AncestorPath (move assigns) a m ↔ a = 40 ∧ m = 41 := by
  constructor
  · intro h
    induction h with
    | base h => simp [move] at h; omega
    | step _ h ih => simp [move] at h; omega
  · rintro ⟨rfl, rfl⟩
    exact .base (by simp [move])

/-- The only access is that of the field, at point 3. -/
theorem accessed_move {assigns : List (Nat × Nat)} {m p : Nat} :
    PathAccessedAt (move assigns) m p ↔ m = 41 ∧ p = 3 := by
  constructor
  · intro h
    induction h with
    | base h => simpa [move] using h
    | child _ hc ih => have := (ancestor_move).1 hc; omega
  · rintro ⟨rfl, rfl⟩
    exact .base (by simp [move])

/-- The field was moved with the struct: the access is the one error. -/
theorem move_error {m p : Nat} : MoveError (move [(40, 0)]) m p ↔ m = 41 ∧ p = 3 := by
  constructor
  · rintro ⟨_, _, _, ha⟩
    exact accessed_move.1 ha
  · rintro ⟨rfl, rfl⟩
    have moved : PathMovedAt (move [(40, 0)]) 41 1 :=
      .child (.base (by simp [move])) (ancestor_move.2 ⟨rfl, rfl⟩)
    have notAssigned : ¬ PathAssignedAt (move [(40, 0)]) 41 2 := by
      rw [assigned_iff_up]
      simp [move]
    exact ⟨2, .step (.base moved) (by simp [move, line]) notAssigned, by simp [move, line],
      accessed_move.2 ⟨rfl, rfl⟩⟩

/-- The same program, but point 2 assigns `x` again, and with it the field. -/
theorem move_reassigned {m p : Nat} : ¬ MoveError (move [(40, 0), (40, 2)]) m p := by
  rintro ⟨s, hu, he, ha⟩
  obtain ⟨rfl, rfl⟩ := accessed_move.1 ha
  obtain rfl : s = 2 := by simp [move, line] at he; omega
  cases hu with
  | base h => rw [moved_iff_up] at h; simp [move] at h
  | step _ _ h => exact h (.child (.base (by simp [move])) (ancestor_move.2 ⟨rfl, rfl⟩))

/-- `fn f<'a, 'b>(x: &'a T) -> &'b T { x }`: at point 0 the body needs `'a: 'b` (origins 10
and 11). `known` holds the rows of `known_placeholder_subset`, the declared relations. -/
def outlives (known : List (Nat × Nat)) : Facts := { line with
  universal_region := tab1 [10, 11]
  subset_base := tab3 [(10, 11, 0)]
  known_placeholder_subset := tab2 known }

/-- The relation holds from point 0 on, because both origins are live at every cfg node. -/
theorem subset_outlives {known : List (Nat × Nat)} {a b p : Nat} :
    Subset (outlives known) a b p ↔ a = 10 ∧ b = 11 ∧ p ≤ 3 := by
  constructor
  · intro h
    induction h with
    | base h => simp [SubsetBase, outlives, line] at h; omega
    | trans _ _ ih₁ ih₂ => omega
    | step _ he _ _ ih => simp [outlives, line] at he; omega
  · have next : ∀ {p}, Subset (outlives known) 10 11 p → p < 3 →
        Subset (outlives known) 10 11 (p + 1) := by
      intro p h hp
      have he : (outlives known).cfg_edge.Has p (p + 1) := by simp [outlives, line]; omega
      exact h.step he (.inr (.inr ⟨by simp [outlives], p, .inr he⟩))
        (.inr (.inr ⟨by simp [outlives], p, .inr he⟩))
    rintro ⟨rfl, rfl, hp⟩
    induction p with
    | zero => exact .base (.inl (by simp [outlives]))
    | succ p ih => exact next (ih (by omega)) (by omega)

/-- Declaring the opposite relation does not help: the error is reported at every point. -/
theorem outlives_error {a b p : Nat} :
    SubsetError (outlives [(11, 10)]) a b p ↔ a = 10 ∧ b = 11 ∧ p ≤ 3 := by
  rw [SubsetError, subset_outlives]
  refine ⟨fun h => h.1, ?_⟩
  rintro ⟨rfl, rfl, hp⟩
  refine ⟨⟨rfl, rfl, hp⟩, by simp [outlives], by simp [outlives], ?_, by decide⟩
  have known : ∀ {a b}, KnownPlaceholderSubset (outlives [(11, 10)]) a b → a = 11 := by
    intro a b h
    induction h with
    | base h => simp [outlives] at h; omega
    | step _ _ ih => exact ih
  exact fun h => absurd (known h) (by decide)

/-- With the relation declared there is no error. -/
theorem outlives_declared {a b p : Nat} : ¬ SubsetError (outlives [(10, 11)]) a b p := by
  rintro ⟨hs, _, _, hk, _⟩
  obtain ⟨rfl, rfl, _⟩ := subset_outlives.1 hs
  exact hk (.base (by simp [outlives]))

/-- The same function in the compact form: `'a: 'b` is required at every point. -/
def outlivesEverywhere (known : List (Nat × Nat)) : Facts := { line with
  universal_region := tab1 [10, 11]
  subset_everywhere := tab2 [(10, 11)]
  known_placeholder_subset := tab2 known }

/-- The pair counts at the points 0 to 3 and nowhere else. -/
theorem subset_everywhere {known : List (Nat × Nat)} {a b p : Nat} :
    Subset (outlivesEverywhere known) a b p ↔ a = 10 ∧ b = 11 ∧ p ≤ 3 := by
  constructor
  · intro h
    induction h with
    | base h => simp [SubsetBase, outlivesEverywhere, line] at h; omega
    | trans _ _ ih₁ ih₂ => omega
    | step _ he _ _ ih => simp [outlivesEverywhere, line] at he; omega
  · rintro ⟨rfl, rfl, hp⟩
    exact .base (.inr ⟨by simp [outlivesEverywhere], by simp [outlivesEverywhere, line]; omega⟩)

/-- It has the same errors. -/
theorem everywhere_error {a b p : Nat} :
    SubsetError (outlivesEverywhere [(11, 10)]) a b p ↔ a = 10 ∧ b = 11 ∧ p ≤ 3 := by
  rw [SubsetError, subset_everywhere]
  refine ⟨fun h => h.1, ?_⟩
  rintro ⟨rfl, rfl, hp⟩
  refine ⟨⟨rfl, rfl, hp⟩, by simp [outlivesEverywhere], by simp [outlivesEverywhere], ?_, by decide⟩
  have known : ∀ {a b}, KnownPlaceholderSubset (outlivesEverywhere [(11, 10)]) a b → a = 11 := by
    intro a b h
    induction h with
    | base h => simp [outlivesEverywhere] at h; omega
    | step _ _ ih => exact ih
  exact fun h => absurd (known h) (by decide)

/-- The examples are well-formed, so the checker has to answer on them. -/
theorem examples_wf : (borrow [(30, 3)] []).WF ∧ (borrow [(30, 3)] [(20, 1)]).WF ∧
    (borrow [(30, 1)] []).WF ∧ (move [(40, 0)]).WF ∧ (move [(40, 0), (40, 2)]).WF ∧
    (outlives [(11, 10)]).WF ∧ (outlives [(10, 11)]).WF ∧ (outlivesEverywhere [(11, 10)]).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;>
    simp [borrow, move, outlives, outlivesEverywhere, line] <;> omega

end Examples

end VP.Sanity
