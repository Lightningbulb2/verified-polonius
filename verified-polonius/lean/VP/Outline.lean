/-
# Outlines: the input of the quick check, and what it means

Almost every function that anybody publishes is accepted already by the default borrow checker. While
rustc finds that out, it computes for every region the places where it may matter. The quick check does
not compute this again. It gets the result together with a short description of the function, and
verifies in one pass that nothing is missing from it.

This file says what such an *outline* consists of, and (`Describes`) what has to be true of one that rustc
makes. Like `Spec.lean` it contains no algorithm.
-/
import VP.Spec

namespace VP

/-- Words, each a little-endian `u32`. -/
structure Outline where
  bytes : ByteArray
deriving Inhabited

namespace Outline
variable (c : Outline)

/-- Word `i`, or 0 past the end. -/
def word (i : Nat) : Nat := if 4 * i + 4 ≤ c.bytes.size then u32At c.bytes (4 * i) else 0

/-! ## Tables

The first words say for each table at which word it starts and how many rows it has. -/

def start (t : Nat) : Nat := c.word (2 * t)
def rows (t : Nat) : Nat := c.word (2 * t + 1)

/-- Column `j` of row `i` in table `t`, which has `arity` columns. -/
def cell (t arity i j : Nat) : Nat := c.word (c.start t + arity * i + j)

/-! Constraints: `edgeFrom i` outlives `edgeTo i`, somewhere. -/
def edges : Nat := c.rows 0
def edgeFrom (i : Nat) : Nat := c.cell 0 2 i 0
def edgeTo (i : Nat) : Nat := c.cell 0 2 i 1

/-! What rustc claims about region `r`.
* `flags r`: bit 0 if a loan may get there, bit 1 if it matters everywhere;
* the intervals `spanFrom r ≤ i < spanTo r`: where it matters.

Column 1 is for `ends`, below. -/
def flags (r : Nat) : Nat := c.cell 1 4 r 0
def spanFrom (r : Nat) : Nat := c.cell 1 4 r 2
def spanTo (r : Nat) : Nat := c.cell 1 4 r 3

/-! Universal regions. Column 1 is for `known`. -/
def universals : Nat := c.rows 2
def universal (j : Nat) : Nat := c.cell 2 2 j 0

/-! Sets of universal regions. The one with number `j` belongs to group `j / 32`, and has bit `j % 32` in the
words of this group. Table 11 says where these words are, but not for the first group. If there is no other,
the table is empty. -/
def groups : Nat := c.rows 11
def endsAt (g : Nat) : Nat := c.cell 11 2 g 0
def knownAt (g : Nat) : Nat := c.cell 11 2 g 1

/-- What region `r` has to outlive, according to rustc: the word for group `g`. -/
def ends (g r : Nat) : Nat := if g = 0 then c.cell 1 4 r 1 else c.word (c.endsAt g + r)

/-- What universal region number `i` is known to outlive: the word for group `g`. -/
def known (g i : Nat) : Nat := if g = 0 then c.cell 2 2 i 1 else c.word (c.knownAt g + i)

/-! Loans: region and location. If accesses conflict with loan `l` at a location where its region
matters, then also these locations, the locations that kill it, and the intervals of its scope: where the
loan may get to. -/
def loans : Nat := c.rows 3
def loanRegion (l : Nat) : Nat := c.cell 3 8 l 0
def loanAt (l : Nat) : Nat := c.cell 3 8 l 1
def scopeFrom (l : Nat) : Nat := c.cell 3 8 l 2
def scopeTo (l : Nat) : Nat := c.cell 3 8 l 3
def conflictFrom (l : Nat) : Nat := c.cell 3 8 l 4
def conflictTo (l : Nat) : Nat := c.cell 3 8 l 5
def killFrom (l : Nat) : Nat := c.cell 3 8 l 6
def killTo (l : Nat) : Nat := c.cell 3 8 l 7

/-! Holders: a variable (or what its destructor may touch) with the regions `regionFrom x ≤ r < regionTo x`.
Also the intervals where it is live, and the locations where it is used (or dropped) and where it is
defined; but if `useFrom x` is 0, rustc did not collect them.

The destructor of a variable that was moved out does nothing. So for a destructor there can be more: the
intervals where the variable may hold a value, the locations where it or a part of it gets one, and
locations where all of it is moved out. If `fillFrom x` is 0, there is nothing of that. -/
def holders : Nat := c.rows 4
def regionFrom (x : Nat) : Nat := c.cell 4 14 x 0
def regionTo (x : Nat) : Nat := c.cell 4 14 x 1
def liveFrom (x : Nat) : Nat := c.cell 4 14 x 2
def liveTo (x : Nat) : Nat := c.cell 4 14 x 3
def useFrom (x : Nat) : Nat := c.cell 4 14 x 4
def useTo (x : Nat) : Nat := c.cell 4 14 x 5
def defFrom (x : Nat) : Nat := c.cell 4 14 x 6
def defTo (x : Nat) : Nat := c.cell 4 14 x 7
def fullFrom (x : Nat) : Nat := c.cell 4 14 x 8
def fullTo (x : Nat) : Nat := c.cell 4 14 x 9
def fillFrom (x : Nat) : Nat := c.cell 4 14 x 10
def fillTo (x : Nat) : Nat := c.cell 4 14 x 11
def moveFrom (x : Nat) : Nat := c.cell 4 14 x 12
def moveTo (x : Nat) : Nat := c.cell 4 14 x 13

/-! Intervals of locations, both ends included; and single locations. -/
def first (i : Nat) : Nat := c.cell 5 2 i 0
def last (i : Nat) : Nat := c.cell 5 2 i 1
def location (i : Nat) : Nat := c.cell 6 1 i 0

/-! Blocks. Block `k` has the locations from `blockStart k` up to, not including, `blockStart (k + 1)`;
there is one row more than there are blocks. Entries `predFrom k ≤ i < predFrom (k + 1)` of table 8 are its
predecessors, and entries `succFrom k ≤ i < succFrom (k + 1)` of table 9 its successors. -/
def blocks : Nat := c.rows 7 - 1
def blockStart (k : Nat) : Nat := c.cell 7 3 k 0
def predFrom (k : Nat) : Nat := c.cell 7 3 k 1
def succFrom (k : Nat) : Nat := c.cell 7 3 k 2
def pred (i : Nat) : Nat := c.cell 8 1 i 0
def succ (i : Nat) : Nat := c.cell 9 1 i 0

/-- The block of each location: only a hint, about which nothing is assumed. -/
def blockOf (k : Nat) : Nat := c.cell 10 1 k 0

/-! ## Meaning -/

/-- Location `k` is in one of the intervals `a ≤ i < b`. -/
def In (a b k : Nat) : Prop := ∃ i, a ≤ i ∧ i < b ∧ c.first i ≤ k ∧ k ≤ c.last i

/-- Location `k` is listed among the entries `a ≤ i < b`. -/
def Listed (a b k : Nat) : Prop := ∃ i, a ≤ i ∧ i < b ∧ c.location i = k

/-- According to the outline, region `r` matters at location `k`. -/
def Matters (r k : Nat) : Prop := (c.flags r).testBit 1 = true ∨ c.In (c.spanFrom r) (c.spanTo r) k

/-- It says that region `r` has to outlive universal region number `j`, -/
def Outlives (r j : Nat) : Prop := (c.ends (j / 32) r).testBit (j % 32) = true

/-- or that universal region number `i` is known to. -/
def Known (i j : Nat) : Prop := (c.known (j / 32) i).testBit (j % 32) = true

/-- A condition: universal region `a` has to outlive `b`, but this is not known. If the function is a
closure, then maybe its creator knows it. -/
def Condition (a b : Nat) : Prop := ∃ i j, i < c.universals ∧ j < c.universals ∧
  c.universal i = a ∧ c.universal j = b ∧ c.Outlives a j ∧ ¬ c.Known i j

/-- Holder `x` has region `r`; all `uses` are listed, if any are; and what is listed as a definition is one
according to `defines`. -/
structure Holds (x r : Nat) (uses defines : Nat → Prop) : Prop where
  holder : x < c.holders
  lower : c.regionFrom x ≤ r
  upper : r < c.regionTo x
  uses : c.useFrom x ≠ 0 → ∀ p, uses p → c.Listed (c.useFrom x) (c.useTo x) (p / 2)
  defines : ∀ k, c.Listed (c.defFrom x) (c.defTo x) k → defines (2 * k + 1)

/-- Holder `x` says when variable `v` holds a value. All locations are listed where a part of `v` gets one,
if any are; and what is listed as a move moves all of `v` out, and no part of it gets a value there. -/
structure Fills (f : Facts) (x v : Nat) : Prop where
  fills : c.fillFrom x ≠ 0 → ∀ m p, Spec.PathBeginsWithVar f m v → Spec.PathAssignedAt f m p →
    c.Listed (c.fillFrom x) (c.fillTo x) (p / 2)
  moves : ∀ k, c.Listed (c.moveFrom x) (c.moveTo x) k → ∀ m, Spec.PathBeginsWithVar f m v →
    Spec.PathMovedAt f m (2 * k + 1) ∧ ¬ Spec.PathAssignedAt f m (2 * k + 1)

/-- The outline `c` describes the function whose official facts are `f`. In these facts, location `k` has
two points: `2 * k` before the statement and `2 * k + 1` in its middle. -/
structure Describes (f : Facts) : Prop where
  /-- Every constraint is there. -/
  edge : ∀ a b p, Spec.SubsetBase f a b p → ∃ i, i < c.edges ∧ c.edgeFrom i = a ∧ c.edgeTo i = b
  /-- Every universal region is there, -/
  universal : ∀ u, f.universal_region.Has u → ∃ j, j < c.universals ∧ c.universal j = u
  /-- and what is said to be known is. -/
  known : ∀ i j, i < c.universals → j < c.universals → c.Known i j →
    c.universal i = c.universal j ∨ Spec.KnownPlaceholderSubset f (c.universal i) (c.universal j)
  loan : ∀ o l p, f.loan_issued_at.Has o l p →
    l < c.loans ∧ c.loanRegion l = o ∧ 2 * c.loanAt l + 1 = p
  /-- Every conflict is listed, unless the region of the loan does not matter there. If anything is listed, then
  conflicts outside of the scope may be missing, too: the check verifies that the loan does not leave it. -/
  conflict : ∀ p l, f.loan_invalidated_at.Has p l → ∃ k, p = 2 * k ∧
    (c.Listed (c.conflictFrom l) (c.conflictTo l) k ∨ ¬ c.Matters (c.loanRegion l) k ∨
      c.conflictFrom l < c.conflictTo l ∧ ¬ c.In (c.scopeFrom l) (c.scopeTo l) k)
  /-- Loans are killed where the outline says so. -/
  kill : ∀ l k, l < c.loans → c.Listed (c.killFrom l) (c.killTo l) k →
    f.loan_killed_at.Has l (2 * k + 1)
  /-- If there are loans, then every region of a variable has a holder with its uses, -/
  use : 0 < c.loans → ∀ v o, f.use_of_var_derefs_origin.Has v o →
    ∃ x, c.Holds x o (f.var_used_at.Has v) (f.var_defined_at.Has v) ∧ c.fillFrom x = 0
  /-- and what a destructor may touch has one with its drops. -/
  drop : 0 < c.loans → ∀ v o, f.drop_of_var_derefs_origin.Has v o →
    ∃ x, c.Holds x o (f.var_dropped_at.Has v) (f.var_defined_at.Has v) ∧ c.Fills f x v
  /-- If there are loans, then control flows through a statement, to the next one of the block, or from the
  end of a block to the start of a successor. -/
  flow : 0 < c.loans → ∀ p q, f.cfg_edge.Has p q → ∃ k, (p = 2 * k ∧ q = 2 * k + 1) ∨ (p = 2 * k + 1 ∧
    ((q = 2 * (k + 1) ∧ ∀ i, i ≤ c.blocks → c.blockStart i ≠ k + 1) ∨
     ∃ i j, i < c.blocks ∧ j < c.blocks ∧ c.blockStart (i + 1) = k + 1 ∧ q = 2 * c.blockStart j ∧
      (∃ e, c.predFrom j ≤ e ∧ e < c.predFrom (j + 1) ∧ c.pred e = i) ∧
      (∃ e, c.succFrom i ≤ e ∧ e < c.succFrom (i + 1) ∧ c.succ e = j)))

end Outline
end VP
