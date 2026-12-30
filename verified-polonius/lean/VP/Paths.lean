/-
# Move paths, 63 at a time

Moving, assigning or accessing a path does the same to everything below it. `cover` turns facts
about paths into facts about a group of up to 63 paths, with that rule built in.
-/
import VP.Fixpoint
import VP.Theory

namespace VP.Paths

/-- Bit `j` of entry `a`: the path `items[lo + j]` is `a` or below `a`. `child` lists the edges
from children to parents, `np` is the number of paths. -/
def cover (child : Edges) (np : Nat) (items : Array Nat) (lo hi : Nat) : Array Nat :=
  child.flow (fun v _ _ => v) (by shrinks) (unitBits items lo hi 0 (Array.replicate np 0))

/-! ## Contracts -/

/-- Number `j` of the group `items[lo ..< hi]` is `m`. -/
def Member (items : Array Nat) (lo hi j m : Nat) : Prop :=
  j < W ∧ lo + j < hi ∧ rd items (lo + j) = m

variable {f : Facts} {child : Edges} {items x : Array Nat} {lo hi n : Nat} {r : Rel2}

/-- A search from many seeds finds what the searches from one of them find together. -/
theorem reach_iff_exists_seed {s ex en : Nat → Prop} {adj : Nat → Nat → Prop} {p : Nat} :
    Reach s adj ex en p ↔ ∃ m, s m ∧ Reach (· = m) adj ex en p := by
  constructor
  · intro h
    induction h with
    | seed h => exact ⟨_, h, .seed rfl⟩
    | step _ hx ha hn ih => obtain ⟨m, hm, ih⟩ := ih; exact ⟨m, hm, .step ih hx ha hn⟩
  · rintro ⟨m, hm, h⟩
    exact Theory.reach_of_seeds (fun _ e => .seed (e ▸ hm)) h

/-- Bit `j` at `a`: path `j` of the group is `a` or below `a`. -/
theorem testBit_cover (hc : child.Is f.nPaths f.nPaths f.child_path.Has) (a j : Nat) :
    (rd (cover child f.nPaths items lo hi) a).testBit j = true ↔
      ∃ m, Member items lo hi j m ∧ m < f.nPaths ∧ Theory.Up f m a := by
  rw [cover, Edges.flow_spec hc (by simp [size_unitBits]) (ok := fun _ _ _ => True) (by simp),
    reach_iff_exists_seed]
  simp [testBit_unitBits, rd_replicate, Member, and_assoc]

/-- What is below a path in range is in range. -/
theorem lt_of_up (hc : child.Is f.nPaths f.nPaths f.child_path.Has) {m a : Nat}
    (h : Theory.Up f m a) (ha : a < f.nPaths) : m < f.nPaths := by
  cases (Theory.up_iff_down f).1 h with
  | seed h => exact h ▸ ha
  | step _ _ h _ => exact (hc.bound _ _ h).1

/-- For a table `r` of rows `(path, point)`: bit `j` at `p` says that path `j` of the group, or one
above it, has a row at `p`. With `Theory.moved_iff_up` and its siblings this is `PathMovedAt`,
`PathAssignedAt` or `PathAccessedAt`. -/
theorem testBit_scatter_cover (hc : child.Is f.nPaths f.nPaths f.child_path.Has)
    (h : r.scatter? f.nPaths n (cover child f.nPaths items lo hi) (Array.replicate n 0) = some x)
    (p j : Nat) : (rd x p).testBit j = true ↔
      ∃ m, Member items lo hi j m ∧ ∃ a, Theory.Up f m a ∧ r.Has a p := by
  obtain ⟨_, hr, hx⟩ := Rel2.scatter?_some h
  simp only [hx, testBit_cover hc, rd_replicate, Array.size_replicate]
  constructor
  · rintro (h | ⟨_, a, ha, m, hm, _, hu⟩)
    · simp at h
    · exact ⟨m, hm, a, hu, ha⟩
  · rintro ⟨m, hm, a, hu, ha⟩
    exact .inr ⟨(hr _ _ ha).2, a, ha, m, hm, lt_of_up hc hu (hr _ _ ha).1, hu⟩

end VP.Paths
