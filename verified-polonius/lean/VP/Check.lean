/-
# The checker and its correctness
-/
import VP.Moves
import VP.Exact

namespace VP

/-- All errors of one function, or `none` if an id in the input is out of range. -/
def check (f : Facts) : Option Output := do
  let cfg ← f.cfg_edge.edges? f.nPoints f.nPoints
  let moveErrors ← Moves.errors? f cfg
  let us ← f.universal_region.column? f.nOrigins
  let st ← f.static?
  let pairs ← Filter.subsets? f st us
  let rows ← Filter.loans? f cfg st us
  if pairs.isEmpty && rows.isEmpty then
    return { loanErrors := #[], subsetErrors := #[], moveErrors }
  let (loanErrors, subsetErrors) ← Exact.run? f cfg st us pairs rows
  return { loanErrors, subsetErrors, moveErrors }

/-- The checker reports exactly the errors defined by the rules. -/
theorem check_correct {f : Facts} {out : Output} (h : check f = some out) : out.Correct f := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨cfg, hcfg, mv, hmv, us, hus, st, hst, pairs, hpairs, rows, hrows, h⟩ := h
  have cfgIs := Rel2.edges?_some hcfg
  have ⟨usMem, usLt⟩ := Rel1.column?_some hus
  have stIs : Filter.StaticIs f st := Facts.static?_some hst
  have pairsMem := Filter.subsets?_some stIs usMem usLt hpairs
  have ⟨rowsAll, rowsOk⟩ := Filter.loans?_some cfgIs stIs usMem hrows
  have moves := Moves.errors?_some cfgIs hmv
  split at h
  · next hempty =>
    cases h
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hempty
    obtain ⟨rfl, rfl⟩ := hempty
    refine ⟨fun l p => ?_, fun a b p => ?_, moves⟩
    · exact ⟨fun h => by simp at h, fun h => absurd (rowsAll l p h) (by simp)⟩
    · refine ⟨fun h => by simp at h, fun h => ?_⟩
      have ⟨ha, hb, hne, hk, hr⟩ := Theory.subsetError_filter f h
      exact absurd ((pairsMem a b).2 ⟨ha, hb, hne, hk, hr⟩) (by simp)
  · rw [Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨E, S⟩, hrun, h⟩ := h
    cases h
    have ⟨hE, hS⟩ := Exact.run?_some cfgIs stIs usMem usLt
      (fun a b h => have ⟨ha, hb, hne, _, hr⟩ := (pairsMem a b).1 h; ⟨ha, hb, hne, hr⟩)
      (fun p l h => (rowsOk p l h).2) hrun
    refine ⟨fun l p => ?_, fun a b p => ?_, moves⟩
    · rw [hE]
      exact ⟨fun ⟨hr, hl⟩ => ⟨(rowsOk p l hr).1, hl⟩, fun h => ⟨rowsAll l p h, h.2⟩⟩
    · rw [hS, pairsMem]
      constructor
      · rintro ⟨⟨ha, hb, hne, hk, _⟩, hs⟩; exact ⟨hs, ha, hb, hk, hne⟩
      · rintro ⟨hs, ha, hb, hk, hne⟩; exact ⟨⟨ha, hb, hne, hk, Theory.subset_static f hs⟩, hs⟩

/-- `subset_everywhere` changes nothing. Take the input that rustc gives the official engine, where
the single table `t` has all the rows that the two tables of `f` stand for: the checker's answer on
`f` is correct for that input. (There always is such a table: `written_out` in `Sanity.lean`.) -/
theorem check_written_out {f : Facts} {t : Rel3} {out : Output}
    (ht : ∀ a b p, t.Has a b p ↔ Spec.SubsetBase f a b p) (h : check f = some out) :
    out.Correct { f with subset_base := t, subset_everywhere := ⟨.empty⟩ } := by
  exact (check_correct h).written_out ht

/-- It gives up only on input with an id out of range. -/
theorem check_total {f : Facts} (h : check f = none) : ¬ f.WF := by
  intro wf
  simp only [check, Option.bind_eq_bind, Option.bind_eq_none_iff, Option.pure_def] at h
  match hcfg : f.cfg_edge.edges? f.nPoints f.nPoints with
  | none =>
    obtain ⟨p, q, hr, hn⟩ := Rel2.edges?_none hcfg
    exact hn (wf.cfg_edge p q hr)
  | some cfg =>
  match hmv : Moves.errors? f cfg with
  | none => exact Moves.errors?_none hmv wf
  | some mv =>
  match hus : f.universal_region.column? f.nOrigins with
  | none =>
    obtain ⟨u, hu, hn⟩ := Rel1.column?_none hus
    exact hn (wf.universal_region u hu)
  | some us =>
  match hst : f.static? with
  | none => exact Facts.static?_none hst wf
  | some st =>
  match hpairs : Filter.subsets? f st us with
  | none => exact Filter.subsets?_none hpairs wf
  | some pairs =>
  match hrows : Filter.loans? f cfg st us with
  | none => exact Filter.loans?_none hrows wf
  | some rows =>
    have h := h cfg hcfg mv hmv us hus st hst pairs hpairs rows hrows
    split at h
    · cases h
    · match hrun : Exact.run? f cfg st us pairs rows with
      | none => exact Exact.run?_none hrun wf
      | some (E, S) => simp [hrun] at h

end VP
