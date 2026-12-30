/-
# Whole programs

The invariant of a running program: the functions that wait and the running one are the levels of a system, and the
invariant of `Safety/Invariant.lean` holds there. It holds when `main` begins, and each step keeps it (`machine_step`).

If all functions passed the check of `Safety/Gaps.lean`, too, then no more is missing than what this check says. If they passed
that of `Safety/Variants.lean`, then the program is always at a node of a function, and what is sure is enough for each step.
-/
import Safety.Simulate

namespace Safety

/-- The functions that wait, for each level below that of the running function `G`: `fn` and `E` have the functions and
their variables, and `T` has what the borrow checker says about them. `L` links the lifetime parameters of `G` to the
lifetimes of its caller. -/
inductive Stack (K : Crate) : List Frame → (Nat → Fn) → (Nat → Var → Option Block) → Snap → Fn →
    (Region → Region → Prop) → Prop
  | nil {G : Fn} : Stack K [] (fun _ => .none) (fun _ _ => none) .empty G fun _ _ => False
  | cons {w : Frame} {ws : List Frame} {fn : Nat → Fn} {E : Nat → Var → Option Block} {T : Snap}
      {L : Region → Region → Prop} {F G : Fn} {d : Var} {f : Nat} {ρ : List Region} {args : List Operand} {next : Node} {unwind : Option Node}
      (rest : Stack K ws fn E T F L) (caller : K[w.fn]? = some F)
      (code : F.code[w.node]? = some (.call d f ρ args next unwind)) (callee : K[f]? = some G) :
      Stack K (w :: ws) (put fn ws.length F) (put E ws.length w.env)
        (below K (put fn ws.length F) ws.length T L w.node) G (link G ρ)

variable {K : Crate}

theorem Stack.facts (hK : ∀ F ∈ K, F.Accepted K) {ws : List Frame} {fn : Nat → Fn} {E : Nat → Var → Option Block}
    {T : Snap} {G : Fn} {L : Region → Region → Prop} (h : Stack K ws fn E T G L) :
    Checked K fn ∧ Waiting T ws.length ∧ (∀ {a u}, L a u → u < G.sig.lifetimes) ∧
      ∀ i, ws.length ≤ i → ∀ x, E i x = none := by
  induction h with
  | nil => exact ⟨fun _ => .inr rfl, .empty, fun h => h.elim, fun _ _ _ => rfl⟩
  | @cons w ws fn E T L F G d f ρ args next unwind rest caller code callee ih =>
    obtain ⟨checked, waiting, _, free⟩ := ih
    refine ⟨fun i => ?_, waiting.push (fun _ => trivial) id, fun h => h.1, fun i hi x => ?_⟩
    · by_cases h : i = ws.length
      · subst h; rw [put_same]; exact .inl (hK F (List.mem_of_getElem? caller))
      · rw [put_other _ _ h]; exact checked i
    · rw [List.length_cons] at hi
      rw [put_other _ _ (by omega)]; exact free i (by omega) x

/-- All functions passed the check of `Safety/Gaps.lean`: `sol f` says what may be missing in the function `f`. No value is
passed to `main`, so it must not have parameters. -/
def Crate.Fills (K : Crate) (sol : Nat → Node → Option Gaps) : Prop :=
  K.main.sig.inputs = [] ∧ ∀ {f : Nat} {F : Fn}, K[f]? = some F → F.fills (sol f) = true

/-- All functions passed the check of `Safety/Variants.lean`. -/
def Crate.Tests (K : Crate) : Prop := ∀ F ∈ K, ∃ g, F.tests g = true

/-- What may be missing for the functions that wait: what the check says, after their arguments were moved away. -/
inductive Waits (K : Crate) (sol : Nat → Node → Option Gaps) : List Frame → (Nat → Lack) → Prop
  | nil : Waits K sol [] fun _ => .any
  | cons {w : Frame} {ws : List Frame} {G : Nat → Lack} {F : Fn} {d : Var} {f : Nat} {ρ : List Region}
      {args : List Operand} {next : Node} {unwind : Option Node} {g g' : Gaps} (rest : Waits K sol ws G)
      (caller : K[w.fn]? = some F) (code : F.code[w.node]? = some (.call d f ρ args next unwind))
      (known : sol w.fn w.node = some g) (moved : g.args args = some g') (live : g'.live.testBit d = true) :
      Waits K sol (w :: ws) (put G ws.length g'.lack)

theorem Waits.free {sol : Nat → Node → Option Gaps} {ws : List Frame} {G : Nat → Lack} (h : Waits K sol ws G) :
    ∀ {i}, ws.length ≤ i → ∀ x, ¬ (G i).live x := by
  induction h with
  | nil => exact fun _ _ => id
  | @cons w ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro i hi x
    rw [List.length_cons] at hi
    rw [put_other _ _ (by omega)]; exact ih (by omega) x

/-- What the check says about a call. -/
theorem Gaps.after_call {g : Gaps} {d : Var} {f : Nat} {ρ : List Region} {args : List Operand} {next : Node}
    {unwind : Option Node} {l : List (Node × Gaps)} (h : g.after (.call d f ρ args next unwind) = some l) :
    ∃ g', g.args args = some g' ∧ g'.live.testBit d = true ∧ (next, g'.fill ⟨d, []⟩) ∈ l ∧
      ∀ {to}, unwind = some to → (to, g'.take ⟨d, []⟩) ∈ l := by
  simp only [Gaps.after, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq] at h
  obtain ⟨g', hg, hd, rfl⟩ := h
  exact ⟨g', hg, hd, .head _, fun h => by simp [h]⟩

/-- What is known about the function that called the running one. -/
theorem Waits.last {sol : Nat → Node → Option Gaps} (hK : K.Fills sol) {w : Frame} {ws : List Frame} {G : Nat → Lack}
    (h : Waits K sol (w :: ws) G) {F : Fn} {d : Var} {f : Nat} {ρ : List Region} {args : List Operand} {next : Node}
    {unwind : Option Node} (caller : K[w.fn]? = some F) (code : F.code[w.node]? = some (.call d f ρ args next unwind)) :
    ∃ (G' : Nat → Lack) (g : Gaps), G = put G' ws.length g.lack ∧ Waits K sol ws G' ∧ g.live.testBit d = true ∧
      (∃ c, sol w.fn next = some c ∧ (g.fill ⟨d, []⟩).le c = true) ∧
      ∀ {to}, unwind = some to → ∃ c, sol w.fn to = some c ∧ (g.take ⟨d, []⟩).le c = true := by
  cases h with
  | cons rest caller' code' known moved live =>
  cases caller.symm.trans caller'
  cases code.symm.trans code'
  obtain ⟨l, hl, leads⟩ := Fn.fills_at (hK.2 caller) code known
  obtain ⟨g', hg, _, hn, hu⟩ := Gaps.after_call hl
  cases moved.symm.trans hg
  exact ⟨_, _, rfl, rest, live, leads hn, fun h => leads (hu h)⟩

/-- The invariant of a running program. -/
def MachineInv (K : Crate) (sol : Nat → Node → Option Gaps) (m : Machine) : Prop :=
  ∃ F fn E T L S, K[m.fn]? = some F ∧ Stack K m.callers fn E T F L ∧
    Inv (running K (put fn m.callers.length F) m.callers.length T L) (enc m.callers.length m.config.node)
      (join E m.callers.length m.config.st) S ∧
    (K.Tests → m.config.node < F.code.length) ∧
    (K.Fills sol → ∃ G g, Waits K sol m.callers G ∧ sol m.fn m.config.node = some g ∧
      Filled (running K (put fn m.callers.length F) m.callers.length T L)
        (Refill (running K (put fn m.callers.length F) m.callers.length T L) (enc m.callers.length m.config.node)
          (join E m.callers.length m.config.st))
        (lacks (put G m.callers.length g.lack)) (join E m.callers.length m.config.st))

theorem Checked.put {fn : Nat → Fn} (h : Checked K fn) {F : Fn} (hF : F.Accepted K) (k : Nat) :
    Checked K (put fn k F) := by
  intro i
  by_cases hi : i = k
  · subst hi; rw [put_same]; exact .inl hF
  · rw [put_other _ _ hi]; exact h i

/-- `main` begins. -/
theorem start_machine (hK : ∀ F ∈ K, F.Accepted K) (sol : Nat → Node → Option Gaps) (inputs : List Int) {F : Fn}
    (hF : K[0]? = some F) : MachineInv K sol (K.start inputs) := by
  have hm : K.main = F := by simp [Crate.main, hF]
  have checked : Checked K (put (fun _ => Fn.none) 0 F) :=
    Checked.put (fun _ => .inr rfl) (hK F (List.mem_of_getElem? hF)) 0
  have ok : (Snap.empty.push 0 ((put (fun _ => Fn.none) 0 F 0).entering K) fun _ _ => False).Ok K
      (put (fun _ => Fn.none) 0 F) := push_ok .empty fun _ _ => trivial
  have nothing : ∀ i, ((Snap.empty.push 0 ((put (fun _ => Fn.none) 0 F 0).entering K) fun _ _ => False).view i).sure =
      .nothing := fun i => by
    by_cases hi : i = 0
    · subst hi; rw [Snap.push_view_same]; rfl
    · rw [Snap.push_view hi]; rfl
  have h₀ : Holds K (put (fun _ => Fn.none) 0 F)
      (Snap.empty.push 0 ((put (fun _ => Fn.none) 0 F 0).entering K) fun _ _ => False) (K.Fills sol)
      (lacks (put (fun _ => .any) 0 (.fresh [])))
      (join (fun _ _ => none) 0 { env := fun _ => none, mem := fun _ => none, next := 0, inputs }) (fun _ => .int) := by
    have empty : ∀ x, (join (fun _ _ => none) 0 { env := fun _ => none, mem := fun _ => none, next := 0, inputs }).env x =
        none := by
      refine fun x => Option.eq_none_iff_forall_ne_some.2 fun b hb => ?_
      obtain ⟨i, x, rfl⟩ := join_named _ _ _ hb
      rw [join_env] at hb
      by_cases hi : i = 0
      · subst hi; rw [put_same] at hb; cases hb
      · rw [put_other _ _ hi] at hb; cases hb
    refine ⟨start_inv empty (fun _ => rfl) (fun ⟨i, _, _, _, _, h⟩ => by rw [nothing] at h; exact h)
      (fun ⟨i, h⟩ => by rw [nothing] at h; exact h), fun _ => ⟨fun ⟨i, x, _, h⟩ => ?_, fun _ ⟨b, hb, _⟩ => ?_⟩⟩
    · by_cases hi : i = 0
      · subst hi; rw [put_same] at h; cases h
      · rw [put_other _ _ hi] at h; exact h.elim
    · rw [empty] at hb; cases hb
  obtain ⟨S, h⟩ := alloc_holds 0 (fun x => still_laws checked rfl ok rfl rfl (by simp [Instr.places])
    (by simp [Instr.subsets]) (fun _ _ => rfl) fun hn => (Sure.Sub.refl _).leads hn
      (fun ⟨i, _, _, _, _, h⟩ => by rw [nothing] at h; exact h)
      (fun _ ⟨i, _, _, h⟩ => by rw [nothing] at h; exact h) (fun e => by cases e) (fun e => by cases e) (fun e => by cases e))
    _ F.alwaysLive (Fn.alwaysLive_nodup F) (fun _ _ => rfl) h₀
  have ⟨inv, fill⟩ := begin_holds _ h fun x hx => by
    rw [put_same] at hx; exact alloc_env _ hx
  refine ⟨F, _, _, _, _, S, hF, .nil, ?_, fun v => ?_, fun w => ?_⟩
  · simpa only [Crate.start, hm, Fn.enter, List.length_nil] using inv
  · obtain ⟨g, hg⟩ := v F (List.mem_of_getElem? hF); exact Fn.tests_node hg
  · obtain ⟨c, hc, le⟩ := Fn.fills_start (w.2 hF)
    refine ⟨_, c, .nil, hc, ?_⟩
    have F₁ := (fill w).change (G := fun _ => .any) (a := F.gaps.lack) (join_named _ _ _)
      (fun h => lacks_live.2 (by
        rw [put_same]; exact List.mem_append_left _ (List.mem_reverse.2 (Fn.gaps_live h))))
      (fun {q} h => Fn.gaps_holes (by
        have h := lacks_hole.1 h
        rw [put_same] at h
        refine ⟨h.1, by simpa using h.2, ?_⟩
        rw [← hm, w.1]; exact Nat.eq_zero_or_pos _))
      (fun _ h => h.elim) fun _ _ => trivial
    simpa only [Crate.start, hm, Fn.enter, List.length_nil] using F₁.le le

/-- **One step of a program** keeps the invariant, and it does not end in an error that the theorem rules out. -/
theorem machine_step (hK : ∀ F ∈ K, F.Accepted K) {sol : Nat → Node → Option Gaps} {m : Machine}
    (h : MachineInv K sol m) :
    match m.step K with
    | .error e => Allowed (K.Fills sol) K.Tests e
    | .ok none => True
    | .ok (some m') => MachineInv K sol m' := by
  obtain ⟨F, fn, E, T, L, S, hF, stack, inv, node, fill⟩ := h
  obtain ⟨checked, waiting, univ, free⟩ := stack.facts hK
  have acc := hK F (List.mem_of_getElem? hF)
  obtain ⟨f₀, ⟨n, s⟩, ws⟩ := m
  simp only at hF stack inv waiting free node fill
  -- what may be missing, if all functions passed the check for it
  obtain ⟨G₀, g, known⟩ : ∃ G g, K.Fills sol → _ := by
    by_cases w : K.Fills sol
    · obtain ⟨G, g, h⟩ := fill w; exact ⟨G, g, fun _ => h⟩
    · exact ⟨fun _ => .any, ⟨0, []⟩, fun h => absurd h w⟩
  simp only [Machine.step, hF]
  cases hc : F.code[n]? with
  | none =>
    refine ⟨by simp [Bad], by simp, fun v => ?_⟩
    have := node v; have := List.getElem?_eq_none_iff.1 hc; omega
  | some c =>
  -- what is sure is enough
  have enough : K.Tests → (F.sure n).Enough c := fun v => by
    obtain ⟨g, hg⟩ := v F (List.mem_of_getElem? hF)
    obtain ⟨k, hk, allows⟩ := Fn.sure_allows hg hc fun h => inv.sure.never (by
      simp only [running, levels, point_start]
      exact ⟨ws.length, by rw [Snap.push_view_same, Fn.view_sure, put_same]; exact h⟩)
    rw [hk]; exact Found.enough allows
  obtain ⟨l, leads⟩ : ∃ l, K.Fills sol → g.after c = some l ∧
      ∀ {m b}, (m, b) ∈ l → ∃ a, sol f₀ m = some a ∧ b.le a = true := by
    by_cases w : K.Fills sol
    · obtain ⟨l, h⟩ := Fn.fills_at (w.2 hF) hc (known w).2.1; exact ⟨l, fun _ => h⟩
    · exact ⟨[], fun h => absurd h w⟩
  -- a step inside of the function
  have inner : c.inner = true → match (do
        match ← Safety.step (F.program K) ⟨n, s⟩ with
        | none => .ok none
        | some c => .ok (some ⟨f₀, c, ws⟩) : Except Err (Option Machine)) with
      | .error e => Allowed (K.Fills sol) K.Tests e
      | .ok none => True
      | .ok (some m') => MachineInv K sol m' := by
    intro hin
    have := inner_step (K := K) (fn := put fn ws.length F) (k := ws.length) (T := T) (L := L) (n := n) (c := c)
      (by rw [put_same]; exact acc) (checked.put acc _) waiting (by rw [put_same]; exact univ)
      (by rw [put_same]; exact hc) hin E inv (fun w => (leads w).1) (by rw [put_same]; exact enough) fun w => (known w).2.2
    rw [put_same] at this
    have inside : ∀ {t}, step (F.program K) ⟨n, s⟩ = .ok (some t) → t.node < F.code.length := fun h =>
      acc.ranges.succ hc (step_node hc h)
    revert this inside
    simp only [bind, Except.bind]
    rcases step (F.program K) ⟨n, s⟩ with e | _ | t
    · exact fun h _ => h
    · exact fun h _ => h
    · rintro ⟨S', h, fill'⟩ inside
      refine ⟨F, fn, E, T, L, S', hF, stack, h, fun _ => inside rfl, fun w => ?_⟩
      obtain ⟨g', hl, F'⟩ := fill' w
      obtain ⟨a, ha, le⟩ := (leads w).2 hl
      exact ⟨G₀, a, (known w).1, ha, F'.le le⟩
  -- the function that called this one
  have last : ∀ {w ws' F d f ρ args next unwind}, ws = w :: ws' → K[w.fn]? = some F →
      F.code[w.node]? = some (.call d f ρ args next unwind) →
      ∃ (G' : Nat → Lack) (g : Gaps), K.Fills sol → G₀ = put G' ws'.length g.lack ∧
        Waits K sol ws' G' ∧ g.live.testBit d = true ∧ (∃ c, sol w.fn next = some c ∧ (g.fill ⟨d, []⟩).le c = true) ∧
        ∀ {to}, unwind = some to → ∃ c, sol w.fn to = some c ∧ (g.take ⟨d, []⟩).le c = true := by
    rintro w ws' F d f ρ args next unwind rfl caller code
    by_cases w : K.Fills sol
    · obtain ⟨G', g, h⟩ := Waits.last w (known w).1 caller code; exact ⟨G', g, fun _ => h⟩
    · exact ⟨fun _ => .any, ⟨0, []⟩, fun h => absurd h w⟩
  cases c with
  | call d f ρ args next unwind =>
    simp only
    cases hG : K[f]? with
    | none =>
      -- the called function is there, because the call has a type
      have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 acc.typed _ (List.mem_of_getElem? hc))).1
      simp [Instr.wellTyped, Fn.program, hG] at this
    | some G =>
    obtain ⟨g', moved⟩ : ∃ g', K.Fills sol → g.args args = some g' ∧ g'.live.testBit d = true := by
      by_cases w : K.Fills sol
      · obtain ⟨g', h₁, h₂, _⟩ := Gaps.after_call (leads w).1; exact ⟨g', fun _ => ⟨h₁, h₂⟩⟩
      · exact ⟨g, fun h => absurd h w⟩
    have accG := hK G (List.mem_of_getElem? hG)
    have h₁ : put (put fn ws.length F) (ws.length + 1) G (ws.length + 1) = G := put_same ..
    have h₂ : put (put fn ws.length F) (ws.length + 1) G ws.length = F := by
      rw [put_other _ _ (by omega), put_same]
    have H : Calling K (put (put fn ws.length F) (ws.length + 1) G) ws.length T L n d f ρ args next unwind := by
      refine ⟨?_, ?_, (checked.put acc _).put accG _, waiting, ?_, ?_, ?_⟩
      · rw [h₂]; exact acc
      · rw [h₁]; exact accG
      · rw [h₂]; exact univ
      · rw [h₂]; exact hc
      · rw [h₁]; exact hG
    have := call_step H (fn₀ := put fn ws.length F) (fun i hi => (put_other _ _ (by omega)).symm)
      (E := E) (fun i hi => free i (by omega)) inv (fun w => (moved w).1) (by rw [h₂]; exact enough) fun w => (known w).2.2
    simp only [h₁, h₂, below] at this
    revert this
    simp only [bind, Except.bind]
    cases (G.enter s).pass (F.program K) s.env args 1 with
    | error e => exact id
    | ok t =>
      rintro ⟨S', h, fill'⟩
      refine ⟨G, _, _, _, _, S', hG, .cons (w := ⟨f₀, n, s.env⟩) stack hF hc hG, ?_, fun v => ?_, fun w => ?_⟩
      · simpa only [List.length_cons, below, put_same] using h
      · obtain ⟨g, hg⟩ := v G (List.mem_of_getElem? hG); exact Fn.tests_node hg
      · obtain ⟨a, ha, le⟩ := Fn.fills_start (w.2 hG)
        refine ⟨_, a, .cons (w := ⟨f₀, n, s.env⟩) (known w).1 hF hc (known w).2.1 (moved w).1 (moved w).2, ha, ?_⟩
        simpa only [List.length_cons, below, put_same] using (fill' w).le le
  | ret =>
    simp only
    cases stack with
    | nil => trivial
    | @cons w ws fn E T L F₀ _ d f ρ args next unwind rest caller code callee =>
    simp only [caller, Option.bind_some, code]
    obtain ⟨checked₀, waiting₀, univ₀, free₀⟩ := rest.facts hK
    have acc₀ := hK F₀ (List.mem_of_getElem? caller)
    have h₁ : put (put fn ws.length F₀) (ws.length + 1) F (ws.length + 1) = F := put_same ..
    have h₂ : put (put fn ws.length F₀) (ws.length + 1) F ws.length = F₀ := by
      rw [put_other _ _ (by omega), put_same]
    have H : Calling K (put (put fn ws.length F₀) (ws.length + 1) F) ws.length T L w.node d f ρ args next unwind := by
      refine ⟨?_, ?_, (checked₀.put acc₀ _).put acc _, waiting₀, ?_, ?_, ?_⟩
      · rw [h₂]; exact acc₀
      · rw [h₁]; exact acc
      · rw [h₂]; exact univ₀
      · rw [h₂]; exact code
      · rw [h₁]; exact callee
    obtain ⟨G₁, g₁, last⟩ := last rfl caller code
    have := ret_step H (fn₀ := put fn ws.length F₀) (fun i hi => (put_other _ _ (by omega)).symm)
      (E := E) (fun i hi => free₀ i (by omega)) w.env (r := n) (by rw [h₁]; exact hc) (s := s) (S := S)
      (by simpa only [List.length_cons, below, h₁, h₂, put_same] using inv) (W := K.Fills sol) (V := K.Tests) (G := G₁) (g := g₁) (g' := g)
      (fun w i hi => (last w).2.1.free (by omega)) (fun w => (last w).2.2.1)
      (fun w => by
        have := (leads w).1
        simp only [Gaps.after, Option.ite_none_right_eq_some] at this
        exact this.1)
      (fun w => by
        have := (known w).2.2
        rw [(last w).1] at this
        simpa only [List.length_cons, below, h₁, h₂, put_same] using this) (List.range F.vars.length)
    simp only [h₁] at this
    revert this
    simp only [bind, Except.bind]
    cases s.operand (F.program K) (.move ⟨0, []⟩) with
    | error e => exact id
    | ok vs =>
    obtain ⟨v, s⟩ := vs
    simp only
    cases w.env d with
    | none => exact id
    | some b =>
    simp only
    cases s.write ⟨b, []⟩ v with
    | error e => exact id
    | ok s =>
    simp only
    cases s.leave (List.range F.vars.length) with
    | error e => exact id
    | ok s =>
      rintro ⟨S', h, fill'⟩
      refine ⟨F₀, _, _, _, _, S', caller, rest, h, fun _ => acc₀.ranges.succ code (.head _), fun w => ?_⟩
      obtain ⟨_, waits, _, ⟨a, ha, le⟩, _⟩ := last w
      exact ⟨G₁, a, waits, ha, (fill' w).le le⟩
  | resume =>
    simp only
    cases stack with
    | nil => trivial
    | @cons w ws fn E T L F₀ _ d f ρ args next unwind rest caller code callee =>
    simp only [caller, Option.bind_some, code]
    obtain ⟨checked₀, waiting₀, univ₀, free₀⟩ := rest.facts hK
    have acc₀ := hK F₀ (List.mem_of_getElem? caller)
    have h₁ : put (put fn ws.length F₀) (ws.length + 1) F (ws.length + 1) = F := put_same ..
    have h₂ : put (put fn ws.length F₀) (ws.length + 1) F ws.length = F₀ := by
      rw [put_other _ _ (by omega), put_same]
    cases unwind with
    | none => trivial
    | some to =>
    simp only
    have H : Calling K (put (put fn ws.length F₀) (ws.length + 1) F) ws.length T L w.node d f ρ args next (some to) := by
      refine ⟨?_, ?_, (checked₀.put acc₀ _).put acc _, waiting₀, ?_, ?_, ?_⟩
      · rw [h₂]; exact acc₀
      · rw [h₁]; exact acc
      · rw [h₂]; exact univ₀
      · rw [h₂]; exact code
      · rw [h₁]; exact callee
    obtain ⟨G₁, g₁, last⟩ := last rfl caller code
    have := panic_step H (fn₀ := put fn ws.length F₀) (fun i hi => (put_other _ _ (by omega)).symm)
      (E := E) (fun i hi => free₀ i (by omega)) w.env (r := n) (by rw [h₁]; exact hc) (to := to) (by simp) (s := s) (S := S)
      (by simpa only [List.length_cons, below, h₁, h₂, put_same] using inv) (W := K.Fills sol) (V := K.Tests) (G := G₁) (g := g₁)
      (a := g.lack) (fun w i hi => (last w).2.1.free (by omega)) (fun w => (last w).2.2.1)
      (fun w => by
        have := (known w).2.2
        rw [(last w).1] at this
        simpa only [List.length_cons, below, h₁, h₂, put_same] using this) (List.range F.vars.length)
    revert this
    cases w.env d with
    | none => exact id
    | some b =>
    simp only [bind, Except.bind]
    cases s.write ⟨b, []⟩ .uninit with
    | error e => exact id
    | ok s =>
    simp only
    cases s.leave (List.range F.vars.length) with
    | error e => exact id
    | ok s =>
      rintro ⟨S', h, fill'⟩
      refine ⟨F₀, _, _, _, _, S', caller, rest, h, fun _ => acc₀.ranges.succ code (by simp [Instr.succs]), fun w => ?_⟩
      obtain ⟨_, waits, _, _, lands⟩ := last w
      obtain ⟨a, ha, le⟩ := lands rfl
      exact ⟨G₁, a, waits, ha, (fill' w).le le⟩
  | _ => exact inner rfl

end Safety
