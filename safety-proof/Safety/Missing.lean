/-
# What may be missing, for all running functions

At each moment there is a list of places without a value for the running function, and one for each function that waits.
Here it is shown that these lists stay right: when a function goes on to its next node (`Filled.next`), when a function
begins, and when its storage is freed.
-/
import Safety.Calls
import Safety.Join

namespace Safety

section
variable {P : System} {E E' : Addr → Prop} {G G' : Nat → Lack} {k : Nat} {g g' : Gaps} {m : Lack} {s s' : State}

theorem Place.ren_ne {i j : Nat} {p q : Place} (h : i ≠ j) : p.ren i ≠ q.ren j := fun e => by
  simp only [Place.ren, Place.mk.injEq, enc_inj] at e; exact h e.1.1

theorem Filled.split {P : Program} (F : Filled P E m s) (named : Named s)
    (live : ∀ {i x}, (G' i).live x → m.live (enc i x)) (hole : ∀ {i q}, m.hole (q.ren i) → (G' i).hole q) :
    Filled P E (lacks G') s := by
  refine F.mono (fun ⟨i, x, e, h⟩ => e ▸ live h) (fun {p} hb h => ?_) id
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hb
  obtain ⟨i, x, e⟩ := named hb
  have e : p = (⟨x, p.path⟩ : Place).ren i := by cases p; simp only [Place.ren] at e ⊢; rw [e]
  exact ⟨i, _, e, hole (e ▸ h)⟩

/-- Only what is said about level `k` changes. -/
theorem Filled.change {P : Program} {a : Lack} (F : Filled P E m s) (named : Named s)
    (live : ∀ {x}, a.live x → m.live (enc k x)) (hole : ∀ {q}, m.hole (q.ren k) → a.hole q)
    (live' : ∀ {i x}, i ≠ k → (G i).live x → m.live (enc i x)) (hole' : ∀ {i q}, i ≠ k → m.hole (q.ren i) → (G i).hole q) :
    Filled P E (lacks (put G k a)) s := by
  refine F.split named (fun {i x} h => ?_) (fun {i q} h => ?_)
  · by_cases hi : i = k
    · subst hi; rw [put_same] at h; exact live h
    · rw [put_other _ _ hi] at h; exact live' hi h
  · by_cases hi : i = k
    · subst hi; rw [put_same]; exact hole h
    · rw [put_other _ _ hi]; exact hole' hi h

theorem put_put {α : Type} (f : Nat → α) (k : Nat) (a b : α) : put (put f k a) k b = put f k b := by
  funext i
  by_cases hi : i = k
  · subst hi; rw [put_same, put_same]
  · rw [put_other _ _ hi, put_other _ _ hi, put_other _ _ hi]

/-- What is said about the levels `k` and `k + 1` changes, during a call. -/
theorem Filled.change₂ {P : Program} {a b : Lack} (F : Filled P E m s) (named : Named s)
    (live : ∀ {x}, a.live x → m.live (enc k x)) (hole : ∀ {q}, m.hole (q.ren k) → a.hole q)
    (live₁ : ∀ {x}, b.live x → m.live (enc (k + 1) x)) (hole₁ : ∀ {q}, m.hole (q.ren (k + 1)) → b.hole q)
    (live' : ∀ {i x}, i ≠ k → i ≠ k + 1 → (G i).live x → m.live (enc i x))
    (hole' : ∀ {i q}, i ≠ k → i ≠ k + 1 → m.hole (q.ren i) → (G i).hole q) :
    Filled P E (lacks (put (put G k a) (k + 1) b)) s := by
  refine F.change named live₁ hole₁ (fun {i x} hi h => ?_) fun {i q} hi h => ?_
  · by_cases hk : i = k
    · subst hk; rw [put_same] at h; exact live h
    · rw [put_other _ _ hk] at h; exact live' hk hi h
  · by_cases hk : i = k
    · subst hk; rw [put_same]; exact hole h
    · rw [put_other _ _ hk]; exact hole' hk hi h

theorem Gaps.live_add {x y : Var} (h : (g.live ||| 2 ^ x).testBit y = true) : g.live.testBit y = true ∨ y = x := by
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.imp_right Eq.symm

theorem Gaps.live_remove {x y : Var}
    (h : (if g.live.testBit x then g.live ^^^ 2 ^ x else g.live).testBit y = true) : g.live.testBit y = true ∧ y ≠ x := by
  by_cases hy : y = x
  · subst hy
    split at h
    · next hx => simp [Nat.testBit_xor, hx] at h
    · next hx => exact absurd h hx
  · refine ⟨?_, hy⟩
    split at h
    · simpa [Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm hy] using h
    · exact h

/-- **The next node.** What the check finds out about it is right. -/
theorem Filled.next {n : Node} {c : Instr} {l : List (Node × Gaps)} {t : Config} (hi : P.code n = some (c.ren k))
    (hin : c.inner = true) (hG : G k = g.lack) (hc : g.after c = some l) (hs : step P ⟨n, s⟩ = .ok (some t))
    (named : Named t.st) (F : Filled P E ((c.ren k).lack (lacks G)) t.st) :
    ∃ n' g', (n', g') ∈ l ∧ t.node = enc k n' ∧ Filled P E (lacks (put G k g'.lack)) t.st := by
  have live : ∀ {x}, g.live.testBit x = true → (lacks G).live (enc k x) := fun h => lacks_live.2 (by rw [hG]; exact h)
  have hole : ∀ {q : Place}, (lacks G).hole (q.ren k) → q ∈ g.holes := fun h => by
    have := lacks_hole.1 h; rwa [hG] at this
  have live' : ∀ {i x}, (G i).live x → (lacks G).live (enc i x) := lacks_live.2
  have hole' : ∀ {i} {q : Place}, (lacks G).hole (q.ren i) → (G i).hole q := lacks_hole.1
  simp only [step, hi] at hs
  cases c with
  | assign d e n' =>
    simp only [Instr.ren, bind_ok, Except.ok.injEq, Option.some.injEq] at hs
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    simp only [Gaps.after, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at hc
    obtain ⟨g₁, hg, _, rfl⟩ := hc
    have holes := Gaps.rvalue_holes hg
    refine ⟨n', _, .head _, rfl, F.change named (fun h => live (by rw [← holes.1]; exact h)) (fun ⟨h, hw⟩ => ?_)
      (fun _ => live') fun hi ⟨h, _⟩ => ?_⟩
    · rw [Place.within_ren] at hw
      refine Gaps.mem_fill.2 ⟨holes.2 (h.imp hole fun h => ?_), hw⟩
      obtain ⟨q, hq, h⟩ := Rvalue.moves_ren h
      rwa [Place.ren_inj.1 hq]
    · refine hole' (h.resolve_right fun h => ?_)
      obtain ⟨q, hq, _⟩ := Rvalue.moves_ren h
      exact Place.ren_ne hi hq
  | drop d n' =>
    simp only [Instr.ren, bind_ok] at hs
    have node : t.node = enc k n' := by
      obtain ⟨_, _, _, _, hs⟩ := hs
      split at hs
      · simp only [bind_ok, Except.ok.injEq, Option.some.injEq] at hs
        obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
      · simp only [bind_ok, Except.ok.injEq, Option.some.injEq] at hs
        obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
    simp only [Gaps.after, Option.ite_none_right_eq_some, Option.some.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    refine ⟨n', _, .head _, node, F.change named live (fun h => Gaps.mem_take.2 ?_) (fun _ => live') fun hi h => ?_⟩
    · exact h.imp Place.ren_inj.1 fun ⟨h, hw⟩ => ⟨hole h, by rwa [Place.within_ren] at hw⟩
    · exact hole' (h.resolve_left (Place.ren_ne hi)).1
  | storageLive x n' =>
    simp only [Instr.ren] at hs
    split at hs <;> simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at hs
    subst hs
    simp only [Gaps.after, Option.some.injEq] at hc
    subst hc
    refine ⟨n', _, .head _, rfl, F.change named (fun h => ?_) (fun h => ?_) (fun _ h => .inl (live' h)) fun hi h => ?_⟩
    · exact (Gaps.live_add h).imp live fun h => by rw [h]
    · refine Gaps.mem_take.2 (h.imp (fun h => (Place.ren_inj (i := k) (q := ⟨x, []⟩)).1 h) fun ⟨h, hw⟩ => ⟨hole h, ?_⟩)
      exact (Place.within_ren (i := k) (p := ⟨x, []⟩)).symm.trans hw
    · exact hole' (h.resolve_left fun h => Place.ren_ne (q := ⟨x, []⟩) hi h).1
  | storageDead x n' =>
    simp only [Instr.ren] at hs
    have node : t.node = enc k n' := by
      split at hs
      · simp only [Except.ok.injEq, Option.some.injEq] at hs; subst hs; rfl
      · simp only [bind_ok, Except.ok.injEq, Option.some.injEq] at hs; obtain ⟨_, _, rfl⟩ := hs; rfl
    simp only [Gaps.after, Option.some.injEq] at hc
    subst hc
    refine ⟨n', _, .head _, node, F.change named (fun h => ?_) (fun ⟨h, hw⟩ => ?_) (fun hi h => ⟨live' h, ?_⟩)
      fun _ h => hole' h.1⟩
    · have h := Gaps.live_remove h
      exact ⟨live h.1, fun h' => h.2 (enc_inj.1 h').2⟩
    · exact Gaps.mem_fill.2 ⟨hole h, (Place.within_ren (i := k) (p := ⟨x, []⟩)).symm.trans hw⟩
    · exact fun h' => hi (enc_inj.1 h').1
  | goto n' =>
    simp only [Instr.ren, Except.ok.injEq, Option.some.injEq] at hs
    subst hs
    simp only [Gaps.after, Option.some.injEq] at hc
    subst hc
    exact ⟨n', _, .head _, rfl, F.change named live hole (fun _ => live') fun _ => hole'⟩
  | switch o cs b =>
    simp only [Instr.ren, bind_ok] at hs
    obtain ⟨⟨v, s₁⟩, _, hs⟩ := hs
    simp only at hs
    split at hs <;> simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at hs
    subst hs
    simp only [Gaps.after, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨g₁, hg, rfl⟩ := hc
    have holes := Gaps.operand_holes hg
    refine ⟨_, g₁, ?_, target_ren .., F.change named (fun h => live (by rw [← holes.1]; exact h)) (fun h => ?_)
      (fun _ => live') fun hi h => ?_⟩
    · refine List.mem_map.2 ⟨_, ?_, rfl⟩
      have := target_mem cs b ‹_›
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      exact this.symm
    · refine holes.2 (h.imp hole fun h => ?_)
      obtain ⟨q, hq, h⟩ := Operand.move_ren h.symm
      rwa [Place.ren_inj.1 hq]
    · refine hole' (h.resolve_right fun h => ?_)
      obtain ⟨q, hq, _⟩ := Operand.move_ren h.symm
      exact Place.ren_ne hi hq
  | test p yes no =>
    simp only [Instr.ren, bind_ok, Except.ok.injEq, Option.some.injEq] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    simp only [Gaps.after, Option.some.injEq] at hc
    subst hc
    have F : Filled P E (lacks G) s := F
    cases r with
    | false => exact ⟨no, _, .tail _ (.head _), rfl, F.change named live hole (fun _ => live') fun _ => hole'⟩
    | true =>
      refine ⟨yes, _, .head _, rfl, ⟨fun h => ?_, fun {v π a} ho ha hu => ?_⟩⟩
      · obtain ⟨i, x, rfl, h⟩ := h
        refine F.live (live' ?_)
        by_cases hi : i = k
        · subst hi; rw [put_same] at h; rw [hG]; exact h
        · rwa [put_other _ _ hi] at h
      · refine (F.hole ho ha hu).imp_left fun ⟨i, q, e, h⟩ => ⟨i, q, e, ?_⟩
        by_cases hi : i = k
        · subst hi
          rw [put_same]
          rw [hG] at h
          refine List.mem_filter.2 ⟨h, ?_⟩
          -- there is a value at the end of the way
          rw [Bool.not_eq_true']
          refine Bool.eq_false_iff.2 fun hw => ?_
          obtain ⟨hx, κ, hκ⟩ := Place.within_iff.1 hw
          simp only [Place.ren, Place.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          simp only [State.holds] at hr
          split at hr
          · next a' ha' =>
            simp only [bind_ok, Except.ok.injEq, bne_iff_ne, ne_eq] at hr
            obtain ⟨w, hw, hne⟩ := hr
            have ha' := addr_ok ha'
            simp only [Place.ren, ← hκ, hx] at ha'
            obtain ⟨a'', h₁, h₂⟩ := At.append.1 ha'
            cases h₁.det ha
            obtain ⟨_, rfl⟩ := h₂.stop (.inr hu)
            rw [read_ok, hu] at hw
            cases hw; exact hne rfl
          · simp at hr
          · simp at hr
          · cases hr
        · rwa [put_other _ _ hi]
  | unreachable => simp [Instr.ren] at hs
  | call | ret | resume => cases hin

/-! ## Functions that begin or end -/

/-- `Filled` depends only on memory, and on the types of the variables that have a block. -/
theorem Filled.move {K : Crate} {fn fn' : Nat → Fn} {now now' : Option Instr} {snap snap' : Nat → Snap}
    (F : Filled (levels K fn now snap) E m s) (named : Named s') (mem : s'.mem = s.mem)
    (env : ∀ {i x b}, s'.env (enc i x) = some b → s.env (enc i x) = some b ∧ fn' i = fn i)
    (live : ∀ {i x}, (G' i).live x → s'.env (enc i x) ≠ none)
    (hole : ∀ {i q b}, s'.env (enc i q.var) = some b → m.hole (q.ren i) → (G' i).hole q) (hE : ∀ {a}, E a → E' a) :
    Filled (levels K fn' now' snap') E' (lacks G') s' where
  live := by rintro _ ⟨i, x, rfl, h⟩; exact live h
  hole {v π a} ho ha hu := by
    obtain ⟨b, hb, hw⟩ := ha
    obtain ⟨i, x, rfl⟩ := named hb
    obtain ⟨hb', hf⟩ := env hb
    have val : ∀ a, s'.val a = s.val a := fun a => by simp only [State.val, mem]
    have walk : Walk s ⟨b, []⟩ π a := hw.mono fun h => h.alike (by rw [val]; exact .refl _)
    have ty : (levels K fn' now' snap').ty (enc i x) = (levels K fn now snap).ty (enc i x) := by
      simp only [Safety.levels, dec_enc, hf]
    exact (F.hole (ty ▸ ho) ⟨b, hb', walk⟩ (by rw [← val]; exact hu)).imp
      (fun h => ⟨i, ⟨x, π⟩, rfl, hole (q := ⟨x, π⟩) hb h⟩) hE

/-- Nothing is known. This is always right, and what is said about levels that are not in use. -/
def Lack.any : Lack := ⟨fun _ => False, fun _ => True⟩

/-- There is new storage for the variables `xs`. -/
def Lack.fresh (xs : List Var) : Lack := ⟨fun x => x ∈ xs, fun p => p.path = [] ∧ p.var ∈ xs⟩

/-- The function `F` has its storage, and the first `j` parameters have a value. -/
def Fn.params (F : Fn) (j : Nat) : Lack :=
  ⟨fun x => x ∈ F.alwaysLive, fun p => p.path = [] ∧ p.var ∈ F.alwaysLive ∧ (p.var = 0 ∨ j < p.var)⟩

theorem Fn.gaps_live {F : Fn} {x : Var} (h : F.gaps.live.testBit x = true) : x ∈ F.alwaysLive := by
  have key : ∀ (xs : List Var) (l : Nat), (xs.foldl (fun l x => l ||| 2 ^ x) l).testBit x = true →
      l.testBit x = true ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => exact fun _ h => .inl h
    | cons y xs ih =>
      intro l h
      rcases ih _ h with h | h
      · exact (Gaps.live_add (g := ⟨l, []⟩) h).imp_right fun h => by rw [h]; exact .head _
      · exact .inr (.tail _ h)
  exact (key _ _ h).resolve_left (by simp)

/-- When all parameters have a value, then this is what the check starts from. -/
theorem Fn.gaps_holes {F : Fn} {p : Place} (h : (F.params F.sig.inputs.length).hole p) : p ∈ F.gaps.holes := by
  obtain ⟨x, π⟩ := p
  obtain ⟨rfl, hx, h⟩ := h
  exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using h⟩, rfl⟩

/-- The result and the parameters have their storage from the start. -/
theorem Fn.param_live {K : Crate} {F : Fn} (H : F.wellTyped K = true) {x : Var} (hx : x ≤ F.sig.inputs.length) :
    x ∈ F.alwaysLive := by
  refine List.mem_filter.2 ⟨List.mem_range.2 (by simp only [Fn.vars, List.length_cons, List.length_append]; omega), ?_⟩
  refine List.all_eq_true.2 fun i hi => ?_
  have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 H i hi)).2
  cases i <;> simp only [Instr.regular, decide_eq_true_eq] at this ⊢ <;> simp only [bne_iff_ne, ne_eq] <;> omega

/-! ## The check for a whole function -/

theorem Gaps.le_iff {b c : Gaps} (h : b.le c = true) : (∀ {x}, c.live.testBit x = true → b.live.testBit x = true) ∧
    ∀ {p}, p ∈ b.holes → p ∈ c.holes := by
  simp only [Gaps.le, Bool.and_eq_true, beq_iff_eq, List.isSublist_iff_sublist] at h
  refine ⟨fun {x} hx => ?_, fun hp => h.2.subset hp⟩
  rw [← h.1, Nat.testBit_and, Bool.and_eq_true] at hx
  exact hx.2

theorem Filled.le {P : Program} {b c : Gaps} (F : Filled P E (lacks (put G k b.lack)) s) (h : b.le c = true) :
    Filled P E (lacks (put G k c.lack)) s := by
  refine F.mono (fun ⟨i, x, e, h'⟩ => ⟨i, x, e, ?_⟩) (fun _ ⟨i, q, e, h'⟩ => ⟨i, q, e, ?_⟩) id
  · by_cases hi : i = k
    · subst hi; rw [put_same] at h' ⊢; exact (Gaps.le_iff h).1 h'
    · rwa [put_other _ _ hi] at h' ⊢
  · by_cases hi : i = k
    · subst hi; rw [put_same] at h' ⊢; exact (Gaps.le_iff h).2 h'
    · rwa [put_other _ _ hi] at h' ⊢

theorem Fn.fills_start {F : Fn} {g : Node → Option Gaps} (h : F.fills g = true) :
    ∃ c, g 0 = some c ∧ F.gaps.le c = true := by
  simp only [Fn.fills, Bool.and_eq_true] at h
  exact (Option.any_eq_true _ _).1 h.1

theorem Fn.fills_at {F : Fn} {g : Node → Option Gaps} (h : F.fills g = true) {n : Node} {i : Instr} {a : Gaps}
    (hi : F.code[n]? = some i) (ha : g n = some a) : ∃ l, a.after i = some l ∧
    ∀ {m b}, (m, b) ∈ l → ∃ c, g m = some c ∧ b.le c = true := by
  simp only [Fn.fills, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.2 (i, n) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
  simp only [ha] at this
  obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 this
  exact ⟨l, hl, fun {m b} hm => (Option.any_eq_true _ _).1 (List.all_eq_true.1 h (m, b) hm)⟩

end
end Safety
