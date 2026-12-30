/-
# An excerpt that is enough to confirm errors

If the quick check cannot accept a function, then it says what may be wrong: which accesses may be illegal,
and which relations between universal regions may be undeclared. It has proved that nothing else is. Mostly, a
few statements of the function are enough to confirm that. If the exact checker finds all of these errors
there, then nothing else of the function matters.

`Facts.Excerpt` says when that is right. The excerpt may lack almost anything, but nothing that it says is
wrong for the function: so its errors are errors of the function. An edge of the excerpt may also stand for a
way through points where nothing happens. So it is small even if the function is large.
-/
import VP.Alpha

namespace VP
open Spec

variable {f f' : Facts} {d d' : Directions} {a b l m o p q v x : Nat} {O P : Nat → Prop} {pos : Nat → Nat}

/-- `d'` says the same as `d` about the origins in `O`. -/
structure Directions.Part (d : Directions) (O : Nat → Prop) (d' : Directions) : Prop where
  forward_only : ∀ o, O o → (d'.forward_only.Has o ↔ d.forward_only.Has o)
  backward_only : ∀ o, O o → (d'.backward_only.Has o ↔ d.backward_only.Has o)

/-- Nothing happens at point `m` of `f` to the variables and the loans of `f'`. -/
structure Facts.Quiet (f f' : Facts) (m : Nat) : Prop where
  defined : ∀ v o, f'.use_of_var_derefs_origin.Has v o ∨ f'.drop_of_var_derefs_origin.Has v o →
    ¬ f.var_defined_at.Has v m
  moved : ∀ v o x, f'.drop_of_var_derefs_origin.Has v o → PathBeginsWithVar f' x v → ¬ PathMovedAt f x m
  killed : ∀ l o p, f'.loan_issued_at.Has o l p → ¬ f.loan_killed_at.Has l m

/-- A way from `p` in `f`. Nothing happens on it before its last point, and `P` holds at all points after `p`. -/
inductive Facts.Way (f f' : Facts) (P : Nat → Prop) (p : Nat) : Nat → Prop
  | edge {q} : f.cfg_edge.Has p q → P q → Way f f' P p q
  | step {m q} : Way f f' P p m → f.Quiet f' m → f.cfg_edge.Has m q → P q → Way f f' P p q

/-- Nothing happens at point `q` of `f'`, and control only gets there from `p`. -/
structure Facts.Calm (f' : Facts) (p q : Nat) : Prop where
  only : ∀ p', f'.cfg_edge.Has p' q → p' = p
  issued : ∀ o l, ¬ f'.loan_issued_at.Has o l q
  subset : ∀ a b, ¬ SubsetBase f' a b q
  assigned : ∀ x, ¬ PathAssignedAt f' x q

/-- What `f'` says is true in `f`, where point `p` of `f'` is point `pos p` of `f`. It is about origins in `O`. -/
structure Facts.Excerpt (f : Facts) (O : Nat → Prop) (pos : Nat → Nat) (f' : Facts) : Prop where
  edge : ∀ p q, f'.cfg_edge.Has p q → f.cfg_edge.Has (pos p) (pos q) ∨
    f.Way f' (fun _ => True) (pos p) (pos q) ∧ f'.Calm p q
  issued : ∀ o l p, f'.loan_issued_at.Has o l p → O o ∧ f.loan_issued_at.Has o l (pos p)
  invalidated : ∀ p l, f'.loan_invalidated_at.Has p l → f.loan_invalidated_at.Has (pos p) l
  subset : ∀ a b p, SubsetBase f' a b p → O b ∧ SubsetBase f a b (pos p)
  use : ∀ v o, f'.use_of_var_derefs_origin.Has v o → f.use_of_var_derefs_origin.Has v o
  drop : ∀ v o, f'.drop_of_var_derefs_origin.Has v o → f.drop_of_var_derefs_origin.Has v o
  used : ∀ v p, f'.var_used_at.Has v p → f.var_used_at.Has v (pos p)
  dropped : ∀ v p, f'.var_dropped_at.Has v p → f.var_dropped_at.Has v (pos p)
  begins : ∀ x v, PathBeginsWithVar f' x v → PathBeginsWithVar f x v
  assigned : ∀ x p, PathAssignedAt f' x p → PathAssignedAt f x (pos p)
  universal : ∀ o, f'.universal_region.Has o → f.universal_region.Has o
  /-- It does not lack that an origin in `O` is universal, -/
  universal_to : ∀ o, O o → f.universal_region.Has o → f'.universal_region.Has o
  /-- nor, at its points, that one of its variables is defined -/
  defined : ∀ v o p, f'.use_of_var_derefs_origin.Has v o ∨ f'.drop_of_var_derefs_origin.Has v o →
    f.var_defined_at.Has v (pos p) → f'.var_defined_at.Has v p
  /-- or moved, -/
  moved : ∀ v o x p, f'.drop_of_var_derefs_origin.Has v o → PathBeginsWithVar f' x v →
    PathMovedAt f x (pos p) → PathMovedAt f' x p
  /-- or one of its loans is killed, -/
  killed : ∀ o l q p, f'.loan_issued_at.Has o l q → f.loan_killed_at.Has l (pos p) →
    f'.loan_killed_at.Has l p
  /-- nor any declared relation. -/
  known : ∀ a b, f.known_placeholder_subset.Has a b → f'.known_placeholder_subset.Has a b

namespace Facts.Way

theorem last (w : f.Way f' P p q) : P q := by cases w <;> assumption

theorem mono {Q : Nat → Prop} (w : f.Way f' P p q) (h : ∀ m, P m → Q m) : f.Way f' Q p q := by
  induction w with
  | edge he hp => exact .edge he (h _ hp)
  | step _ hm he hp ih => exact .step ih hm he (h _ hp)

/-- What holds after `p` and does not end where nothing happens, holds just before `q`. -/
theorem before {I : Nat → Prop} (w : f.Way f' P p q) (hp : I p)
    (next : ∀ m n, I m → f.cfg_edge.Has m n → f.Quiet f' n → I n) : ∃ m, f.cfg_edge.Has m q ∧ I m := by
  induction w with
  | edge he _ => exact ⟨p, he, hp⟩
  | step _ hm he _ ih => have ⟨m, hm', hi⟩ := ih; exact ⟨_, he, next _ _ hi hm' hm⟩

/-- What holds at `q` holds on the whole way, if it always held before; and `I` may help with that. -/
theorem back {I Q : Nat → Prop} (w : f.Way f' P p q) (hp : I p) (hq : Q q)
    (next : ∀ m n, I m → f.cfg_edge.Has m n → f.Quiet f' n → I n)
    (prev : ∀ m n, I m → Q n → f.cfg_edge.Has m n → f.Quiet f' m → Q m) :
    f.Way f' Q p q := by
  induction w with
  | edge he _ => exact .edge he hq
  | step w hm he _ ih =>
    have ⟨n, hn, hi⟩ := w.before hp next
    exact .step (ih (prev _ _ (next _ _ hi hn hm) hq he hm)) hm he hq

/-- Its first edge. -/
theorem first (w : f.Way f' P p q) : ∃ m, f.cfg_edge.Has p m ∧ P m := by
  induction w with
  | edge he hp => exact ⟨_, he, hp⟩
  | step _ _ _ _ ih => exact ih

end Facts.Way

namespace Facts.Excerpt

/-- Every edge of the excerpt is a way. -/
theorem way (h : f.Excerpt O pos f') (he : f'.cfg_edge.Has p q) :
    f.Way f' (fun _ => True) (pos p) (pos q) :=
  (h.edge p q he).elim (.edge · trivial) And.left

/-! ## Where an origin is live -/

theorem init (h : f.Excerpt O pos f') (hd : f'.drop_of_var_derefs_origin.Has v o)
    (hx : PathBeginsWithVar f' x v) (hi : PathMaybeInitializedOnExit f' x p) :
    PathMaybeInitializedOnExit f x (pos p) := by
  induction hi with
  | base hp => exact .base (h.assigned _ _ hp)
  | step _ he hn ih =>
    have ⟨_, he, hi⟩ := (h.way he).before ih fun _ _ hi he hq => .step hi he (hq.moved _ _ _ hd hx)
    exact .step hi he fun hp => hn (h.moved _ _ _ _ hd hx hp)

/-- Where a variable may be initialized before a way, it is so on the whole way. -/
theorem init_next (hd : f'.drop_of_var_derefs_origin.Has v o) (hx : PathBeginsWithVar f' x v) (m n : Nat)
    (hi : PathMaybeInitializedOnExit f x m) (he : f.cfg_edge.Has m n) (hq : f.Quiet f' n) :
    PathMaybeInitializedOnExit f x n :=
  .step hi he (hq.moved _ _ _ hd hx)

theorem varLive (h : f.Excerpt O pos f') (hu : f'.use_of_var_derefs_origin.Has v o)
    (hl : VarLiveOnEntry f' v p) : VarLiveOnEntry f v (pos p) := by
  induction hl with
  | base hp => exact .base (h.used _ _ hp)
  | step _ he hn ih =>
    have ⟨_, he, hl⟩ := ((h.way he).back (I := fun _ => True) trivial ih (fun _ _ _ _ _ => trivial)
      fun _ _ _ hl he hq => .step hl he (hq.defined _ _ (.inl hu))).first
    exact .step hl he fun hp => hn (h.defined _ _ _ (.inl hu) hp)

theorem dropLive (h : f.Excerpt O pos f') (hd : f'.drop_of_var_derefs_origin.Has v o)
    (hl : VarDropLiveOnEntry f' v p) : VarDropLiveOnEntry f v (pos p) := by
  induction hl with
  | base hp hi =>
    have ⟨_, ⟨x, hi, hx⟩, he⟩ := hi
    have ⟨m, he, hi⟩ := (h.way he).before (h.init hd hx hi) (init_next hd hx)
    exact .base (h.dropped _ _ hp) ⟨m, ⟨x, hi, h.begins _ _ hx⟩, he⟩
  | step _ he hn hi ih =>
    have ⟨x, hi, hx⟩ := hi
    have hi := h.init hd hx hi
    have ⟨_, he, hl⟩ := ((h.way he).back hi ih (init_next hd hx)
      fun _ _ hi hl he hq => .step hl he (hq.defined _ _ (.inr hd)) ⟨x, hi, h.begins _ _ hx⟩).first
    exact .step hl he (fun hp => hn (h.defined _ _ _ (.inr hd) hp)) ⟨x, hi, h.begins _ _ hx⟩

theorem live (h : f.Excerpt O pos f') (hl : OriginLiveOnEntry f' o p) : OriginLiveOnEntry f o (pos p) := by
  obtain ⟨v, hl, hd⟩ | ⟨v, hl, hu⟩ | ⟨hu, q, he | he⟩ := hl
  · exact .inl ⟨v, h.dropLive hd hl, h.drop _ _ hd⟩
  · exact .inr (.inl ⟨v, h.varLive hu hl, h.use _ _ hu⟩)
  · have ⟨m, he, _⟩ := (h.way he).first
    exact .inr (.inr ⟨h.universal _ hu, m, .inl he⟩)
  · have ⟨m, he, _⟩ := (h.way he).before (I := fun _ => True) trivial fun _ _ _ _ _ => trivial
    exact .inr (.inr ⟨h.universal _ hu, m, .inr he⟩)

/-- What is live after an edge of the excerpt is live on the whole way that it stands for. -/
theorem live_way (h : f.Excerpt O pos f') (he : f'.cfg_edge.Has p q) :
    f.Way f' (fun m => ∀ o, OriginLiveOnEntry f' o q → OriginLiveOnEntry f o m) (pos p) (pos q) := by
  obtain he | ⟨w, c⟩ := h.edge p q he
  · exact .edge he fun _ => h.live
  have init {v} (hl : VarDropLiveOnEntry f' v q) : VarMaybePartlyInitializedOnExit f' v p := by
    cases hl with
    | base _ hi => have ⟨_, hi, he⟩ := hi; exact c.only _ he ▸ hi
    | step _ _ _ hi =>
      obtain ⟨x, hi, hx⟩ := hi
      cases hi with
      | base hp => exact absurd hp (c.assigned x)
      | step hi he _ => exact ⟨x, c.only _ he ▸ hi, hx⟩
  refine (w.back
    (I := fun m => ∀ v o, f'.drop_of_var_derefs_origin.Has v o → VarDropLiveOnEntry f' v q →
      ∃ x, PathMaybeInitializedOnExit f x m ∧ PathBeginsWithVar f' x v)
    (Q := fun m => (∀ v o, f'.drop_of_var_derefs_origin.Has v o → VarDropLiveOnEntry f' v q →
        VarDropLiveOnEntry f v m) ∧
      (∀ v o, f'.use_of_var_derefs_origin.Has v o → VarLiveOnEntry f' v q → VarLiveOnEntry f v m) ∧
      CfgNode f m)
    ?_ ⟨fun _ _ hd => h.dropLive hd, fun _ _ hu => h.varLive hu, ?_⟩ ?_ ?_).mono ?_
  · intro v o hd hl
    have ⟨x, hi, hx⟩ := init hl
    exact ⟨x, h.init hd hx hi, hx⟩
  · have ⟨m, he, _⟩ := w.before (I := fun _ => True) trivial fun _ _ _ _ _ => trivial
    exact ⟨m, .inr he⟩
  · intro m n hi he hq v o hd hl
    have ⟨x, hi, hx⟩ := hi v o hd hl
    exact ⟨x, init_next hd hx _ _ hi he hq, hx⟩
  · intro m n hi ⟨h₁, h₂, _⟩ he hq
    refine ⟨fun v o hd hl => ?_, fun v o hu hl => .step (h₂ v o hu hl) he (hq.defined _ _ (.inl hu)), n, .inl he⟩
    have ⟨x, hi, hx⟩ := hi v o hd hl
    exact .step (h₁ v o hd hl) he (hq.defined _ _ (.inr hd)) ⟨x, hi, h.begins _ _ hx⟩
  · intro m ⟨h₁, h₂, h₃⟩ o hl
    obtain ⟨v, hl, hd⟩ | ⟨v, hl, hu⟩ | ⟨hu, _⟩ := hl
    · exact .inl ⟨v, h₁ v o hd hl, h.drop _ _ hd⟩
    · exact .inr (.inl ⟨v, h₂ v o hu hl, h.use _ _ hu⟩)
    · exact .inr (.inr ⟨h.universal _ hu, h₃⟩)

/-! ## Polonius -/

theorem subset_trans (h : f.Excerpt O pos f') (hs : Subset f' a b p) : Subset f a b (pos p) := by
  induction hs with
  | base hs => exact .base (h.subset _ _ _ hs).2
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @step _ _ _ q _ he h₁ h₂ ih =>
    have w := h.live_way he
    clear he
    generalize pos q = q' at w ⊢
    induction w with
    | edge he hl => exact .step ih he (hl _ h₁) (hl _ h₂)
    | step _ _ he hl ih => exact .step ih he (hl _ h₁) (hl _ h₂)

theorem subsetError (h : f.Excerpt O pos f') (he : SubsetError f' a b p) : SubsetError f a b (pos p) := by
  have ⟨hs, ha, hb, hk, hne⟩ := he
  refine ⟨h.subset_trans hs, h.universal a ha, h.universal b hb, fun hp => hk ?_, hne⟩
  clear he hs ha hb hk hne
  induction hp with
  | base hp => exact .base (h.known _ _ hp)
  | step _ hp ih => exact .step ih (h.known _ _ hp)

theorem contains (h : f.Excerpt O pos f') (hi : f'.loan_issued_at.Has b l a)
    (hc : OriginContainsLoanOnEntry f' o l p) : OriginContainsLoanOnEntry f o l (pos p) := by
  induction hc with
  | base hp => exact .base (h.issued _ _ _ hp).2
  | subset _ hs ih => exact .subset (ih hi) (h.subset_trans hs)
  | @step _ _ _ q _ hk he hl ih =>
    have ih := ih hi
    have hk := fun hp => hk (h.killed _ _ _ _ hi hp)
    have w := h.live_way he
    clear he
    generalize pos q = q' at w ⊢
    induction w with
    | edge he hl' => exact .step ih hk he (hl' _ hl)
    | step _ hq he hl' ih => exact .step ih (hq.killed _ _ _ hi) he (hl' _ hl)

theorem issue (hc : OriginContainsLoanOnEntry f' o l p) : ∃ b a, f'.loan_issued_at.Has b l a := by
  induction hc with
  | base hp => exact ⟨_, _, hp⟩
  | subset _ _ ih => exact ih
  | step _ _ _ _ ih => exact ih

/-! ## Polonius alpha -/

theorem reaches (h : f.Excerpt O pos f') (hd : d.Part O d') (hr : Alpha.Reaches f' d' l o p) :
    O o ∧ Alpha.Reaches f d l o (pos p) := by
  induction hr with
  | issue hp => exact ⟨(h.issued _ _ _ hp).1, .issue (h.issued _ _ _ hp).2⟩
  | subset _ hs ih => exact ⟨(h.subset _ _ _ hs).1, .subset ih.2 (h.subset _ _ _ hs).2⟩
  | @forward _ _ q _ he hl hb ih =>
    have ⟨ho, ih⟩ := ih
    have hb := fun hp => h.universal _ (hb ((hd.backward_only _ ho).2 hp))
    refine ⟨ho, ?_⟩
    have w := h.live_way he
    clear he
    generalize pos q = q' at w ⊢
    induction w with
    | edge he hl' => exact .forward ih he (hl' _ hl) hb
    | step _ _ he hl' ih => exact .forward ih he (hl' _ hl) hb
  | @backward _ _ q _ he hl hf hu ih =>
    have ⟨ho, ih⟩ := ih
    have hf := fun hp => hf ((hd.forward_only _ ho).2 hp)
    have hu := fun hp => hu (h.universal_to _ ho hp)
    refine ⟨ho, ?_⟩
    have w := h.live_way he
    clear he
    generalize pos q = q' at w ih
    induction w with
    | edge he hl' => exact .backward ih he (hl' _ hl) hf hu
    | step _ _ he hl' ih' => exact ih' (.backward ih he (hl' _ hl) hf hu)

/-- If a loan is live after an edge of the excerpt, then on the whole way that it stands for. -/
theorem loan_way (h : f.Excerpt O pos f') (hd : d.Part O d') (he : f'.cfg_edge.Has p q)
    (hl : Alpha.Live f' d' l q) : f.Way f' (Alpha.Live f d l) (pos p) (pos q) := by
  have w := h.live_way he
  have ⟨o, hr, hl⟩ := hl
  have hr' := h.reaches hd hr
  obtain he | ⟨_, c⟩ := h.edge p q he
  · exact .edge he ⟨o, hr'.2, h.live hl⟩
  cases hr with
  | issue hp => exact absurd hp (c.issued _ _)
  | subset _ hs => exact absurd hs (c.subset _ _)
  | forward hr he' _ hb =>
    cases c.only _ he'
    have ⟨ho, hr⟩ := h.reaches hd hr
    have hb := fun hp => h.universal _ (hb ((hd.backward_only _ ho).2 hp))
    refine Facts.Way.mono (P := fun m => Alpha.Reaches f d l o m ∧ OriginLiveOnEntry f o m) ?_
      fun _ h => ⟨o, h⟩
    clear hr'
    generalize pos q = q' at w ⊢
    induction w with
    | edge he hl' => exact .edge he ⟨.forward hr he (hl' _ hl) hb, hl' _ hl⟩
    | step _ hq he hl' ih => exact .step ih hq he ⟨.forward ih.last.1 he (hl' _ hl) hb, hl' _ hl⟩
  | backward _ _ _ hf hu =>
    have ⟨ho, hr⟩ := hr'
    have hf := fun hp => hf ((hd.forward_only _ ho).2 hp)
    have hu := fun hp => hu (h.universal_to _ ho hp)
    refine Facts.Way.mono (P := fun m => Alpha.Reaches f d l o m ∧ OriginLiveOnEntry f o m) ?_
      fun _ h => ⟨o, h⟩
    clear hr'
    generalize pos q = q' at w hr ⊢
    induction w with
    | edge he hl' => exact .edge he ⟨hr, hl' _ hl⟩
    | step _ hq he hl' ih => exact .step (ih (.backward hr he (hl' _ hl) hf hu)) hq he ⟨hr, hl' _ hl⟩

theorem inScope (h : f.Excerpt O pos f') (hd : d.Part O d') (hi : f'.loan_issued_at.Has b l a)
    (hs : Alpha.InScope f' d' l p) : Alpha.InScope f d l (pos p) := by
  induction hs with
  | @issue _ _ q hp hk he hl =>
    have hk := fun hp => hk (h.killed _ _ _ _ hi hp)
    have w := h.loan_way hd he hl
    clear he
    generalize pos q = q' at w ⊢
    induction w with
    | edge he hl => exact .issue (h.issued _ _ _ hp).2 hk he hl
    | step _ hq he hl ih => exact .step ih (hq.killed _ _ _ hi) he hl
  | @step _ q _ hk he hl ih =>
    have hk := fun hp => hk (h.killed _ _ _ _ hi hp)
    have w := h.loan_way hd he hl
    clear he
    generalize pos q = q' at w ⊢
    induction w with
    | edge he hl => exact .step ih hk he hl
    | step _ hq he hl ih => exact .step ih (hq.killed _ _ _ hi) he hl

/-- An illegal access in the excerpt is one in the function. -/
theorem bothError (h : f.Excerpt O pos f') (hd : d.Part O d') (he : Alpha.BothError f' d' l p) :
    Alpha.BothError f d l (pos p) := by
  have ⟨⟨hp, o, hc, hl⟩, _, hs⟩ := he
  have ⟨_, _, hi⟩ := issue hc
  exact ⟨⟨h.invalidated _ _ hp, o, h.contains hi hc, h.live hl⟩, h.invalidated _ _ hp, h.inScope hd hi hs⟩

end Facts.Excerpt
end VP
