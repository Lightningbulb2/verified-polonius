/-
# The state of a program with names for all levels

The machine of `Safety/Lang.lean` keeps the variables of each running function apart. `join E i s` is one state for
all of them: it has the variables of the state `s` under the names of level `i`, and those in `E` for the other levels.
A step of a function does the same there, whatever names it uses (`step_ren`).
-/
import Safety.Levels

namespace Safety

def join (E : Nat → Var → Option Block) (i : Nat) (s : State) : State :=
  { s with env := fun v => if v = enc (dec v).1 (dec v).2 then put E i s.env (dec v).1 (dec v).2 else none }

/-- All variables of the state have names for levels. -/
def Named (s : State) : Prop := ∀ {v b}, s.env v = some b → ∃ i x, v = enc i x

section
variable (E : Nat → Var → Option Block) (i : Nat)

@[simp] theorem join_env (s : State) (j x : Nat) : (join E i s).env (enc j x) = put E i s.env j x := by simp [join]

theorem join_named (s : State) : Named (join E i s) := by
  intro v b h
  simp only [join] at h
  split at h
  · next hv => exact ⟨_, _, hv⟩
  · cases h

theorem join_ext {s t : State} (hs : Named s) (env : ∀ j x, s.env (enc j x) = put E i t.env j x)
    (mem : s.mem = t.mem) (next : s.next = t.next) (inputs : s.inputs = t.inputs) : s = join E i t := by
  cases s; cases t
  simp only at mem next inputs env
  subst mem next inputs
  simp only [join, State.mk.injEq, and_true]
  funext v
  split
  · next hv => rw [← env, ← hv]
  · next hv =>
    refine Option.eq_none_iff_forall_ne_some.2 fun b hb => hv ?_
    obtain ⟨i, x, rfl⟩ := hs hb
    simp

theorem join_write (s : State) (a : Addr) (w : Val) :
    (join E i s).write a w = (s.write a w).map (join E i) := by
  simp only [State.write, join]
  rcases s.mem a.block with _ | v
  · rfl
  · simp only
    rcases v.at a.path with _ | u <;> rfl

theorem join_free (s : State) (a : Block) : (join E i s).free a = (s.free a).map (join E i) := by
  simp only [State.free, join]
  rcases s.mem a with _ | v <;> rfl

theorem join_alloc (s : State) (x : Var) : (join E i s).alloc (enc i x) = join E i (s.alloc x) := by
  refine join_ext E i ?_ ?_ rfl rfl rfl
  · intro v b hv
    simp only [State.alloc] at hv
    split at hv
    · next hv' => exact ⟨_, _, hv'⟩
    · exact join_named E i s hv
  · intro j y
    simp only [State.alloc, enc_inj, join_env]
    by_cases hj : j = i
    · subst hj; simp only [true_and, put_same]; rfl
    · simp [put_other _ _ hj, hj]

theorem join_forget (s : State) (x : Var) :
    { join E i s with env := fun v => if v = enc i x then none else (join E i s).env v } =
      join E i { s with env := fun y => if y = x then none else s.env y } := by
  refine join_ext E i ?_ ?_ rfl rfl rfl
  · intro v b hv
    simp only at hv
    split at hv
    · cases hv
    · exact join_named E i s hv
  · intro j y
    simp only [enc_inj, join_env]
    by_cases hj : j = i
    · subst hj; simp [put_same]
    · simp [put_other _ _ hj, hj]

/-- It does not matter which level is seen as the one of the state. -/
theorem join_swap {s : State} {j : Nat} (hj : j ≠ i) (env : Var → Option Block) (h : s.env = E i) :
    join (put E j env) i s = join E j { s with env } := by
  refine join_ext E j (join_named _ i s) (fun l x => ?_) rfl rfl rfl
  rw [join_env]
  by_cases hl : l = i
  · subst hl; rw [put_same, put_other _ _ (Ne.symm hj), h]
  · rw [put_other _ _ hl]

theorem join_check (s : State) (e : Err) (n : Nat) (v : Val) : (join E i s).check e n v = s.check e n v := by
  induction n, v using Val.boundRec with
  | uninit | int | ref | zero => simp only [State.check]
  | box n b ih =>
    simp only [State.check]
    have : (join E i s).read ⟨b, []⟩ = s.read ⟨b, []⟩ := rfl
    rw [this]
    rcases s.read ⟨b, []⟩ with _ | w
    · rfl
    · exact ih w
  | pair n v w ih₁ ih₂ => simp only [State.check, ih₁, ih₂]
  | left n v ih | right n v ih => simp only [State.check]; exact ih

theorem join_dropVal (s : State) (n : Nat) (v : Val) :
    (join E i s).dropVal n v = (s.dropVal n v).map (join E i) := by
  induction n, v using Val.boundRec generalizing s with
  | uninit | int | ref | zero => simp only [State.dropVal]; rfl
  | box n b ih =>
    simp only [State.dropVal]
    have : (join E i s).read ⟨b, []⟩ = s.read ⟨b, []⟩ := rfl
    rw [this]
    rcases s.read ⟨b, []⟩ with _ | w
    · rfl
    · simp only [bind, Except.bind, ih]
      rcases s.dropVal n w with _ | s'
      · rfl
      · exact join_free E i s' b
  | pair n v w ih₁ ih₂ =>
    simp only [State.dropVal, bind, Except.bind, ih₁]
    rcases s.dropVal n v with _ | s'
    · rfl
    · exact ih₂ s'
  | left n v ih | right n v ih => simp only [State.dropVal]; exact ih s

end

section
variable {P Q : Program} {i : Nat} (h : Contains Q P i) (E : Nat → Var → Option Block)
include h

theorem addr_ren (s : State) (x : Var) (π : List Proj) : (join E i s).addr Q (enc i x) π = s.addr P x π := by
  induction π with
  | nil => simp only [State.addr, join_env, put_same]
  | cons σ π ih =>
    have miss : Place.missing Q ⟨enc i x, π⟩ = Place.missing P ⟨x, π⟩ := by
      simp only [Place.missing]
      rw [show (⟨enc i x, π⟩ : Place) = Place.ren i ⟨x, π⟩ from rfl, Place.owned_ren h]
    have read : ∀ a, (join E i s).read a = s.read a := fun _ => rfl
    simp only [State.addr, ih, read, miss]

theorem load_ren (s : State) (p : Place) : (join E i s).load Q (p.ren i) = s.load P p := by
  have miss : (p.ren i).missing Q = p.missing P := by simp only [Place.missing, Place.owned_ren h]
  have read : ∀ a, (join E i s).read a = s.read a := fun _ => rfl
  have next : (join E i s).next = s.next := rfl
  simp only [State.load, miss, join_check, read, next]
  rw [show (p.ren i).var = enc i p.var from rfl, show (p.ren i).path = p.path from rfl, addr_ren h]

theorem operand_ren (s : State) (o : Operand) :
    (join E i s).operand Q (o.ren i) = (s.operand P o).map fun (v, t) => (v, join E i t) := by
  cases o with
  | const n => rfl
  | copy p =>
    simp only [Operand.ren, State.operand, load_ren h]
    rcases s.load P p with _ | ⟨a, v⟩ <;> rfl
  | move p =>
    simp only [Operand.ren, State.operand, load_ren h]
    rcases s.load P p with _ | ⟨a, v⟩
    · rfl
    · simp only [bind, Except.bind, join_write]
      rcases s.write a .uninit with _ | t <;> rfl

theorem expr_ren (s : State) (e : Expr) :
    (join E i s).expr Q (e.ren i) = (s.expr P e).map fun (v, t) => (v, join E i t) := by
  induction e generalizing s with
  | op o => exact operand_ren h E s o
  | pair a b iha ihb =>
    simp only [Expr.ren, State.expr, iha, bind, Except.bind]
    rcases s.expr P a with _ | ⟨v, t⟩
    · rfl
    · simp only [Except.map, ihb]
      rcases t.expr P b with _ | ⟨w, t⟩ <;> rfl
  | left a t ih | right t a ih =>
    simp only [Expr.ren, State.expr, ih, bind, Except.bind]
    rcases s.expr P a with _ | ⟨v, t⟩ <;> rfl

theorem tag_ren (s : State) (values : List Int) (p : Place) :
    (join E i s).tag Q (p.ren i) values = s.tag P p values := by
  induction values generalizing p with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => rfl
    | cons m ns =>
      have miss : (p.ren i).missing Q = p.missing P := by simp only [Place.missing, Place.owned_ren h]
      have read : ∀ a, (join E i s).read a = s.read a := fun _ => rfl
      have right : (join E i s).tag Q ⟨enc i p.var, .right :: p.path⟩ (m :: ns) = _ := ih ⟨p.var, .right :: p.path⟩
      simp only [State.tag, miss, read]
      rw [show (p.ren i).var = enc i p.var from rfl, show (p.ren i).path = p.path from rfl, addr_ren h, right]

theorem rvalue_ren (s : State) (e : Rvalue) :
    (join E i s).rvalue Q (e.ren i) = (s.rvalue P e).map fun (v, t) => (v, join E i t) := by
  cases e with
  | make e => exact expr_ren h E s e
  | ref r m p =>
    simp only [Rvalue.ren, State.rvalue, load_ren h, bind, Except.bind]
    rcases s.load P p with _ | ⟨a, v⟩ <;> rfl
  | box o =>
    simp only [Rvalue.ren, State.rvalue, operand_ren h, bind, Except.bind]
    rcases s.operand P o with _ | ⟨v, t⟩ <;> rfl
  | compute e two =>
    simp only [Rvalue.ren, State.rvalue, expr_ren h, bind, Except.bind]
    rcases s.expr P e with _ | ⟨v, t⟩ <;> rfl
  | tag p values =>
    simp only [Rvalue.ren, State.rvalue, tag_ren h, bind, Except.bind]
    rcases s.tag P p values with _ | n <;> rfl
  | input => rfl

theorem holds_ren (s : State) (p : Place) : (join E i s).holds Q (p.ren i) = s.holds P p := by
  have read : ∀ a, (join E i s).read a = s.read a := fun _ => rfl
  simp only [State.holds, read]
  rw [show (p.ren i).var = enc i p.var from rfl, show (p.ren i).path = p.path from rfl, addr_ren h]

/-- A step does not depend on the names. -/
theorem step_ren (n : Node) (s : State) : step Q ⟨enc i n, join E i s⟩ =
    (step P ⟨n, s⟩).map (Option.map fun c => ⟨enc i c.node, join E i c.st⟩) := by
  simp only [step, h.code]
  rcases P.code n with _ | c
  · rfl
  cases c with
  | assign p e n =>
    simp only [Option.map_some, Instr.ren, rvalue_ren h, bind, Except.bind]
    rcases s.rvalue P e with _ | ⟨v, t⟩
    · rfl
    · simp only [Except.map]
      rw [show (p.ren i).var = enc i p.var from rfl, show (p.ren i).path = p.path from rfl, addr_ren h]
      rcases t.addr P p.var p.path with _ | a
      · rfl
      · simp only [join_write]
        rcases t.write a v with _ | t <;> rfl
  | drop p n =>
    have read : ∀ a, (join E i s).read a = s.read a := fun _ => rfl
    have next : (join E i s).next = s.next := rfl
    simp only [Option.map_some, Instr.ren, Place.owned_ren h, join_check, join_dropVal, read, next]
    rw [show (p.ren i).var = enc i p.var from rfl, show (p.ren i).path = p.path from rfl, addr_ren h]
    simp only [bind, Except.bind]
    rcases s.addr P p.var p.path with _ | a
    · rfl
    simp only
    rcases s.read a with _ | v
    · rfl
    simp only
    split
    · rcases s.dropVal s.next v with _ | t
      · rfl
      simp only [Except.map, join_write]
      rcases t.write a .uninit with _ | t <;> rfl
    · rcases s.check .gone s.next v with _ | _
      · rfl
      simp only
      rcases s.dropVal s.next v with _ | t
      · rfl
      simp only [Except.map, join_write]
      rcases t.write a .uninit with _ | t <;> rfl
  | storageLive x n =>
    simp only [Option.map_some, Instr.ren, join_env, put_same]
    rcases hx : s.env x with _ | b
    · simp only [join_alloc]; rfl
    · rfl
  | storageDead x n =>
    simp only [Option.map_some, Instr.ren, join_env, put_same]
    rcases hx : s.env x with _ | b
    · rfl
    · simp only [join_free, bind, Except.bind]
      rcases s.free b with _ | t
      · rfl
      · simp only [Except.map, join_forget]; rfl
  | goto n => rfl
  | switch o cases other =>
    simp only [Option.map_some, Instr.ren, operand_ren h, bind, Except.bind]
    rcases s.operand P o with _ | ⟨v, t⟩
    · rfl
    · simp only [Except.map]
      cases v with
      | int m => simp only [target_ren]; rfl
      | _ => rfl
  | test p yes no =>
    simp only [Option.map_some, Instr.ren, holds_ren h, bind, Except.bind]
    rcases s.holds P p with _ | b
    · rfl
    · cases b <;> rfl
  | call | ret | resume | unreachable => rfl

end

/-! ## Variables stay where they are -/

theorem State.write_env {s t : State} {a : Addr} {w : Val} (h : s.write a w = .ok t) : t.env = s.env := by
  simp only [State.write] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

theorem State.free_env {s t : State} {a : Block} (h : s.free a = .ok t) : t.env = s.env := by
  simp only [State.free] at h
  split at h
  · cases h
  · cases h; rfl

theorem State.operand_env {P : Program} {s t : State} {o : Operand} {v : Val} (h : s.operand P o = .ok (v, t)) :
    t.env = s.env := by
  cases o with
  | const n => cases h; rfl
  | copy p =>
    simp only [State.operand, bind, Except.bind] at h
    split at h
    · cases h
    · cases h; rfl
  | move p =>
    simp only [State.operand, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next hw => cases h; exact State.write_env hw

end Safety
