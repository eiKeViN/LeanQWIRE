/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.RZArith.Variable
import VQO.OQASM.TypeCheck

/-! # Variable Fourier arithmetic: endian order, wraparound and complete frames -/

namespace VQOTests.RZArithVariable
open VQO VQO.OQASM VQO.RZArith
set_option backward.isDefEq.respectTransparency false

private def sizes : Fin 3 → Nat := fun reg => if reg = 2 then 1 else 3
private def target : Fin 3 := 0
private def addend : Fin 3 := 1
private def spectator : Pos sizes := ⟨2, ⟨0, by decide⟩⟩
private def env : ModeEnv 3 := fun _ => .nor

private def phases (p : Pos sizes) : Phase 4 :=
  (p.1.val * 3 + p.2.val + 1 : Nat)

private def base : State 4 sizes := fun p => .nor true (phases p)

private def prepared (a b : Nat) : State 4 sizes :=
  putNormalLE (putNormalLE base addend (BitVec.ofNat 3 b)) target (BitVec.ofNat 3 a)

private def add : Expr sizes := rz_full_adder_form target 3 addend
private def sub : Expr sizes := rz_full_sub_form target 3 addend

/-- All three-bit operand pairs use the source's little endian normal interface. -/
example : ∀ a b : Fin 8,
    (normalWordLE (add.eval (prepared a.val b.val)) target).toNat =
      (a.val + b.val) % 8 := by decide

example : ∀ a b : Fin 8,
    (normalWordLE (sub.eval (prepared a.val b.val)) target).toNat =
      (a.val + 8 - b.val) % 8 := by decide

/-- A dirty read-only operand, all its phases and the spectator survive both operations. -/
example : ∀ a b : Fin 8,
    add.eval (prepared a.val b.val) spectator = base spectator := by decide

example : ∀ i : Fin 3,
    add.eval (prepared 6 5) ⟨addend, i⟩ = prepared 6 5 ⟨addend, i⟩ := by decide

example : ∀ i : Fin 3,
    sub.eval (prepared 1 3) ⟨target, i⟩ =
      .nor ((6 : BitVec 3).getLsbD i.val) (phases ⟨target, i⟩) := by decide

/-- A partial descending loop includes bit zero and excludes the high addend bit. -/
example : (rz_full_adder' target 2 3 addend).eval
    (putPhi (prepared 0 5) target (2 : BitVec 3)) =
      putPhi (prepared 0 5) target (3 : BitVec 3) := by decide

/-- Its literal first controlled rotation is the highest selected control. -/
example : rz_full_adder' (sizes := sizes) target 2 3 addend =
    .seq (.cu ⟨addend, ⟨1, by decide⟩⟩ (.sr 1 target))
      (.seq (.cu ⟨addend, ⟨0, by decide⟩⟩ (.sr 2 target)) .skip) := by decide

example : add.inferMode env = some env := by decide
example : sub.inferMode env = some env := by decide

private theorem prepared_invariant (a b : Nat) : State.Invariant env (prepared a b) := by
  constructor
  · rw [State.rightMode_iff]
    intro p
    simp only [prepared, putNormalLE, putNormalBE, State.updateRegister]
    split_ifs <;> rfl
  · intro reg bound h
    simp [env] at h

private def placement : Layout sizes := (Layout.canonical sizes).trans
  (Equiv.swap (⟨0, by decide⟩ : Fin (width sizes)) ⟨6, by decide⟩)

/-- The exact native theorem includes a noncanonical layout and nonzero scalar phases. -/
example :
    let ht := rz_full_adder_form_well_typed env target addend 3
      (by decide) rfl rfl (by decide)
    let wf := rz_full_adder_form_wellFormed (sizes := sizes) target addend 3
      (by decide) (by decide)
    (ht.compile wf placement).gates.realize.matrix.val.mulVec
        (State.denote placement (prepared 6 5)) =
      State.denote (ht.compile wf placement).layoutOut
        (putNormalLE (prepared 6 5) target (3 : BitVec 3)) := by
  have hw : NormalWordLE (prepared 6 5) target (6 : BitVec 3) :=
    normalWordLE_put _ _ _
  have henv : env.WellFormed 4 sizes := by
    intro reg bound h
    simp [env] at h
  have hword : (6 : BitVec (sizes target)) +
      BitVec.ofNat (sizes target) (normalWordLE (prepared 6 5) addend).toNat =
        (3 : BitVec (sizes target)) := by decide
  simpa only [hword] using
    rz_full_adder_form_compile_sound env target addend (by decide) rfl rfl
      (by decide) (by decide) (by decide) henv (prepared 6 5) (prepared_invariant 6 5)
      (6 : BitVec 3) hw placement

end VQOTests.RZArithVariable
