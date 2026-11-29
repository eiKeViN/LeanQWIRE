/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessComputations

/-! # Sparse entry computations for the actual source C graphs -/
@[expose] public section
namespace VyZX.Completeness
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The middle merge preserves both spectator wires. -/
theorem cMerge_entry (γ : ℝ) (y : Register 3) (x : Register 4) :
    (ZX.completenessCMerge γ).denote y x =
      (if y 0 = x 0 then 1 else 0) * redCoefficient γ (y 1) (x 1) (x 2) *
        (if y 2 = x 3 then 1 else 0) := by
  simp [ZX.completenessCMerge, ZX.denote_stack, tensor_apply, xMerge_entry,
    Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
  rfl

/-- The left bend copies its second input and merges it with its first input. -/
theorem cLeftBend_entry (γ : ℝ) (y x : Register 2) :
    (ZX.completenessCLeftBend γ).denote y x =
      redCoefficient (-γ) (y 0) (x 0) (x 1) * (if y 1 = x 1 then 1 else 0) := by
  cases hx₀ : x 0 <;> cases hx₁ : x 1 <;>
    cases hy₀ : y 0 <;> cases hy₁ : y 1 <;>
    simp [ZX.completenessCLeftBend, ZX.denote_compose, ZX.denote_stack,
      Matrix.mul_apply, Examples.sum_register_three, tensor_apply,
      xMerge_entry, zCopy_entry, Matrix.one_apply, funext_iff, Fin.forall_fin_succ,
      Examples.bits3, greenCoefficient]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all

/-- The right bend copies its first input and merges it with its second input. -/
theorem cRightBend_entry (γ : ℝ) (y x : Register 2) :
    (ZX.completenessCRightBend γ).denote y x =
      (if y 0 = x 0 then 1 else 0) * redCoefficient γ (y 1) (x 0) (x 1) := by
  cases hx₀ : x 0 <;> cases hx₁ : x 1 <;>
    cases hy₀ : y 0 <;> cases hy₁ : y 1 <;>
    simp [ZX.completenessCRightBend, ZX.denote_compose, ZX.denote_stack,
      Matrix.mul_apply, Examples.sum_register_three, tensor_apply,
      xMerge_entry, zCopy_entry, Matrix.one_apply, funext_iff, Fin.forall_fin_succ,
      Examples.bits3, greenCoefficient]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all

theorem cLeftFinish_entry (γ : ℝ) (y x : Register 3) :
    (ZX.completenessCLeftFinish γ).denote y x =
      redCoefficient (-γ) (y 0) (x 0) (x 1) *
        (if y 1 = x 1 then 1 else 0) * (if y 2 = x 2 then 1 else 0) := by
  simp [ZX.completenessCLeftFinish, ZX.denote_stack, tensor_apply,
    cLeftBend_entry, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
  rfl

theorem cRightFinish_entry (γ : ℝ) (y x : Register 3) :
    (ZX.completenessCRightFinish γ).denote y x =
      (if y 0 = x 0 then 1 else 0) * (if y 1 = x 1 then 1 else 0) *
        redCoefficient γ (y 2) (x 1) (x 2) := by
  simp [ZX.completenessCRightFinish, ZX.denote_stack, tensor_apply,
    cRightBend_entry, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
  rfl

end VyZX.Completeness
