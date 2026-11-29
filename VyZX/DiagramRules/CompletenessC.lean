/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessCComputations

/-! # The three-parameter source C equation

Sparse contractions retain the actual three output wires. In particular no phase
or scalar premise is added to the source's unrestricted real parameters.
-/
@[expose] public section
namespace VyZX.Completeness
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

theorem inject_entry (α β : ℝ) (y x : Register 1) :
    (ZX.completenessInject α β).denote y x =
      redCoefficient β (y 0) false (x 0) + phase α * redCoefficient β (y 0) true (x 0) := by
  simp only [ZX.completenessInject, ZX.denote_compose, ZX.denote_stack,
    ZX.denote_zSpider, ZX.denote_xSpider, ZX.denote_wire]
  rw [Matrix.mul_apply, sum_register_two]
  simp only [tensor_apply, Matrix.one_apply]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [xMerge_entry, zSpider_zero_one, bits2, Register.splitAdd, finSumFinEquiv,
      funext_iff, Fin.forall_fin_succ, hy, hx]
  all_goals ring

noncomputable def injectZeroCoefficient (α : ℝ) (out input : Bool) : ℂ :=
  (Real.sqrt 2 : ℂ) / 2 * if out = input then 1 else phase α

noncomputable def injectPiCoefficient (α : ℝ) (out input : Bool) : ℂ :=
  (Real.sqrt 2 : ℂ) / 2 * if out = input then phase α else 1

theorem inject_zero_entry (α : ℝ) (y x : Register 1) :
    (ZX.completenessInject α 0).denote y x = injectZeroCoefficient α (y 0) (x 0) := by
  rw [inject_entry]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [redCoefficient, injectZeroCoefficient] <;> ring

theorem inject_pi_entry (α : ℝ) (y x : Register 1) :
    (ZX.completenessInject α Real.pi).denote y x = injectPiCoefficient α (y 0) (x 0) := by
  rw [inject_entry]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [redCoefficient, injectPiCoefficient] <;> ring

theorem duplicateMerge_entry (α β γ : ℝ) (y : Register 3) (x : Register 2) :
    (ZX.completenessCDuplicateMerge α β γ).denote y x =
      if y 0 = x 0 ∧ y 2 = x 1 then
        greenCoefficient α (x 0) * greenCoefficient β (x 1) *
          redCoefficient γ (y 1) (x 0) (x 1) else 0 := by
  simp only [ZX.completenessCDuplicateMerge, ZX.denote_compose, ZX.denote_stack,
    ZX.denote_zSpider]
  rw [Matrix.mul_apply, Examples.sum_register_four]
  simp only [cMerge_entry, tensor_apply, zCopy_entry]
  cases h₀ : y 0 <;> cases h₂ : y 2 <;> cases h₃ : x 0 <;> cases h₄ : x 1 <;>
    simp [Examples.bits4, Register.splitAdd, finSumFinEquiv, h₃, h₄]
  all_goals ring

/-- A zero-phase copy feeds equal input bits to every following rectangular matrix. -/
theorem after_copy {m : Nat} (A : Operator 2 m) (y : Register m) (x : Register 1) :
    (A * zSpiderMatrix 1 2 0) y x = A y (constant 2 (x 0)) := by
  rw [mul_zSpiderMatrix]
  cases hx : x 0 <;> simp [register_one_eq_constant_iff, hx]

theorem duplicateMerge_mul {n : Nat} (α β γ : ℝ) (A : Operator n 2)
    (y : Register 3) (x : Register n) :
    ((ZX.completenessCDuplicateMerge α β γ).denote * A) y x =
      greenCoefficient α (y 0) * greenCoefficient β (y 2) *
        redCoefficient γ (y 1) (y 0) (y 2) * A (bits2 (y 0) (y 2)) x := by
  rw [Matrix.mul_apply, sum_register_two]
  cases h₀ : y 0 <;> cases h₂ : y 2 <;>
    simp [duplicateMerge_entry, bits2, h₀, h₂]

theorem leftFinish_mul {n : Nat} (γ : ℝ) (A : Operator n 3)
    (y : Register 3) (x : Register n) :
    ((ZX.completenessCLeftFinish γ).denote * A) y x =
      redCoefficient (-γ) (y 0) false (y 1) * A (Examples.bits3 false (y 1) (y 2)) x +
      redCoefficient (-γ) (y 0) true (y 1) * A (Examples.bits3 true (y 1) (y 2)) x := by
  rw [Matrix.mul_apply, Examples.sum_register_three]
  cases h₁ : y 1 <;> cases h₂ : y 2 <;>
    simp [cLeftFinish_entry, Examples.bits3, h₁, h₂]
  all_goals ring

theorem rightFinish_mul {n : Nat} (γ : ℝ) (A : Operator n 3)
    (y : Register 3) (x : Register n) :
    ((ZX.completenessCRightFinish γ).denote * A) y x =
      redCoefficient γ (y 2) (y 1) false * A (Examples.bits3 (y 0) (y 1) false) x +
      redCoefficient γ (y 2) (y 1) true * A (Examples.bits3 (y 0) (y 1) true) x := by
  rw [Matrix.mul_apply, Examples.sum_register_three]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;>
    simp [cRightFinish_entry, Examples.bits3, h₀, h₁]

theorem CLeft_entry (α β γ : ℝ) (y : Register 3) (x : Register 1) :
    (ZX.completenessCLeft α β γ).denote y x =
      redCoefficient (-γ) (y 0) false (y 1) * greenCoefficient β false *
        greenCoefficient α (y 2) * redCoefficient γ (y 1) false (y 2) *
        (injectPiCoefficient β false (x 0) * injectZeroCoefficient α (y 2) (x 0)) +
      redCoefficient (-γ) (y 0) true (y 1) * greenCoefficient β true *
        greenCoefficient α (y 2) * redCoefficient γ (y 1) true (y 2) *
        (injectPiCoefficient β true (x 0) * injectZeroCoefficient α (y 2) (x 0)) := by
  simp only [ZX.completenessCLeft, ZX.denote_compose, ZX.denote_stack, ZX.denote_zSpider]
  rw [leftFinish_mul]
  rw [duplicateMerge_mul (n := 1), duplicateMerge_mul (n := 1),
    after_copy (m := 2), after_copy (m := 2)]
  simp [tensor_apply, inject_pi_entry, inject_zero_entry, Examples.bits3, bits2]
  simp [Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
    Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, constant]
  ring

theorem CRight_entry (α β γ : ℝ) (y : Register 3) (x : Register 1) :
    (ZX.completenessCRight α β γ).denote y x =
      redCoefficient γ (y 2) (y 1) false * greenCoefficient α (y 0) *
        greenCoefficient β false * redCoefficient (-γ) (y 1) (y 0) false *
        (injectZeroCoefficient α (y 0) (x 0) * injectPiCoefficient β false (x 0)) +
      redCoefficient γ (y 2) (y 1) true * greenCoefficient α (y 0) *
        greenCoefficient β true * redCoefficient (-γ) (y 1) (y 0) true *
        (injectZeroCoefficient α (y 0) (x 0) * injectPiCoefficient β true (x 0)) := by
  simp only [ZX.completenessCRight, ZX.denote_compose, ZX.denote_stack, ZX.denote_zSpider]
  rw [rightFinish_mul]
  rw [duplicateMerge_mul (n := 1), duplicateMerge_mul (n := 1),
    after_copy (m := 2), after_copy (m := 2)]
  simp [tensor_apply, inject_pi_entry, inject_zero_entry, Examples.bits3, bits2]
  simp [Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
    Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, constant]
  ring

end VyZX.Completeness

namespace VyZX.ZX
open Completeness

theorem completeness_C (α β γ : ℝ) :
    Exact (completenessCLeft α β γ) (completenessCRight α β γ) := by
  change _ = _
  ext y x
  rw [CLeft_entry, CRight_entry]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;> cases h₂ : y 2 <;> cases h₃ : x 0 <;>
    simp [-phase_neg, redCoefficient, greenCoefficient, injectPiCoefficient,
      injectZeroCoefficient, phase_neg_inv]
  all_goals field_simp
  all_goals ring

end VyZX.ZX
