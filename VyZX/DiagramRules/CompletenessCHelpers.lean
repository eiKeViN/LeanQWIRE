/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessCComputations
public import VyZX.CoreRules.AdditionRules

/-! # The five exact source C computation stages

All phases, Boolean boundary values and complex scale factors remain arbitrary.
The intermediate entry formulas compute the actual source graphs.
-/
@[expose] public section
namespace VyZX.Completeness
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Source `completeness_C_step1`, including its twice-π branch. -/
theorem completeness_C_step1 (β : ℝ) (b : Bool) :
    ZX.Exact ((ZX.xSpider 0 2 (if b then Real.pi + Real.pi else Real.pi)).compose
      ((ZX.zSpider 1 0 β).stack ZX.wire))
      ((ZX.zSpider 0 1 β).compose (if b then ZX.wire else ZX.notGate)) := by
  ext y x
  cases b <;> cases hy : y 0 <;>
    simp [ZX.denote_compose, ZX.denote_stack, Matrix.mul_apply, sum_register_two,
      sum_register_one, tensor_apply, ZX.denote_notGate, Matrix.one_apply,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, Fin.prod_univ_succ,
      hadamard_entry, zSpiderMatrix,
      constant, bits2, funext_iff, Fin.forall_fin_succ,
      phase_add, hy, invSqrtTwo_as_div]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]
  all_goals ring

/-- Source `completeness_C_step1'`, with its zero/π branches. -/
theorem completeness_C_step1' (β : ℝ) (b : Bool) :
    ZX.Exact ((ZX.xSpider 0 2 (if b then Real.pi else 0)).compose
      ((ZX.zSpider 1 0 β).stack ZX.wire))
      ((ZX.zSpider 0 1 β).compose (if b then ZX.notGate else ZX.wire)) := by
  ext y x
  cases b <;> cases hy : y 0 <;>
    simp [ZX.denote_compose, ZX.denote_stack, Matrix.mul_apply, sum_register_two,
      sum_register_one, tensor_apply, ZX.denote_notGate, Matrix.one_apply,
      xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, Fin.prod_univ_succ,
      hadamard_entry, zSpiderMatrix,
      constant, bits2, funext_iff, Fin.forall_fin_succ,
      hy, invSqrtTwo_as_div]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]
  all_goals ring

private theorem fourBits_basis (b₀ b₁ b₂ b₃ : Bool) :
    (((ZX.stateBit b₀).stack (ZX.stateBit b₁)).stack
      ((ZX.stateBit b₂).stack (ZX.stateBit b₃))).denote =
        (ZX.basisState (Examples.bits4 b₀ b₁ b₂ b₃)).denote := by
  ext y x
  simp only [ZX.denote_stack, tensor_apply, ZX.denote_stateBit, ZX.denote_basisState]
  change ((if y 0 = b₀ then 1 else 0) * (if y 1 = b₁ then 1 else 0)) *
    ((if y 2 = b₂ then 1 else 0) * (if y 3 = b₃ then 1 else 0)) = _
  have h : y = Examples.bits4 b₀ b₁ b₂ b₃ ↔
      y 0 = b₀ ∧ y 1 = b₁ ∧ y 2 = b₂ ∧ y 3 = b₃ := by
    simp [funext_iff, Fin.forall_fin_succ, Examples.bits4]
  split_ifs <;> simp_all

/-- Source `completeness_C_step2`: the exact middle parity-merge factor is one half. -/
theorem completeness_C_step2 (b₀ b₁ b₂ b₃ : Bool) (γ : ℝ) (c : ℂ) :
    ZX.Exact ((ZX.scale c (((ZX.stateBit b₀).stack (ZX.stateBit b₁)).stack
      ((ZX.stateBit b₂).stack (ZX.stateBit b₃)))).compose (ZX.completenessCMerge γ))
      (ZX.scale (c / 2) (((ZX.stateBit b₀).stack
        (ZX.xSpider 0 1 (if b₁ ^^ b₂ then γ + Real.pi else γ))).stack (ZX.stateBit b₃))) := by
  ext y x
  rw [ZX.denote_compose, ZX.denote_scale, fourBits_basis, Matrix.mul_smul]
  change c * (((ZX.basisState (Examples.bits4 b₀ b₁ b₂ b₃)).compose
    (ZX.completenessCMerge γ)).denote y x) = _
  rw [ZX.compose_basisState, cMerge_entry]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    cases hy₀ : y 0 <;> cases hy₁ : y 1 <;> cases hy₂ : y 2 <;>
    simp [ZX.denote_scale, Matrix.smul_apply, ZX.denote_stack, tensor_apply,
      ZX.denote_stateBit, xSpider_zero_one, redCoefficient, Examples.bits4,
      phase_add]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]
  all_goals ring

/-- The two amplitudes of the source's red-state input. -/
noncomputable def redStateCoefficient (α : ℝ) (b : Bool) : ℂ :=
  if b then (1 - phase α) / (Real.sqrt 2 : ℂ)
  else (1 + phase α) / (Real.sqrt 2 : ℂ)

theorem cLeftState_entry (b₀ b₁ : Bool) (α γ : ℝ) (c : ℂ)
    (y : Register 3) (x : Register 0) :
    ((ZX.scale c (((ZX.stateBit b₀).stack (ZX.xSpider 0 1 α)).stack
      (ZX.stateBit b₁))).compose (ZX.completenessCLeftFinish γ)).denote y x =
      c * redStateCoefficient α (y 1) * redCoefficient (-γ) (y 0) b₀ (y 1) *
        (if y 2 = b₁ then 1 else 0) := by
  cases b₀ <;> cases b₁ <;>
    cases hy₀ : y 0 <;> cases hy₁ : y 1 <;> cases hy₂ : y 2 <;>
    simp [ZX.denote_compose, ZX.denote_scale, Matrix.smul_apply,
      Matrix.mul_apply, Examples.sum_register_three, cLeftFinish_entry,
      ZX.denote_stack, tensor_apply, ZX.denote_stateBit, xSpider_zero_one,
      Examples.bits3, redStateCoefficient, hy₀, hy₁, hy₂]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all
  all_goals ring

theorem cRightState_entry (b₀ b₁ : Bool) (α γ : ℝ) (c : ℂ)
    (y : Register 3) (x : Register 0) :
    ((ZX.scale c (((ZX.stateBit b₀).stack (ZX.xSpider 0 1 α)).stack
      (ZX.stateBit b₁))).compose (ZX.completenessCRightFinish γ)).denote y x =
      c * (if y 0 = b₀ then 1 else 0) * redStateCoefficient α (y 1) *
        redCoefficient γ (y 2) (y 1) b₁ := by
  cases b₀ <;> cases b₁ <;>
    cases hy₀ : y 0 <;> cases hy₁ : y 1 <;> cases hy₂ : y 2 <;>
    simp [ZX.denote_compose, ZX.denote_scale, Matrix.smul_apply,
      Matrix.mul_apply, Examples.sum_register_three, cRightFinish_entry,
      ZX.denote_stack, tensor_apply, ZX.denote_stateBit, xSpider_zero_one,
      Examples.bits3, redStateCoefficient, hy₀, hy₁, hy₂]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all
  all_goals ring

/-- Source `completeness_C_step3`, retaining its actual sum of two scaled graphs. -/
theorem completeness_C_step3
    (b₀ b₁ : Bool) (α : ℝ) (c : ℂ) (γ : ℝ) :
    ZX.Exact ((ZX.scale c (((ZX.stateBit b₀).stack (ZX.xSpider 0 1 α)).stack
      (ZX.stateBit b₁))).compose (ZX.completenessCLeftFinish γ))
      (ZX.scale (c / ((Real.sqrt 2 : ℂ) * 2))
        ((ZX.add
          (ZX.scale (1 + phase α) ((ZX.xSpider 0 1
            (if b₀ then Real.pi - γ else -γ)).stack ZX.state0))
          (ZX.scale (1 - phase α) ((ZX.xSpider 0 1
            (if b₀ then -γ else Real.pi - γ)).stack ZX.state1))).stack (ZX.stateBit b₁))) := by
  ext y x
  rw [cLeftState_entry]
  cases b₀ <;> cases b₁ <;>
    cases hy₀ : y 0 <;> cases hy₁ : y 1 <;> cases hy₂ : y 2 <;>
    simp [ZX.denote_scale, Matrix.smul_apply, ZX.denote_stack, tensor_apply,
      ZX.denote_add, Matrix.add_apply, ZX.denote_stateBit, xSpider_zero_one,
      redStateCoefficient, redCoefficient, sub_eq_add_neg, phase_add]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]
  all_goals ring

/-- Source `completeness_C_step3'`, with the spectator on the first output wire. -/
theorem completeness_C_step3'
    (b₀ b₁ : Bool) (α : ℝ) (c : ℂ) (γ : ℝ) :
    ZX.Exact ((ZX.scale c (((ZX.stateBit b₀).stack (ZX.xSpider 0 1 α)).stack
      (ZX.stateBit b₁))).compose (ZX.completenessCRightFinish γ))
      (ZX.scale (c / ((Real.sqrt 2 : ℂ) * 2))
        ((ZX.stateBit b₀).stack (ZX.add
          (ZX.scale (1 + phase α) (ZX.state0.stack (ZX.xSpider 0 1
            (if b₁ then γ + Real.pi else γ))))
          (ZX.scale (1 - phase α) (ZX.state1.stack (ZX.xSpider 0 1
            (if b₁ then γ else γ + Real.pi))))))) := by
  ext y x
  rw [cRightState_entry]
  cases b₀ <;> cases b₁ <;>
    cases hy₀ : y 0 <;> cases hy₁ : y 1 <;> cases hy₂ : y 2 <;>
    simp [ZX.denote_scale, Matrix.smul_apply, ZX.denote_stack, tensor_apply,
      ZX.denote_add, Matrix.add_apply, ZX.denote_stateBit, xSpider_zero_one,
      redStateCoefficient, redCoefficient, phase_add]
  all_goals dsimp [Register.splitAdd, finSumFinEquiv]
  all_goals simp_all
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]
  all_goals ring

end VyZX.Completeness
