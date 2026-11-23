/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.QPEGeneral.Approximation

/-! # Actual QPE with a non-binary eigenphase, on both sides of a grid label -/

namespace SQIRTests.ShorQPEApproximation
open SQIR SQIR.Shor SQIR.Examples
open scoped BigOperators

noncomputable def thirdPhase : UnitaryProgram 1 := .U1 0 (2*Real.pi/3)
def target : Register 1 → ℂ := Pi.single (fun _ => true) 1

/-- The target is an eigenvector of an actual one-qubit U1 instruction. -/
theorem thirdPhase_eigen :
    thirdPhase.matrix.val.mulVec target = QFT.turn (1/3) • target := by
  funext a
  simp only [thirdPhase, UnitaryProgram.U1, UnitaryProgram.matrix, Qubit.U3_phase,
    target, Matrix.mulVec_single_one, Matrix.col_apply, Register.unitaryAt_zero,
    Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Register.splitSucc,
    Equiv.coe_fn_mk, Matrix.UnitaryGroup.one_val, Matrix.one_apply]
  have he : (fun q : Fin 0 => a q.succ) = (fun _ : Fin 0 => true) := Subsingleton.elim _ _
  have ha : a = (fun _ => true) ↔ a 0 = true := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext q; have hq : q = 0 := Subsingleton.elim _ _; subst q; exact h
  simp only [he, ↓reduceIte, mul_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ha]
  cases h : a 0 <;> simp [qubitUnitary, Qubit.phase, finTwoEquiv, QFT.turn]
  congr 1

theorem target_normalized : ∑ y, Complex.normSq (target y) = 1 := by
  simp [target, Pi.single_apply]

/-- One estimator bit samples above the phase: signed error `1/3 - 1/2 = -1/6`. -/
example : (1/4 : ℝ) ≤ QPE.outcomeProbability (n := 1)
    ((QPE.circuit 1 thirdPhase).lower.matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) target)) (fun _ => true) := by
  apply native_nearest_probability 1 thirdPhase target (1/3) _ thirdPhase_eigen target_normalized
  norm_num [QFT.value]

/-- Two estimator bits sample below the phase: signed error `1/3 - 1/4 = 1/12`. -/
example : (1/4 : ℝ) ≤ QPE.outcomeProbability (n := 1)
    ((QPE.circuit 2 thirdPhase).lower.matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) target)) (![false,true] : Register 2) := by
  apply native_nearest_probability 2 thirdPhase target (1/3) _ thirdPhase_eigen target_normalized
  norm_num [QFT.value]

/-- The integer order-index interface discharges the approximation automatically. -/
example : (1/4 : ℝ) ≤ QPE.outcomeProbability (n := 1)
    ((QPE.circuit 2 thirdPhase).matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) target))
      (Register.ofNatBE 2 (SamplingGrid.nearest 4 3 1)) := by
  exact nearestGrid_probability 2 thirdPhase target (by decide : 0 < 3)
    (by decide) (1 : Fin 3) (by simpa using thirdPhase_eigen) target_normalized

/-- The zero-width boundary still has an actual measurement and needs no special axiom. -/
example : (1/4 : ℝ) ≤ QPE.outcomeProbability (n := 1)
    ((QPE.circuit 0 thirdPhase).lower.matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) target)) (fun _ => false) := by
  apply native_nearest_probability 0 thirdPhase target (1/3) _ thirdPhase_eigen target_normalized
  norm_num [QFT.value]

end SQIRTests.ShorQPEApproximation
