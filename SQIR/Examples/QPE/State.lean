/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.QPE.Reversal
public import SQIR.Examples.BernsteinVazirani

/-! # Tensor-state and exact Fourier interfaces for phase estimation -/

@[expose] public section
namespace SQIR.Examples.QPE
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Estimator state and arbitrary target eigenvector, with an explicit register split. -/
def joint {k n : Nat} (φ : Register k → ℂ) (ψ : Register n → ℂ) : Register (k+n) → ℂ :=
  fun z => φ ((Register.splitAdd k n) z).1 * ψ ((Register.splitAdd k n) z).2

/-- A physical estimator operation preserves the complete target vector as a spectator. -/
theorem estimator_action {k n : Nat} (p : UnitaryProgram k)
    (φ : Register k → ℂ) (ψ : Register n → ℂ) (x : Register k) (y : Register n) :
    (p.par (.skip n)).matrix.val.mulVec (joint φ ψ)
      ((Register.splitAdd k n).symm (x,y)) = p.matrix.val.mulVec φ x * ψ y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (Register.splitAdd k n).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  simp only [UnitaryProgram.matrix, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Matrix.UnitaryGroup.one_val,
    Matrix.one_apply, joint, Equiv.apply_symm_apply]
  simp only [mul_ite, ite_mul, mul_zero, mul_one, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Whole-vector form of the estimator/spectator tensor bridge. -/
theorem estimator_joint {k n : Nat} (p : UnitaryProgram k)
    (φ : Register k → ℂ) (ψ : Register n → ℂ) :
    (p.par (.skip n)).matrix.val.mulVec (joint φ ψ) = joint (p.matrix.val.mulVec φ) ψ := by
  funext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Register.splitAdd k n).symm.surjective z
  simpa only [joint, Equiv.apply_symm_apply] using estimator_action p φ ψ x y

/-- Tensoring the actual npar Hadamards prepares uniform estimator amplitudes. -/
theorem hadamards_zero (k : Nat) :
    (BernsteinVazirani.hadamards k).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) = (fun _ => QFT.root^k) := by
  funext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, BernsteinVazirani.hadamards_entry]
  have h (b : Bool) : (qubitUnitary Qubit.H).val b false = QFT.root := by
    cases b <;> simp [qubitUnitary, Qubit.H, finTwoEquiv, QFT.root]
  simp_rw [h]
  simp

/-- The phase kickback state of an eigenphase measured in full turns. -/
noncomputable def phaseState (k : Nat) (θ : ℝ) : Register k → ℂ :=
  fun x => QFT.root^k * QFT.turn (θ * QFT.value x)

/-- An exactly representable binary phase is an actual Fourier basis column. -/
theorem phaseState_exact {k : Nat} (z : Register k) :
    phaseState k ((QFT.value z : ℝ) / 2^k) =
      (QFT.fourier k).matrix.val.mulVec (Pi.single z 1) := by
  funext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, QFT.fourier_entry]
  unfold phaseState
  congr 2
  ring

/-- Exact inverse QFT recovers the binary phase assignment without disturbing the eigenvector. -/
theorem inverse_phase_exact {k : Nat} (z : Register k) :
    (QFT.inverse k).matrix.val.mulVec (phaseState k ((QFT.value z : ℝ) / 2^k)) =
      Pi.single z 1 := by
  rw [phaseState_exact, QFT.inverse_correct]

end SQIR.Examples.QPE
