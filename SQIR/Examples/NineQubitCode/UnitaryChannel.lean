/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.NineQubitCode.Unitary

/-! # Mixed-state recovery and exact ancilla partial trace for Shor's code

The equation applies to every logical complex matrix, retaining off-diagonal
coherences. Unitarity is used only to prove that the discarded syndrome has trace one.
-/

@[expose] public section
namespace SQIR.Examples.NineQubitCode.UnitaryError
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Preparation of eight zero ancillas beside the logical input. -/
def inputEmbedding : Matrix (Register 9) Bool ℂ := fun x b => ket (inputBasis b) x

/-- Tensor the logical input with the coherent error-dependent syndrome. -/
noncomputable def outputEmbedding (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Register 9) Bool ℂ :=
  fun x b => if x 0 = b then syndrome j q U (fun r => x r.succ) else 0

/-- Recovery on the two logical basis columns determines the full rectangular operator. -/
theorem matrix_mul_input (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    recoveredOperator j q U * inputEmbedding = outputEmbedding j q U := by
  ext x b
  change (recoveredOperator j q U).mulVec (ket (inputBasis b)) x = _
  cases b
  · have h := congrFun (correct j q U 1 0) x
    cases hx : x 0 <;> simpa [logicalInput, logicalOutput, outputEmbedding, hx] using h
  · have h := congrFun (correct j q U 0 1) x
    cases hx : x 0 <;> simpa [logicalInput, logicalOutput, outputEmbedding, hx] using h

/-- The full recovered channel factors through the original logical matrix and the syndrome. -/
theorem channel_correct (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix Bool Bool ℂ) :
    MatrixMap.conj (recoveredOperator j q U) (MatrixMap.conj inputEmbedding ρ) =
      MatrixMap.conj (outputEmbedding j q U) ρ := by
  change ((MatrixMap.conj (recoveredOperator j q U)).comp
    (MatrixMap.conj inputEmbedding)) ρ = _
  rw [MatrixMap.conj_comp, matrix_mul_input]

/-- Partial trace of the actual eight physical ancillary coordinates. -/
noncomputable def logicalReduction (ρ : Matrix (Register 9) (Register 9) ℂ) :
    Matrix Bool Bool ℂ := fun b c => ∑ a : Register 8, ρ (Fin.cons b a) (Fin.cons c a)

theorem outputEmbedding_conj_apply (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix Bool Bool ℂ) (b c : Bool) (a d : Register 8) :
    MatrixMap.conj (outputEmbedding j q U) ρ (Fin.cons b a) (Fin.cons c d) =
      ρ b c * syndrome j q U a * star (syndrome j q U d) := by
  cases b <;> cases c <;>
    simp [MatrixMap.conj, Matrix.mul_apply, outputEmbedding, Matrix.conjTranspose_apply, mul_comm]

/-- Discarding the normalized syndrome restores every entry of the original logical matrix. -/
theorem logicalReduction_output (j q : Fin 3) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix Bool Bool ℂ) :
    logicalReduction (MatrixMap.conj (outputEmbedding j q U.val) ρ) = ρ := by
  ext b c
  simp only [logicalReduction, outputEmbedding_conj_apply, mul_assoc,
    Complex.star_def, Complex.mul_conj]
  rw [← Finset.mul_sum]
  have h : (∑ a : Register 8, (Complex.normSq (syndrome j q U.val a) : ℂ)) = 1 := by
    exact_mod_cast syndrome_normalized j q U
  rw [h, mul_one]

/-- Shor's physical error sandwich recovers every mixed logical state after ancilla partial trace. -/
theorem logical_channel_correct (j q : Fin 3) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix Bool Bool ℂ) :
    logicalReduction (MatrixMap.conj (recoveredOperator j q U.val)
      (MatrixMap.conj inputEmbedding ρ)) = ρ := by
  rw [channel_correct, logicalReduction_output]

/-- The selected physical measurement branch agrees with the diagonal of the partial trace. -/
theorem logicalReduction_branch_trace (σ : Matrix (Register 9) (Register 9) ℂ) (b : Bool) :
    (Measurement.branch (0 : Fin 9) b σ).trace = logicalReduction σ b b := by
  rw [Measurement.branch_trace, ← (Register.splitSucc 8).symm.sum_comp]
  have hc (d : Bool) (s : Register 8) : (fun i => Fin.cases d s i) = Fin.cons d s := by
    ext i; refine Fin.cases ?_ (fun r => ?_) i <;> rfl
  cases b <;> simp [Register.splitSucc, logicalReduction, Fintype.sum_prod_type, hc]

/-- The physical logical-wire measurement has its original Born weight after arbitrary local unitary error. -/
theorem recovered_branch_trace (j q : Fin 3) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix Bool Bool ℂ) (b : Bool) :
    (Measurement.branch (0 : Fin 9) b (MatrixMap.conj (recoveredOperator j q U.val)
      (MatrixMap.conj inputEmbedding ρ))).trace = ρ b b := by
  rw [logicalReduction_branch_trace, logical_channel_correct]

end SQIR.Examples.NineQubitCode.UnitaryError
