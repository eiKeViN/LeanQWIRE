/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.States.Pure.Rotations
public import ForMathlib.LinearAlgebra.Matrix.UnitaryTransport

/-! # Native controlled-U3 decomposition

The six factors are the exact source SQIR CU instruction sequence. Its leading control-phase
factor is retained, so the result is equality of unitary matrices rather than equality up to phase.
-/

@[expose] public section
namespace Qubit

private theorem control_blocks (U : Matrix.unitaryGroup Qubit ℂ) :
    (booleanControllize U).val = Matrix.boolBlocks 1 U.val := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [Matrix.boolBlocks]

private theorem target_blocks (U : Matrix.unitaryGroup Qubit ℂ) :
    (Matrix.unitaryTensor (1 : Matrix.unitaryGroup Bool ℂ) U).val =
      Matrix.boolBlocks U.val U.val := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [Matrix.boolBlocks]

private theorem phase_control_blocks (γ : ℝ) :
    (Matrix.unitaryTensor (Matrix.unitaryTransport finTwoEquiv.symm (phase γ))
      (1 : Matrix.unitaryGroup Qubit ℂ)).val =
      Matrix.boolBlocks 1 (globalPhase γ).val := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [Matrix.boolBlocks, phase, finTwoEquiv, globalPhase_val]

/-- Six native one-qubit/CNOT factors, in reverse execution order. -/
noncomputable def nativeCU (θ φ lam : ℝ) : Matrix.unitaryGroup (Bool × Qubit) ℂ :=
  Matrix.unitaryTensor 1 (U3 (θ / 2) φ 0) *
    booleanControllize X *
    Matrix.unitaryTensor 1 (U3 (-θ / 2) 0 (-(φ + lam) / 2)) *
    booleanControllize X *
    Matrix.unitaryTensor 1 (phase ((lam - φ) / 2)) *
    Matrix.unitaryTensor (Matrix.unitaryTransport finTwoEquiv.symm (phase ((lam + φ) / 2))) 1

/-- Native CU implements the exact coherent control of an arbitrary source U3 gate. -/
theorem nativeCU_correct (θ φ lam : ℝ) : nativeCU θ φ lam = booleanControllize (U3 θ φ lam) := by
  have hfalse := congrArg Subtype.val (CU_false θ φ lam)
  have htrue :
      U3 (θ / 2) φ 0 * X * U3 (-θ / 2) 0 (-(φ + lam) / 2) * X *
        phase ((lam - φ) / 2) * globalPhase ((lam + φ) / 2) = U3 θ φ lam := by
    rw [← (globalPhase_commute ((lam + φ) / 2)
      (U3 (θ / 2) φ 0 * X * U3 (-θ / 2) 0 (-(φ + lam) / 2) * X *
        phase ((lam - φ) / 2))).eq]
    exact CU_true θ φ lam
  apply Subtype.ext
  simp only [nativeCU, Matrix.UnitaryGroup.mul_val, target_blocks, control_blocks,
    phase_control_blocks, Matrix.boolBlocks_mul, Matrix.mul_one]
  simp only [Matrix.UnitaryGroup.mul_val] at hfalse
  have ht := congrArg Subtype.val htrue
  simp only [Matrix.UnitaryGroup.mul_val] at ht
  rw [hfalse, ht]
  rfl

end Qubit
