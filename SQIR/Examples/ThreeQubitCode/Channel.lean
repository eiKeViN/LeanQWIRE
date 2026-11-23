/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.ThreeQubitCode.PhaseFlip
public import SQIR.UnitarySem.Native

/-! # Repetition-code recovery on arbitrary logical density matrices

The rectangular operators prepare the four zero ancillas and retain the exact
output syndrome. The channel equations apply to every complex matrix, including
off-diagonal coherences; positivity and normalization are unnecessary.
-/

@[expose] public section
namespace SQIR.Examples.ThreeQubitCode

/-- Initialize all four ancillas beside an arbitrary logical input. -/
def inputEmbedding : Matrix (Register 5) Bool ℂ := fun x b => ket (inputBasis b) x

/-- Restore the logical state, clear the encoding ancillas, and retain the syndrome. -/
def outputEmbedding (e : Error) : Matrix (Register 5) Bool ℂ :=
  fun x b => ket (outputBasis e b) x

theorem BitFlip.matrix_mul_input (e : Error) :
    (BitFlip.circuit e).matrix.val * inputEmbedding = outputEmbedding e := by
  ext x b
  exact congrFun (BitFlip.correct_basis e b) x

/-- The actual recovery channel preserves the complete logical matrix and emits only
the fixed error-dependent syndrome in the ancillas. -/
theorem BitFlip.channel_correct (e : Error) (ρ : Matrix Bool Bool ℂ) :
    (BitFlip.circuit e).channel (MatrixMap.conj inputEmbedding ρ) =
      MatrixMap.conj (outputEmbedding e) ρ := by
  change ((MatrixMap.conj (BitFlip.circuit e).matrix.val).comp
    (MatrixMap.conj inputEmbedding)) ρ = _
  rw [MatrixMap.conj_comp, BitFlip.matrix_mul_input]

/-- The two cleaned encoding ancillas and the two retained syndrome bits. -/
def outputAncillas (e : Error) : Register 4 :=
  ![false, false, (syndrome e).1, (syndrome e).2]

/-- Trace out exactly the four ancillas, retaining logical off-diagonal entries. -/
noncomputable def logicalReduction (ρ : Matrix (Register 5) (Register 5) ℂ) :
    Matrix Bool Bool ℂ := fun b c => ∑ a : Register 4, ρ (Fin.cons b a) (Fin.cons c a)

theorem outputEmbedding_conj_apply (e : Error) (ρ : Matrix Bool Bool ℂ)
    (b c : Bool) (a : Register 4) :
    MatrixMap.conj (outputEmbedding e) ρ (Fin.cons b a) (Fin.cons c a) =
      if a = outputAncillas e then ρ b c else 0 := by
  have h (d : Bool) : outputBasis e d = Fin.cons d (outputAncillas e) := rfl
  by_cases ha : a = outputAncillas e
  · subst a
    cases b <;> cases c <;>
      simp [MatrixMap.conj, Matrix.mul_apply, outputEmbedding,
        ket, Pi.single_apply, h, Fin.cons_inj, Matrix.conjTranspose_apply]
  · cases b <;> cases c <;>
      simp [MatrixMap.conj, Matrix.mul_apply, outputEmbedding,
        ket, h, Fin.cons_inj, Matrix.conjTranspose_apply, ha]

/-- Discarding the syndrome really restores the original logical density matrix. -/
theorem logicalReduction_output (e : Error) (ρ : Matrix Bool Bool ℂ) :
    logicalReduction (MatrixMap.conj (outputEmbedding e) ρ) = ρ := by
  ext b c
  simp [logicalReduction, outputEmbedding_conj_apply]

/-- Exact recovery on every mixed logical input, after genuine ancilla partial trace. -/
theorem BitFlip.logical_channel_correct (e : Error) (ρ : Matrix Bool Bool ℂ) :
    logicalReduction ((BitFlip.circuit e).channel (MatrixMap.conj inputEmbedding ρ)) = ρ := by
  rw [BitFlip.channel_correct, logicalReduction_output]

theorem PhaseFlip.channel_correct (e : Error) (ρ : Matrix Bool Bool ℂ) :
    (PhaseFlip.circuit e).channel (MatrixMap.conj inputEmbedding ρ) =
      MatrixMap.conj (outputEmbedding e) ρ := by
  simpa only [Circuit.channel, PhaseFlip.circuit_matrix] using BitFlip.channel_correct e ρ

theorem PhaseFlip.logical_channel_correct (e : Error) (ρ : Matrix Bool Bool ℂ) :
    logicalReduction ((PhaseFlip.circuit e).channel (MatrixMap.conj inputEmbedding ρ)) = ρ := by
  rw [PhaseFlip.channel_correct, logicalReduction_output]

/-- Recovery holds for the actual emitted one-qubit U3/CNOT instructions. -/
theorem BitFlip.native_correct (e : Error) (α β : ℂ) :
    (BitFlip.circuit e).toNative.matrix.val.mulVec
      (α • ket (inputBasis false) + β • ket (inputBasis true)) =
        α • ket (outputBasis e false) + β • ket (outputBasis e true) := by
  rw [Circuit.matrix_toNative]
  exact BitFlip.correct e α β

theorem PhaseFlip.native_correct (e : Error) (α β : ℂ) :
    (PhaseFlip.circuit e).toNative.matrix.val.mulVec
      (α • ket (inputBasis false) + β • ket (inputBasis true)) =
        α • ket (outputBasis e false) + β • ket (outputBasis e true) := by
  rw [Circuit.matrix_toNative]
  exact PhaseFlip.correct e α β

end SQIR.Examples.ThreeQubitCode
