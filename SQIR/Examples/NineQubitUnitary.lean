/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.NineQubitLocalErrors
public import SQIR.NondeterministicSemantics
public import ForPhyslib.QuantumInfo.States.Pure.PauliExpansion
public import ForMathlib.LinearAlgebra.Matrix.LocalOperator

/-! # Arbitrary single-qubit unitary errors in Shor's code

The Pauli decomposition is lifted through actual local error insertion and the
proved nine-qubit encoder/decoder. The residual syndrome is independent of the
logical amplitudes and normalized for every unitary error.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace SQIR.Examples.NineQubitCode.UnitaryError

/-- I, X, Z, and XZ, retaining the exact source execution order for combined errors. -/
def pauliError (j q : Fin 3) : Fin 4 → Error
  | 0 => noError
  | 1 => oneBitError j q
  | 2 => onePhaseError j q
  | _ => onePhaseBitError j q

noncomputable def coefficient (U : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ
  | 0 => Qubit.pauliI U
  | 1 => Qubit.pauliX U
  | 2 => Qubit.pauliZ U
  | _ => Qubit.pauliXZ U

/-- Linear insertion of a single-qubit matrix at a real physical code coordinate. -/
noncomputable def localOperator (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Register 9) (Register 9) ℂ :=
  Matrix.operatorAt (physical j q) (U.submatrix finTwoEquiv.symm finTwoEquiv.symm)

private theorem local_expansion (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    localOperator j q U =
      Qubit.pauliI U • 1 + Qubit.pauliX U • (Gate.x (physical j q)).matrix.val +
      Qubit.pauliZ U • (Gate.z (physical j q)).matrix.val +
      Qubit.pauliXZ U • ((Gate.x (physical j q)).matrix.val * (Gate.z (physical j q)).matrix.val) := by
  conv_lhs => rw [Qubit.pauli_expansion U]
  simp only [localOperator, Matrix.submatrix_add, Matrix.submatrix_smul,
    Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    Matrix.submatrix_one_equiv, Matrix.operatorAt_one]
  congr 1
  rw [← Matrix.submatrix_mul_equiv _ _ finTwoEquiv.symm finTwoEquiv.symm finTwoEquiv.symm,
    Matrix.operatorAt_mul]
  rfl

/-- Actual error sandwich through the existing encoder and decoder. No opaque operator
is added to the circuit syntax; arbitrary U is the source's physical error model. -/
noncomputable def recoveredOperator (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Register 9) (Register 9) ℂ :=
  decode.matrix.val * localOperator j q U * encode.matrix.val

private theorem recovered_expansion (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    recoveredOperator j q U =
      ∑ p : Fin 4, coefficient U p • (circuit (pauliError j q p)).matrix.val := by
  simp only [recoveredOperator, local_expansion, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  norm_num [Fin.sum_univ_succ, coefficient, pauliError, circuit,
    UnitaryProgram.matrix, noError_matrix, oneBitError_matrix, onePhaseError_matrix,
    onePhaseBitError_matrix, Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, add_assoc]

/-- Eight output syndrome wires for each of the four exact Pauli components. -/
def syndromeBasis (j q : Fin 3) (p : Fin 4) : Register 8 :=
  fun r => outputBasis (pauliError j q p) false r.succ

private theorem outputBasis_cons (e : Error) (b : Bool) :
    outputBasis e b = Fin.cons b (fun r => outputBasis e false r.succ) := by
  ext r
  fin_cases r <;> rfl

/-- The four syndrome labels at a fixed error location are distinct. -/
theorem syndromeBasis_injective (j q : Fin 3) : Function.Injective (syndromeBasis j q) := by
  fin_cases j <;> fin_cases q <;> decide

/-- Coherent syndrome amplitudes carry the error coefficients rather than the logical state. -/
noncomputable def syndrome (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) : Register 8 → ℂ :=
  ∑ p : Fin 4, coefficient U p • Pi.single (syndromeBasis j q p) 1

/-- Logical input with all eight ancillas initialized to zero. -/
def logicalInput (α β : ℂ) : StateVector 9 :=
  α • ket (inputBasis false) + β • ket (inputBasis true)

/-- Independent tensor-product specification after recovery. -/
noncomputable def logicalOutput (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (α β : ℂ) : StateVector 9 :=
  fun x => (if x 0 then β else α) * syndrome j q U (fun r => x r.succ)

/-- Arbitrary single-qubit linear errors factor from the recovered logical state. -/
theorem correct (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) :
    (recoveredOperator j q U).mulVec (logicalInput α β) = logicalOutput j q U α β := by
  rw [recovered_expansion]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, logicalInput, NineQubitCode.correct]
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, logicalOutput,
    syndrome, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [outputBasis_cons (pauliError j q p) false, outputBasis_cons (pauliError j q p) true]
  have hx : x = Fin.cons (x 0) (fun r => x r.succ) := by ext r; refine Fin.cases ?_ (fun _ => ?_) r <;> rfl
  rw [hx]
  cases h : x 0 <;>
    simp [ket, Pi.single_apply, Fin.cons_inj, eq_comm]
  all_goals change (if syndromeBasis j q p = (fun r => x r.succ) then _ else 0) =
    (if (fun r => x r.succ) = syndromeBasis j q p then _ else 0)
  all_goals simp only [eq_comm, mul_comm]

private theorem syndrome_apply (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (p : Fin 4) : syndrome j q U (syndromeBasis j q p) = coefficient U p := by
  simp [syndrome, Pi.single_apply, (syndromeBasis_injective j q).eq_iff]

private theorem syndrome_norm_point (j q : Fin 3) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Register 8) : Complex.normSq (syndrome j q U s) =
      ∑ p : Fin 4, if s = syndromeBasis j q p then Complex.normSq (coefficient U p) else 0 := by
  by_cases hs : ∃ p, s = syndromeBasis j q p
  · obtain ⟨p,rfl⟩ := hs
    simp [syndrome_apply, (syndromeBasis_injective j q).eq_iff]
  · have hn (p : Fin 4) : s ≠ syndromeBasis j q p := by intro h; exact hs ⟨p,h⟩
    simp [syndrome, hn]

/-- The output syndrome is normalized for every unitary physical error. -/
theorem syndrome_normalized (j q : Fin 3) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∑ s : Register 8, Complex.normSq (syndrome j q U.val s) = 1 := by
  simp_rw [syndrome_norm_point]
  rw [Finset.sum_comm]
  simpa [Fin.sum_univ_succ, coefficient, add_assoc] using Qubit.pauli_normSq_unitary U

/-- Born weight of either restored logical basis outcome, after summing every syndrome. -/
theorem born_weight (j q : Fin 3) (U : Matrix.unitaryGroup (Fin 2) ℂ) (α β : ℂ) (b : Bool) :
    (∑ s : Register 8, Complex.normSq
      ((recoveredOperator j q U.val).mulVec (logicalInput α β) (Fin.cons b s))) =
        Complex.normSq (if b then β else α) := by
  rw [correct]
  simp only [logicalOutput, Fin.cons_zero, Fin.cons_succ, Complex.normSq_mul]
  rw [← Finset.mul_sum, syndrome_normalized, mul_one]

/-- An actual source U3 error between the existing encoder and decoder. -/
noncomputable def nativeCircuit (j q : Fin 3) (θ φ lam : ℝ) : UnitaryProgram 9 :=
  .seq encode (.seq (.single (physical j q) θ φ lam) decode)

private theorem native_matrix (j q : Fin 3) (θ φ lam : ℝ) :
    (nativeCircuit j q θ φ lam).matrix.val = recoveredOperator j q (Qubit.U3 θ φ lam).val := by
  simp only [nativeCircuit, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val,
    recoveredOperator, localOperator]
  change _ = decode.matrix.val *
    (Matrix.unitaryAt (physical j q) (qubitUnitary (Qubit.U3 θ φ lam))).val * encode.matrix.val
  rw [Matrix.mul_assoc]

/-- The general theorem reaches the actual emitted encoder/U3-error/decoder list. -/
theorem native_correct (j q : Fin 3) (θ φ lam : ℝ) (α β : ℂ) :
    (nativeCircuit j q θ φ lam).lower.matrix.val.mulVec (logicalInput α β) =
      logicalOutput j q (Qubit.U3 θ φ lam).val α β := by
  rw [UnitaryProgram.lower_correct, native_matrix, correct]

end SQIR.Examples.NineQubitCode.UnitaryError
