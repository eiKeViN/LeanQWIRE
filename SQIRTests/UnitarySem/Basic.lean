/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Basic

/-! # Independent checks of register action, coherence and execution order

The expected register assignments are written explicitly, rather than obtained by evaluating
the circuit interpreter a second time. In particular, the channel check uses a genuinely
off-diagonal matrix unit, so a dephasing implementation would fail it.
-/

@[expose] public section

namespace SQIRTests

open SQIR

/-- Three labelled positions, with coordinate zero as the first argument. -/
def bits (a b c : Bool) : Register 3 :=
  fun q => if q = 0 then a else if q = 1 then b else c

private theorem bits_cnot (a b c : Bool) :
    Register.cnot (0 : Fin 3) 2 (by decide) (bits a b c) = bits a b (c ^^ a) := by
  funext q
  fin_cases q <;> simp [Register.cnot, bits]

/-- A nonadjacent CNOT preserves the middle position and updates its target. -/
theorem nonadjacent_cnot_basis :
    Register.cnot (0 : Fin 3) 2 (by decide) (bits true false false) =
      bits true false true := bits_cnot true false false

/-- CNOT's exact matrix forwards the expected input basis vector to the expected output. -/
theorem nonadjacent_cnot_amplitude :
    (Circuit.matrix ([.cx 0 2 (by decide)] : Circuit 3)).val
      (bits true false true) (bits true false false) = 1 := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Gate.matrix,
    Matrix.unitaryPerm_apply]
  have h : (Register.cnot (0 : Fin 3) 2 (by decide)).symm (bits true false true) =
      bits true false false := by
    exact (Equiv.symm_apply_eq _).2 nonadjacent_cnot_basis.symm
  simp [h]

/-- Conjugation by a CNOT transports both indices of every input matrix. -/
theorem cnot_channel_apply {n : Nat} (control target : Fin n) (hct : control ≠ target)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    Circuit.channel ([.cx control target hct] : Circuit n) ρ a b =
      ρ ((Register.cnot control target hct).symm a)
        ((Register.cnot control target hct).symm b) := by
  have h : Circuit.channel ([.cx control target hct] : Circuit n) =
      MatrixMap.submatrix ℂ (Register.cnot control target hct).symm := by
    ext1 σ
    simp [Circuit.channel, Circuit.matrix, Gate.matrix, Matrix.unitaryPerm,
      MatrixMap.conj, MatrixMap.submatrix, σ.submatrix_eq_mul_mul]
  rw [h]
  rfl

/-- A purely imaginary off-diagonal entry survives and moves to the correct two indices. -/
theorem cnot_preserves_coherence :
    Circuit.channel ([.cx 0 2 (by decide)] : Circuit 3)
      (Matrix.single (bits true false false) (bits false true false) Complex.I)
      (bits true false true) (bits false true false) = Complex.I := by
  rw [cnot_channel_apply]
  have ha : (Register.cnot (0 : Fin 3) 2 (by decide)).symm (bits true false true) =
      bits true false false := by
    exact (Equiv.symm_apply_eq _).2 nonadjacent_cnot_basis.symm
  have hb : (Register.cnot (0 : Fin 3) 2 (by decide)).symm (bits false true false) =
      bits false true false := by
    apply (Equiv.symm_apply_eq _).2
    exact (bits_cnot false true false).symm
  simp [ha, hb]

/-- The single-qubit embedding preserves Hadamard's normalization and negative entry. -/
theorem hadamard_negative_amplitude :
    (Circuit.matrix ([.h 0] : Circuit 1)).val (fun _ => true) (fun _ => true) =
      -(Real.sqrt (1 / 2) : ℂ) := by
  simp [Circuit.matrix, Gate.matrix, Matrix.unitaryAt_apply, qubitUnitary, Qubit.H,
    finTwoEquiv]

private theorem empty_rest :
    (fun _ : {j : Fin 1 // j ≠ 0} => true) = fun _ => false := by
  funext ⟨j, hj⟩
  fin_cases j
  exact (hj rfl).elim

/-- Execution order matters: X followed by Z carries the negative amplitude. -/
theorem x_then_z_amplitude :
    (Circuit.matrix ([.x 0, .z 0] : Circuit 1)).val
      (fun _ => true) (fun _ => false) = -1 := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Gate.matrix,
    ← Matrix.unitaryAt_mul, ← qubitUnitary_mul]
  simp [Matrix.unitaryAt_apply, qubitUnitary, Qubit.X, Qubit.Z, finTwoEquiv, empty_rest]

/-- Reversing the execution order changes the global phase retained by matrix semantics. -/
theorem z_then_x_amplitude :
    (Circuit.matrix ([.z 0, .x 0] : Circuit 1)).val
      (fun _ => true) (fun _ => false) = 1 := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Gate.matrix,
    ← Matrix.unitaryAt_mul, ← qubitUnitary_mul]
  simp [Matrix.unitaryAt_apply, qubitUnitary, Qubit.X, Qubit.Z, finTwoEquiv, empty_rest]

theorem order_changes_matrix :
    Circuit.matrix ([.x 0, .z 0] : Circuit 1) ≠ Circuit.matrix ([.z 0, .x 0] : Circuit 1) := by
  intro h
  have he := congrArg (fun U : Matrix.unitaryGroup (Register 1) ℂ =>
    U.val (fun _ => true) (fun _ => false)) h
  rw [x_then_z_amplitude, z_then_x_amplitude] at he
  norm_num at he

end SQIRTests
