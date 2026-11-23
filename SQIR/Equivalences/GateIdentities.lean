/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.ProgramGates
public import SQIR.UnitaryOps.Relabel
public import SQIR.Equivalences.HadamardDuality

/-! # Exact H/Z, CNOT-control and SWAP identities
-/

@[expose] public section
namespace SQIR.CoreEquivalences

/-- H followed by Z is X followed by H, with exact scalar phase. -/
theorem h_z {n : Nat} (q : Fin n) :
    Circuit.matrix [.h q, .z q] = Circuit.matrix [.x q, .h q] := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Gate.matrix,
    ← Matrix.unitaryAt_mul, ← qubitUnitary_mul, Qubit.H_mul_X_eq_Z_mul_H]

/-- Commuting X through a CNOT control introduces X on the target. -/
theorem x_cnot_control {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.x c, .cx c t hct] =
      Circuit.matrix [.cx c t hct, .x c, .x t] := by
  apply Subtype.ext
  have hm (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
      ((Gate.cx c t hct).matrix.val * ((Gate.x c).matrix.val * M)) a b =
        ((Gate.x t).matrix.val * ((Gate.x c).matrix.val *
          ((Gate.cx c t hct).matrix.val * M))) a b := by
    simp only [Gate.matrix, x_mul_apply, Matrix.unitaryPerm_mul_apply]
    apply congrArg (fun z => M z b)
    funext q
    by_cases hqc : q = c
    · subst q
      simp [Register.cnot, Function.update_apply, hct]
    · by_cases hqt : q = t
      · subst q
        cases hc : a c <;> cases ht : a t <;>
          simp [Register.cnot, hct, hct.symm, hc, ht]
      · simp [Register.cnot, Function.update_apply, hqc, hqt]
  ext a b
  simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, Matrix.mul_one] using hm 1 a b

/-- Swapping the two operand labels denotes the same swap network. -/
theorem swap_symmetric {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    (UnitaryProgram.SWAP a b hab).matrix = (UnitaryProgram.SWAP b a hab.symm).matrix := by
  rw [UnitaryProgram.SWAP_matrix, UnitaryProgram.SWAP_matrix, Equiv.swap_comm]

/-- A swap routes a CNOT's control from one coordinate to the other. -/
theorem swap_extends_cnot {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ((UnitaryProgram.SWAP a b hab).seq
      ((UnitaryProgram.cnot b c hbc).seq (UnitaryProgram.SWAP a b hab))).matrix =
        (UnitaryProgram.cnot a c hac).matrix := by
  change (UnitaryProgram.SWAP a b hab).matrix *
    Matrix.unitaryPerm (Register.cnot b c hbc) * (UnitaryProgram.SWAP a b hab).matrix =
      Matrix.unitaryPerm (Register.cnot a c hac)
  rw [UnitaryProgram.SWAP_matrix]
  simp only [← Matrix.unitaryPerm_mul]
  congr 1
  apply Equiv.ext
  intro x
  funext q
  by_cases hqa : q = a
  · subst q
    simp [Register.relabel, Register.cnot, hbc, hac]
  · by_cases hqb : q = b
    · subst q
      simp [Register.relabel, Register.cnot, hbc, hac]
    · by_cases hqc : q = c
      · subst q
        simp [Register.relabel, Register.cnot, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp [Register.relabel, Register.cnot, Equiv.swap_apply_of_ne_of_ne hqa hqb, hqc]


end SQIR.CoreEquivalences
