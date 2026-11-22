/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Measurement
public import SQIR.ProgramGates
public import SQIR.Relabel
public import SQIR.PhaseEquivalence
public import SQIR.HadamardDuality
public import SQIR.ProgramControlAt

/-! # Remaining structural and projector equations from the SQIR core

These equalities connect gate permutations, full real-angle phase shifts and computational
projectors on arbitrary registers. Matrix rows and columns retain every spectator coordinate.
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

/-- Source Rz is a full-register diagonal phase, for arbitrary real angles. -/
theorem phase_matrix_diagonal {n : Nat} (q : Fin n) (θ : ℝ) :
    (UnitaryProgram.Rz q θ).matrix.val =
      Matrix.diagonal (fun x : Register n => if x q then
        Complex.exp ((θ : ℂ) * Complex.I) else 1) := by
  simp only [UnitaryProgram.Rz, UnitaryProgram.U1, UnitaryProgram.matrix,
    Qubit.U3_phase]
  apply Matrix.unitaryAt_diagonal q (qubitUnitary (Qubit.phase θ))
    (fun b : Bool => if b then Complex.exp ((θ : ℂ) * Complex.I) else 1)
  ext a b
  cases a <;> cases b <;> simp [qubitUnitary, Qubit.phase, finTwoEquiv]

/-- Every computational projector commutes with every real-angle diagonal phase. -/
theorem projector_phase_commute {n : Nat} (q r : Fin n) (b : Bool) (θ : ℝ) :
    Commute (Measurement.projector q b) (UnitaryProgram.Rz r θ).matrix.val := by
  rw [phase_matrix_diagonal]
  exact Matrix.commute_diagonal _ _

/-- A phase is scalar on either selected computational outcome. -/
theorem phase_projector {n : Nat} (q : Fin n) (b : Bool) (θ : ℝ) :
    (UnitaryProgram.Rz q θ).matrix.val * Measurement.projector q b =
      (if b then Complex.exp ((θ : ℂ) * Complex.I) else 1) • Measurement.projector q b := by
  rw [phase_matrix_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst y
    cases b <;> cases hx : x q <;>
      simp [Measurement.projector, Matrix.smul_apply, hx]
  · simp [Measurement.projector, Matrix.smul_apply, hxy]

/-- A projector commutes with CNOT whenever it does not inspect the target. -/
theorem projector_cnot_commute {n : Nat} (q c t : Fin n) (b : Bool)
    (hct : c ≠ t) (hqt : q ≠ t) :
    Commute (Measurement.projector q b) (Gate.cx c t hct).matrix.val := by
  ext x y
  by_cases he : (Register.cnot c t hct).symm x = y
  · subst y
    simp [Measurement.projector, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Gate.matrix, Matrix.unitaryPerm_apply, Register.cnot, hqt]
  · simp [Measurement.projector, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Gate.matrix, Matrix.unitaryPerm_apply, he]

/-- CNOT transports the pair of selected computational outcomes by target XOR control. -/
theorem projector_cnot_target {n : Nat} (c t : Fin n) (bc bt : Bool) (hct : c ≠ t) :
    Measurement.projector t (bt ^^ bc) * Measurement.projector c bc *
        (Gate.cx c t hct).matrix.val =
      Measurement.projector c bc * (Gate.cx c t hct).matrix.val *
        Measurement.projector t bt := by
  ext x y
  by_cases he : (Register.cnot c t hct).symm x = y
  · subst y
    cases bc <;> cases bt <;> cases hc : x c <;> cases ht : x t <;>
      simp [Measurement.projector, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Gate.matrix, Matrix.unitaryPerm_apply, Register.cnot, hc, ht]
  · simp [Measurement.projector, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Gate.matrix, Matrix.unitaryPerm_apply, he]

/-- An unused wire's computational projector commutes with the complete native body. -/
theorem fresh_projector_commute {n : Nat} (q : Fin n) (b : Bool)
    (c : NativeCircuit n) (hq : c.Fresh q) :
    Commute (Measurement.projector q b) c.matrix.val := by
  ext x y
  simp only [Measurement.projector, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hxy : x q = y q
  · simp [hxy, mul_comm]
  · rw [NativeCircuit.fresh_matrix_zero c q hq x y hxy]
    simp

/-- The same projector law holds for every structured program through its actual native lowering. -/
theorem program_fresh_projector_commute {n : Nat} (q : Fin n) (b : Bool)
    (p : UnitaryProgram n) (hq : p.Fresh q) :
    Commute (Measurement.projector q b) p.matrix.val := by
  simpa only [UnitaryProgram.lower_correct] using fresh_projector_commute q b p.lower hq

/-- Pauli X transports a selected classical outcome to its Boolean complement. -/
theorem projector_x {n : Nat} (q : Fin n) (b : Bool) :
    Measurement.projector q b * (Gate.x q).matrix.val =
      (Gate.x q).matrix.val * Measurement.projector q (!b) := by
  change Measurement.projector q b * (Measurement.flip q).val =
    (Measurement.flip q).val * Measurement.projector q (!b)
  rw [Measurement.flip_matrix]
  ext x y
  by_cases he : (Measurement.flipPerm q).symm x = y
  · subst y
    cases b <;> cases hx : x q <;>
      simp [Measurement.projector, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.unitaryPerm_apply, Measurement.flipPerm, hx]
  · simp [Measurement.projector, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.unitaryPerm_apply, he]

/-- Projecting an enabled native control gives exactly the selected body block. -/
theorem control_projector_true {n : Nat} (q : Fin n) (c : NativeCircuit n)
    (hq : c.Fresh q) :
    Measurement.projector q true * (c.controlAt q hq).matrix.val =
      c.matrix.val * Measurement.projector q true := by
  rw [← (fresh_projector_commute q true c hq).eq]
  ext x y
  simp only [Measurement.projector, Matrix.diagonal_mul, NativeCircuit.controlAt_matrix_apply]
  cases x q <;> simp

/-- The disabled native control acts as identity on its selected block. -/
theorem control_projector_false {n : Nat} (q : Fin n) (c : NativeCircuit n)
    (hq : c.Fresh q) :
    Measurement.projector q false * (c.controlAt q hq).matrix.val =
      Measurement.projector q false := by
  ext x y
  simp only [Measurement.projector, Matrix.diagonal_mul, NativeCircuit.controlAt_matrix_apply]
  cases hx : x q <;> simp [hx, Matrix.diagonal_apply, Matrix.one_apply]

end SQIR.CoreEquivalences
