/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Register
public import ForMathlib.LinearAlgebra.Matrix.LocalUnitary
public import ForPhyslib.QuantumInfo.Channels.MatrixMap
public import ForPhyslib.QuantumInfo.States.Pure.RationalPhase

/-! # Exact matrix and density semantics of the fixed-register fragment

Every operand is intrinsically in range. Matrix equality retains global phase, and the channel
semantics acts on every matrix, including off-diagonal entries and correlated inputs.
-/

@[expose] public section
namespace SQIR

/-- Transport the existing Physlib gate convention to Boolean computational-basis labels. -/
def qubitUnitary (U : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨U.val.submatrix finTwoEquiv.symm finTwoEquiv.symm,
    Matrix.submatrix_equiv_mem_unitary.mpr U.property⟩

@[simp] theorem qubitUnitary_mul (U V : Matrix.unitaryGroup (Fin 2) ℂ) :
    qubitUnitary (U * V) = qubitUnitary U * qubitUnitary V := by
  apply Subtype.ext
  exact (Matrix.submatrix_mul_equiv U.val V.val finTwoEquiv.symm
    finTwoEquiv.symm finTwoEquiv.symm).symm

@[simp] theorem qubitUnitary_one : qubitUnitary 1 = 1 := by
  apply Subtype.ext
  exact Matrix.submatrix_one_equiv finTwoEquiv.symm

/-- Insert each named gate at its actual register positions. -/
noncomputable def Gate.matrix {n} : Gate n → Matrix.unitaryGroup (Register n) ℂ
  | .h q => Matrix.unitaryAt q (qubitUnitary Qubit.H)
  | .x q => Matrix.unitaryAt q (qubitUnitary Qubit.X)
  | .z q => Matrix.unitaryAt q (qubitUnitary Qubit.Z)
  | .phase a q => Matrix.unitaryAt q (qubitUnitary (Qubit.phaseQ a))
  | .cx c t hct => Matrix.unitaryPerm (Register.cnot c t hct)

/-- Boolean-basis transport preserves adjoints. -/
@[simp] theorem qubitUnitary_inv (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    qubitUnitary U⁻¹ = (qubitUnitary U)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← qubitUnitary_mul, inv_mul_cancel, qubitUnitary_one]

/-- Every primitive adjoint denotes the group inverse, including non-involutory phases. -/
@[simp] theorem Gate.matrix_dagger {n} (g : Gate n) : g.dagger.matrix = g.matrix⁻¹ := by
  cases g with
  | h q =>
    have hH : Qubit.H⁻¹ = Qubit.H := inv_eq_of_mul_eq_one_left Qubit.H_sq
    simp only [dagger, matrix, ← Matrix.unitaryAt_inv, ← qubitUnitary_inv, hH]
  | x q =>
    have hX : Qubit.X⁻¹ = Qubit.X := inv_eq_of_mul_eq_one_left Qubit.X_sq
    simp only [dagger, matrix, ← Matrix.unitaryAt_inv, ← qubitUnitary_inv, hX]
  | z q =>
    have hZ : Qubit.Z⁻¹ = Qubit.Z := inv_eq_of_mul_eq_one_left Qubit.Z_sq
    simp only [dagger, matrix, ← Matrix.unitaryAt_inv, ← qubitUnitary_inv, hZ]
  | phase a q =>
    simp only [dagger, matrix, Qubit.phaseQ_neg, qubitUnitary_inv, Matrix.unitaryAt_inv]
  | cx c t hct =>
    have he : (Register.cnot c t hct)⁻¹ = Register.cnot c t hct :=
      inv_eq_of_mul_eq_one_left (Register.cnot_self c t hct)
    simp only [dagger, matrix, ← Matrix.unitaryPerm_inv, he]

/-- The old involution law remains available when the gate is syntactically self-adjoint. -/
theorem Gate.matrix_mul_self {n} (g : Gate n) (h : g.dagger = g) :
    g.matrix * g.matrix = 1 := by
  have hi : g.matrix⁻¹ = g.matrix := by rw [← matrix_dagger, h]
  simpa only [hi] using inv_mul_cancel g.matrix

/-- Consecutive phases combine by exact rational addition. -/
theorem Gate.matrix_phase_add {n} (a b : ℚ) (q : Fin n) :
    (Gate.phase (a + b) q).matrix = (Gate.phase a q).matrix * (Gate.phase b q).matrix := by
  simp only [matrix, Qubit.phaseQ_add, qubitUnitary_mul, Matrix.unitaryAt_mul]

@[simp] theorem Gate.matrix_phase_zero {n} (q : Fin n) :
    (Gate.phase 0 q).matrix = 1 := by
  simp [matrix]

/-- The π phase is the existing Pauli Z, with no scalar phase quotient. -/
@[simp] theorem Gate.matrix_phase_one {n} (q : Fin n) :
    (Gate.phase 1 q).matrix = (Gate.z q).matrix := by
  simp only [matrix, Qubit.phaseQ_one_eq_Z]

/-- The named S and T gates retain Physlib's standard matrix conventions. -/
theorem Gate.matrix_S {n} (q : Fin n) :
    (Gate.S q).matrix = Matrix.unitaryAt q (qubitUnitary Qubit.S) := by
  simp only [matrix, Qubit.phaseQ_half_eq_S]

theorem Gate.matrix_T {n} (q : Fin n) :
    (Gate.T q).matrix = Matrix.unitaryAt q (qubitUnitary Qubit.T) := by
  simp only [matrix, Qubit.phaseQ_quarter_eq_T]

theorem Gate.matrix_Sdg {n} (q : Fin n) :
    (Gate.Sdg q).matrix = (Gate.S q).matrix⁻¹ := by
  simpa only [dagger_S] using matrix_dagger (Gate.S q)

theorem Gate.matrix_Tdg {n} (q : Fin n) :
    (Gate.Tdg q).matrix = (Gate.T q).matrix⁻¹ := by
  simpa only [dagger_T] using matrix_dagger (Gate.T q)

theorem Gate.matrix_S_sq {n} (q : Fin n) :
    (Gate.S q).matrix * (Gate.S q).matrix = (Gate.z q).matrix := by
  change (Gate.phase (1/2) q).matrix * (Gate.phase (1/2) q).matrix = _
  rw [← matrix_phase_add]
  norm_num

theorem Gate.matrix_T_sq {n} (q : Fin n) :
    (Gate.T q).matrix * (Gate.T q).matrix = (Gate.S q).matrix := by
  change (Gate.phase (1/4) q).matrix * (Gate.phase (1/4) q).matrix = _
  rw [← matrix_phase_add]
  norm_num [S]

/-- Reduction modulo two preserves the full complex amplitude operator. -/
theorem Gate.matrix_phase_normalize {n} (a : ℚ) (q : Fin n) :
    (Gate.phase (Qubit.normalizePhase a) q).matrix = (Gate.phase a q).matrix := by
  simp only [matrix, Qubit.phaseQ_normalize]

private theorem local_cnot_commute {n} (q c t : Fin n) (hct : c ≠ t)
    (hqc : q ≠ c) (hqt : q ≠ t) (U : Matrix.unitaryGroup Bool ℂ) :
    Commute (Matrix.unitaryAt q U) (Matrix.unitaryPerm (Register.cnot c t hct)) :=
  Matrix.unitaryAt_permutation_commute q U (Register.cnot c t hct)
    (fun x => Register.cnot_other c t q hct hqt x)
    (fun x v => Register.cnot_update c t hct q hqc hqt x v)

/-- Gates with disjoint supports commute as exact amplitude operators. -/
theorem Gate.matrix_commute {n} (g h : Gate n) (hd : Disjoint g.support h.support) :
    Commute g.matrix h.matrix := by
  have hn {q r : Fin n} (hq : q ∈ g.support) (hr : r ∈ h.support) : q ≠ r := by
    intro heq
    subst r
    exact Finset.disjoint_left.mp hd hq hr
  cases g <;> cases h
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact local_cnot_commute _ _ _ _ (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support])) _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact local_cnot_commute _ _ _ _ (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support])) _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact local_cnot_commute _ _ _ _ (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support])) _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact local_cnot_commute _ _ _ _ (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support])) _
  · exact (local_cnot_commute _ _ _ _
        (Ne.symm (hn (by simp [support]) (by simp [support])))
        (Ne.symm (hn (by simp [support]) (by simp [support]))) _).symm
  · exact (local_cnot_commute _ _ _ _
        (Ne.symm (hn (by simp [support]) (by simp [support])))
        (Ne.symm (hn (by simp [support]) (by simp [support]))) _).symm
  · exact (local_cnot_commute _ _ _ _
        (Ne.symm (hn (by simp [support]) (by simp [support])))
        (Ne.symm (hn (by simp [support]) (by simp [support]))) _).symm
  · exact (local_cnot_commute _ _ _ _
        (Ne.symm (hn (by simp [support]) (by simp [support])))
        (Ne.symm (hn (by simp [support]) (by simp [support]))) _).symm
  · change Commute (Matrix.unitaryPerm _) (Matrix.unitaryPerm _)
    unfold Commute SemiconjBy
    rw [← Matrix.unitaryPerm_mul, ← Matrix.unitaryPerm_mul]
    congr 1
    exact (Register.cnot_commute _ _ _ _ _ _
      (hn (by simp [support]) (by simp [support]))
      (hn (by simp [support]) (by simp [support]))
      (hn (by simp [support]) (by simp [support]))
      (hn (by simp [support]) (by simp [support]))).eq

/-- The gate-list order is execution order: later gates multiply on the left. -/
noncomputable def Circuit.matrix {n} : Circuit n → Matrix.unitaryGroup (Register n) ℂ
  | [] => 1
  | g :: gs => Circuit.matrix gs * g.matrix

@[simp] theorem Circuit.matrix_nil {n} : (matrix ([] : Circuit n)) = 1 := rfl
@[simp] theorem Circuit.matrix_cons {n} (g : Gate n) (gs : Circuit n) :
    matrix (g :: gs) = matrix gs * g.matrix := rfl

theorem Circuit.matrix_append {n} (cs ds : Circuit n) :
    matrix (cs ++ ds) = matrix ds * matrix cs := by
  induction cs with
  | nil => simp
  | cons g gs ih => simp only [List.cons_append, matrix_cons, ih, mul_assoc]

theorem Circuit.matrix_dagger {n} (c : Circuit n) : c.dagger.matrix = c.matrix⁻¹ := by
  induction c with
  | nil => simp
  | cons g gs ih =>
    simp only [dagger_cons, matrix_append, matrix_cons, matrix_nil, one_mul,
      Gate.matrix_dagger, ih, mul_inv_rev]

/-- Computing and uncomputing cancels as an exact amplitude operator. -/
theorem Circuit.dagger_left_inverse {n} (c : Circuit n) :
    (c ++ c.dagger).matrix = 1 := by rw [matrix_append, matrix_dagger, inv_mul_cancel]

theorem Circuit.dagger_right_inverse {n} (c : Circuit n) :
    (c.dagger ++ c).matrix = 1 := by rw [matrix_append, matrix_dagger, mul_inv_cancel]

/-- The channel of a circuit on arbitrary, unnormalized input matrices. -/
noncomputable def Circuit.channel {n} (c : Circuit n) : MatrixMap (Register n) (Register n) ℂ :=
  MatrixMap.conj c.matrix.val

theorem Circuit.channel_append {n} (cs ds : Circuit n) :
    (cs ++ ds).channel = ds.channel.comp cs.channel := by
  rw [channel, matrix_append]
  exact (MatrixMap.conj_comp cs.matrix.val ds.matrix.val).symm

theorem Circuit.channel_isCompletelyPositive {n} (c : Circuit n) :
    c.channel.IsCompletelyPositive := MatrixMap.congruence_CP c.matrix.val

theorem Circuit.channel_isTracePreserving {n} (c : Circuit n) :
    c.channel.IsTracePreserving := by
  intro ρ
  change Matrix.trace (c.matrix.val * ρ * c.matrix.val.conjTranspose) = ρ.trace
  rw [Matrix.trace_mul_cycle]
  have hU : c.matrix.val.conjTranspose * c.matrix.val = 1 := c.matrix.2.1
  rw [hU, Matrix.one_mul]

/-- The exact amplitude inverse also restores every density-matrix entry. -/
theorem Circuit.channel_dagger_inverse {n} (c : Circuit n) :
    c.dagger.channel.comp c.channel = LinearMap.id := by
  rw [← channel_append, channel, dagger_left_inverse]
  exact MatrixMap.congruence_one_eq_id

end SQIR
