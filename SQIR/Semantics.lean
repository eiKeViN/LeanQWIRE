/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Register
public import ForMathlib.LinearAlgebra.Matrix.LocalUnitary
public import ForPhyslib.QuantumInfo.Channels.MatrixMap
public import QuantumInfo.States.Pure.Qubit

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
  | .cx c t hct => Matrix.unitaryPerm (Register.cnot c t hct)

/-- Every primitive in this initial gate set is an exact involution. -/
theorem Gate.matrix_mul_self {n} (g : Gate n) : g.matrix * g.matrix = 1 := by
  cases g with
  | h q => simp only [matrix, ← Matrix.unitaryAt_mul, ← qubitUnitary_mul,
      Qubit.H_sq, qubitUnitary_one, Matrix.unitaryAt_one]
  | x q => simp only [matrix, ← Matrix.unitaryAt_mul, ← qubitUnitary_mul,
      Qubit.X_sq, qubitUnitary_one, Matrix.unitaryAt_one]
  | z q => simp only [matrix, ← Matrix.unitaryAt_mul, ← qubitUnitary_mul,
      Qubit.Z_sq, qubitUnitary_one, Matrix.unitaryAt_one]
  | cx c t hct => simp only [matrix, ← Matrix.unitaryPerm_mul,
      Register.cnot_self, Matrix.unitaryPerm_one]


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
  · exact local_cnot_commute _ _ _ _ (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support])) _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact Matrix.unitaryAt_commute (hn (by simp [support]) (by simp [support])) _ _
  · exact local_cnot_commute _ _ _ _ (hn (by simp [support]) (by simp [support]))
        (hn (by simp [support]) (by simp [support])) _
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

/-- Syntactic reversal, since every primitive is self-adjoint. -/
def Circuit.dagger {n} (c : Circuit n) : Circuit n := c.reverse

@[simp] theorem Circuit.dagger_dagger {n} (c : Circuit n) : c.dagger.dagger = c := by
  exact List.reverse_reverse c

theorem Circuit.matrix_dagger {n} (c : Circuit n) : c.dagger.matrix = c.matrix⁻¹ := by
  induction c with
  | nil => simp [dagger]
  | cons g gs ih =>
    have hg : g.matrix⁻¹ = g.matrix := inv_eq_of_mul_eq_one_left g.matrix_mul_self
    simp only [dagger, List.reverse_cons, matrix_append, matrix_cons, matrix_nil, one_mul,
      mul_inv_rev, hg]
    rw [← ih]
    rfl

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
