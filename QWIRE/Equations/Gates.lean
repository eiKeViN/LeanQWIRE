/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Contexts.Gates.Control
public import QWIRE.Denotation.Soundness

/-! # Concrete quantum circuit equations

These equations correspond to QWIRE's `Equations.v`. They hold on arbitrary complex matrices,
including coherences, and in both assertion modes. The HSH rewrite is equality of channels;
the corresponding unitary matrices differ by a global phase.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace QWIRE.Gates

/-- Pauli X before measurement complements the classical outcome. -/
theorem X_measure (mode : Mode) :
    ((circuit X).seq (.gate .measure)).denote mode =
      ((Circuit.gate .measure).seq (.gate .notBit)).denote mode := by
  ext ρ i j
  change Matrix Bool Bool ℂ at ρ
  change Bool at i j
  cases i <;> cases j <;>
    simp [circuit, X, fromQubit, Qubit.X, finTwoEquiv, Circuit.denote, Gate.denote,
      MatrixMap.conj, MatrixMap.submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Discarding a measured qubit is insensitive to any preceding unitary. -/
theorem unitary_measure_discard (U : Matrix.unitaryGroup Bool ℂ) (mode : Mode) :
    ((circuit U).seq ((Circuit.gate .measure).seq (.gate .discard))).denote mode =
      ((Circuit.gate .measure).seq (.gate .discard)).denote mode := by
  change MatrixMap.traceToUnit.comp (MatrixMap.measureBasis.comp (MatrixMap.conj U.val)) =
    MatrixMap.traceToUnit.comp MatrixMap.measureBasis
  rw [← LinearMap.comp_assoc, MatrixMap.traceToUnit_comp_measureBasis]
  ext ρ i j
  change Matrix.trace (MatrixMap.conj U.val ρ) = Matrix.trace ρ
  exact (Gate.unitary (w := .qubit) trivial U).denote_safe_isTracePreserving ρ

/-- Measuring a freshly initialized basis qubit is classical initialization. -/
theorem init_measure (b : Bool) (mode : Mode) :
    ((Circuit.gate (.init b)).seq (.gate .measure)).denote mode =
      (Circuit.gate (.new b)).denote mode := by
  ext ρ i j
  cases b <;> cases i <;> cases j <;> simp [Circuit.denote, Gate.denote]

/-- Pauli X complements an initialized computational basis value. -/
theorem init_X (b : Bool) (mode : Mode) :
    ((Circuit.gate (.init b)).seq (circuit X)).denote mode =
      (Circuit.gate (.init (!b))).denote mode := by
  ext ρ i j
  cases b <;> cases i <;> cases j <;>
    simp [circuit, X, fromQubit, Qubit.X, finTwoEquiv, Circuit.denote, Gate.denote,
      MatrixMap.conj, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- A measured bit can be dynamically lifted and recreated without changing the channel.
Measurement is essential: the analogous rewrite on a general coherent bit matrix is false. -/
theorem measure_lift_new (mode : Mode) :
    ((Circuit.gate .measure).seq
      ((Circuit.relabel (.symm (.unitRight .bit))).seq
        (.lift (.gate (.new false)) (.gate (.new true))))).denote mode =
      (Circuit.gate .measure).denote mode := by
  ext ρ i j
  change Matrix Bool Bool ℂ at ρ
  change Bool at i j
  cases i <;> cases j <;>
    simp [Circuit.denote, Gate.denote, WireIso.basis, MatrixMap.submatrix]

/-- Hadamard conjugates Z to X, with no global phase. -/
theorem HZH (mode : Mode) :
    (((circuit H).seq (circuit Z)).seq (circuit H)).denote mode =
      (circuit X).denote mode := by
  change (MatrixMap.conj H.val).comp
    ((MatrixMap.conj Z.val).comp (MatrixMap.conj H.val)) = MatrixMap.conj X.val
  rw [MatrixMap.conj_comp, MatrixMap.conj_comp]
  change MatrixMap.conj (H * (Z * H)).val = MatrixMap.conj X.val
  have h : H * (Z * H) = X := by
    rw [← mul_assoc, H_mul_Z, mul_assoc, H_sq, mul_one]
  rw [h]

set_option maxHeartbeats 1000000 in
/-- HSH and S†HS† induce the same channel, although their matrices differ by global phase. -/
theorem HSH (mode : Mode) :
    (((circuit H).seq (circuit S)).seq (circuit H)).denote mode =
      (((circuit S⁻¹).seq (circuit H)).seq (circuit S⁻¹)).denote mode := by
  ext ρ i j
  change Matrix Bool Bool ℂ at ρ
  change Bool at i j
  cases i <;> cases j <;>
    simp [circuit, H, S, fromQubit, Qubit.H, Qubit.S, finTwoEquiv,
      Circuit.denote, Gate.denote, MatrixMap.conj, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.UnitaryGroup.inv_val, Complex.ext_iff, ← pow_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow, show (Real.sqrt 2) ^ 4 = 4 by
      rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num] <;> constructor <;> ring

/-- CNOT with the second qubit controlling the first. -/
def reverseCnotPerm : Equiv.Perm (Bool × Bool) where
  toFun p := (xor p.2 p.1, p.2)
  invFun p := (xor p.2 p.1, p.2)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- The reverse CNOT is implemented by routing around the same local CNOT primitive. -/
def reverseCnot : Circuit (.tensor .qubit .qubit) (.tensor .qubit .qubit) :=
  (swap .qubit .qubit).seq (cnot.seq (swap .qubit .qubit))

private theorem reverseCnot_denote (mode : Mode) :
    reverseCnot.denote mode = MatrixMap.submatrix ℂ reverseCnotPerm.symm := by
  ext ρ ⟨a, b⟩ ⟨c, d⟩
  rfl

set_option maxHeartbeats 1000000 in
/-- Hadamard on both qubits reverses the control and target of CNOT. -/
theorem HH_cnot_HH (mode : Mode) :
    ((((circuit H).par (circuit H)).seq cnot).seq
      ((circuit H).par (circuit H))).denote mode = reverseCnot.denote mode := by
  let K : Matrix (Bool × Bool) (Bool × Bool) ℂ := Matrix.kronecker H.val H.val
  let C : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ).submatrix cnotPerm.symm id
  let R : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ).submatrix reverseCnotPerm.symm id
  have hH : ((circuit H).par (circuit H)).denote mode = MatrixMap.conj K :=
    MatrixMap.conj_kron H.val H.val
  have hC : cnot.denote mode = MatrixMap.conj C := by
    ext1 ρ
    simp [cnot, Gate.denote, Circuit.denote, C, MatrixMap.conj, MatrixMap.submatrix,
      ρ.submatrix_eq_mul_mul]
  have hR : reverseCnot.denote mode = MatrixMap.conj R := by
    rw [reverseCnot_denote]
    ext1 ρ
    simp [R, MatrixMap.conj, MatrixMap.submatrix, ρ.submatrix_eq_mul_mul]
  have hmatrix : K * (C * K) = R := by
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [K, C, R, H, fromQubit, Qubit.H, finTwoEquiv, cnotPerm, reverseCnotPerm,
        Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.one_apply, Fintype.sum_prod_type, Complex.ext_iff, ← pow_two] <;>
      ring_nf <;> norm_num [← Complex.ofReal_pow, show (Real.sqrt 2) ^ 4 = 4 by
        rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
        norm_num]
  change (((circuit H).par (circuit H)).denote mode).comp
    ((cnot.denote mode).comp (((circuit H).par (circuit H)).denote mode)) = _
  rw [hH, hC, hR, MatrixMap.conj_comp, MatrixMap.conj_comp, hmatrix]

end QWIRE.Gates
