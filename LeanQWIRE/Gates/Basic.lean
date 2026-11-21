/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Circuit
public import QuantumInfo.States.Pure.Qubit

/-! # Standard quantum gates

The matrices and their unitarity proofs are reused from Physlib. The only translation is the
computational-basis equivalence `Fin 2 ≃ Bool`; no gate is given an independent matrix convention.
-/

@[expose] public section

namespace LeanQWIRE
namespace Gates

/-- Transport Physlib's qubit matrices to QWIRE's Boolean basis. -/
def fromQubit (U : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨U.val.submatrix finTwoEquiv.symm finTwoEquiv.symm,
    Matrix.submatrix_equiv_mem_unitary.mpr U.property⟩

@[simp] theorem fromQubit_mul (U V : Matrix.unitaryGroup (Fin 2) ℂ) :
    fromQubit (U * V) = fromQubit U * fromQubit V := by
  apply Subtype.ext
  exact (Matrix.submatrix_mul_equiv U.val V.val finTwoEquiv.symm
    finTwoEquiv.symm finTwoEquiv.symm).symm

@[simp] theorem fromQubit_one : fromQubit 1 = 1 := by
  apply Subtype.ext
  exact Matrix.submatrix_one_equiv finTwoEquiv.symm

/-- Pauli X, Y, and Z, with Physlib's phase convention. -/
def X : Matrix.unitaryGroup Bool ℂ := fromQubit Qubit.X
def Y : Matrix.unitaryGroup Bool ℂ := fromQubit Qubit.Y
def Z : Matrix.unitaryGroup Bool ℂ := fromQubit Qubit.Z
/-- Hadamard gate. -/
noncomputable def H : Matrix.unitaryGroup Bool ℂ := fromQubit Qubit.H
/-- Phase gates, `S² = Z` and `T² = S`. -/
def S : Matrix.unitaryGroup Bool ℂ := fromQubit Qubit.S
noncomputable def T : Matrix.unitaryGroup Bool ℂ := fromQubit Qubit.T

@[simp] theorem X_sq : X * X = 1 := by rw [X, ← fromQubit_mul, Qubit.X_sq, fromQubit_one]
@[simp] theorem Y_sq : Y * Y = 1 := by rw [Y, ← fromQubit_mul, Qubit.Y_sq, fromQubit_one]
@[simp] theorem Z_sq : Z * Z = 1 := by rw [Z, ← fromQubit_mul, Qubit.Z_sq, fromQubit_one]
@[simp] theorem H_sq : H * H = 1 := by rw [H, ← fromQubit_mul, Qubit.H_sq, fromQubit_one]
@[simp] theorem S_sq : S * S = Z := by rw [S, ← fromQubit_mul, Qubit.S_sq]; rfl
@[simp] theorem T_sq : T * T = S := by rw [T, ← fromQubit_mul, Qubit.T_sq]; rfl

theorem H_mul_X : H * X = Z * H := by
  rw [H, X, Z, ← fromQubit_mul, ← fromQubit_mul, Qubit.H_mul_X_eq_Z_mul_H]

theorem H_mul_Z : H * Z = X * H := by
  rw [H, X, Z, ← fromQubit_mul, ← fromQubit_mul, Qubit.H_mul_Z_eq_X_mul_H]

/-- Insert a Boolean-basis unitary into a typed qubit circuit. -/
def circuit (U : Matrix.unitaryGroup Bool ℂ) : Circuit .qubit .qubit :=
  .gate (.unitary trivial U)

/-- A control in the first component flips the target in the second component. -/
def cnotPerm : Equiv.Perm (Bool × Bool) where
  toFun x := (x.1, xor x.1 x.2)
  invFun x := (x.1, xor x.1 x.2)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Controlled X in the QWIRE tensor order. -/
def cnot : Circuit (.tensor .qubit .qubit) (.tensor .qubit .qubit) :=
  .gate (.permute ⟨trivial, trivial⟩ cnotPerm)

/-- Two controls flip the target exactly when both controls are true. -/
def toffoliPerm : Equiv.Perm ((Bool × Bool) × Bool) where
  toFun p := (p.1, p.2 ^^ (p.1.1 && p.1.2))
  invFun p := (p.1, p.2 ^^ (p.1.1 && p.1.2))
  left_inv p := by rcases p with ⟨⟨a, b⟩, t⟩; simp
  right_inv p := by rcases p with ⟨⟨a, b⟩, t⟩; simp

/-- Toffoli uses the left-associated order `((control₁, control₂), target)`. -/
def toffoli : Circuit (.tensor (.tensor .qubit .qubit) .qubit)
    (.tensor (.tensor .qubit .qubit) .qubit) :=
  .gate (.permute ⟨⟨trivial, trivial⟩, trivial⟩ toffoliPerm)

/-- Swap is structural wiring, so it preserves classical and quantum wire kinds. -/
def swap (a b : Wire) : Circuit (.tensor a b) (.tensor b a) :=
  .relabel (.swap a b)

/-- Sequential gates multiply in reverse execution order. -/
theorem circuit_seq (U V : Matrix.unitaryGroup Bool ℂ) (mode : Mode) :
    ((circuit U).seq (circuit V)).denote mode = (circuit (V * U)).denote mode := by
  exact MatrixMap.conj_comp U.val V.val

/-- Hadamard followed by Hadamard is the identity channel on every input matrix. -/
theorem hadamard_twice (mode : Mode) :
    ((circuit H).seq (circuit H)).denote mode = (Circuit.id .qubit).denote mode := by
  rw [circuit_seq, H_sq]
  ext ρ i j
  simp [circuit, Circuit.denote, Gate.denote, MatrixMap.conj]

/-- CNOT is its own inverse, including on off-diagonal matrix entries. -/
theorem cnot_twice (mode : Mode) :
    (cnot.seq cnot).denote mode = (Circuit.id (.tensor .qubit .qubit)).denote mode := by
  ext ρ ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    rfl

end Gates
end LeanQWIRE
