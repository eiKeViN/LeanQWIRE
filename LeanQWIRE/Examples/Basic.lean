/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Gates.Basic

/-! # State preparation and measurement examples from QWIRE's HOAS library -/

@[expose] public section

namespace LeanQWIRE
namespace Examples

/-- Prepare zero, apply Hadamard, and measure the result. -/
noncomputable def coin : Circuit .unit .bit :=
  (Circuit.gate (.init false)).seq ((Gates.circuit Gates.H).seq (.gate .measure))

/-- The outcome distribution retains its input mass and has no off-diagonal entries. -/
theorem coin_correct (mode : Mode) (ρ : Matrix Unit Unit ℂ) (i j : Bool) :
    coin.denote mode ρ i j = if i = j then ρ () () / 2 else 0 := by
  cases i <;> cases j <;>
    simp [coin, Gates.circuit, Gates.H, Gates.fromQubit, Qubit.H,
      finTwoEquiv, Circuit.denote, Gate.denote, MatrixMap.measureBasis,
      MatrixMap.conj, MatrixMap.submatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.ext_iff, ← pow_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow] <;> constructor <;> ring

/-- Prepare two fresh qubits in the computational basis. -/
def preparePair (a b : Bool) : Circuit .unit (.tensor .qubit .qubit) :=
  (Circuit.relabel (.symm (.unitLeft .unit))).seq
    ((Circuit.gate (.init a)).par (.gate (.init b)))

/-- Bell preparation, with the first qubit controlling the second. -/
noncomputable def bell : Circuit .unit (.tensor .qubit .qubit) :=
  (preparePair false false).seq
    (((Gates.circuit Gates.H).par (.id .qubit)).seq Gates.cnot)

/-- The Bell density matrix has four equal entries on `|00⟩, |11⟩`. -/
theorem bell_correct (mode : Mode) (ρ : Matrix Unit Unit ℂ) (i j : Bool × Bool) :
    bell.denote mode ρ i j =
      if i.1 = i.2 ∧ j.1 = j.2 then ρ () () / 2 else 0 := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bell, preparePair, Gates.circuit, Gates.H, Gates.fromQubit, Qubit.H,
      Gates.cnot, Gates.cnotPerm, finTwoEquiv, Circuit.denote, Gate.denote,
      WireIso.basis, MatrixMap.kron_def, MatrixMap.conj, MatrixMap.submatrix,
      Matrix.mul_apply,
      Matrix.single, Matrix.conjTranspose_apply,
      Complex.ext_iff, ← pow_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow] <;> constructor <;> ring

end Examples
end LeanQWIRE
