/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Examples.HOASExamples.Basic

/-! # Teleportation with measurement and classical dynamic lifting -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace QWIRE.Examples

/-- Attach a freshly prepared Bell pair to an arbitrary input qubit. -/
noncomputable def withBell : Circuit .qubit (.tensor .qubit (.tensor .qubit .qubit)) :=
  (Circuit.relabel (.symm (.unitRight .qubit))).seq ((Circuit.id .qubit).par bell)

/-- Alice's coherent operations, before measurement. The input qubit controls the Bell half. -/
noncomputable def aliceQuantum :
    Circuit .qubit (.tensor (.tensor .qubit .qubit) .qubit) :=
  withBell.seq ((Circuit.relabel (.symm (.assoc .qubit .qubit .qubit))).seq
    ((Gates.cnot.par (.id .qubit)).seq
      (((Gates.circuit Gates.H).par (.id .qubit)).par (.id .qubit))))

/-- Alice measures both of her qubits and retains the two classical outcomes. -/
noncomputable def alice : Circuit .qubit (.tensor .bit (.tensor .bit .qubit)) :=
  aliceQuantum.seq
    ((((Circuit.gate .measure).par (.gate .measure)).par (.id .qubit)).seq
      (.relabel (.assoc .bit .bit .qubit)))

/-- Bob consumes both classical bits, applying X and then Z as instructed. -/
def bob : Circuit (.tensor .bit (.tensor .bit .qubit)) .qubit :=
  .lift
    (.lift (.id .qubit) (Gates.circuit Gates.X))
    (.lift (Gates.circuit Gates.Z) ((Gates.circuit Gates.X).seq (Gates.circuit Gates.Z)))

/-- Teleportation includes preparation, both measurements, and the four classical branches. -/
noncomputable def teleport : Circuit .qubit .qubit := alice.seq bob

set_option maxRecDepth 4000 in
/-- Attaching the Bell pair multiplies matrix entries by the Bell density entries. -/
theorem withBell_correct (mode : Mode) (ρ : Matrix Bool Bool ℂ)
    (i j : Bool × (Bool × Bool)) :
    withBell.denote mode ρ i j =
      if i.2.1 = i.2.2 ∧ j.2.1 = j.2.2 then ρ i.1 j.1 / 2 else 0 := by
  rcases i with ⟨a, b, c⟩
  rcases j with ⟨d, e, f⟩
  change (MatrixMap.kron (LinearMap.id : MatrixMap Bool Bool ℂ) (bell.denote mode)
    (ρ.submatrix (fun p : Bool × Unit => p.1) (fun p : Bool × Unit => p.1)))
      (a, (b, c)) (d, (e, f)) = _
  rw [MatrixMap.kron_def]
  simp only [Matrix.single, Matrix.of_apply, Matrix.submatrix_apply,
    Fintype.sum_unique, Fintype.sum_bool, LinearMap.id_apply, ite_mul, one_mul, zero_mul]
  rw [bell_correct]
  cases a <;> cases d <;> simp [div_eq_mul_inv, mul_comm]

/-- The sign contributed by a Hadamard matrix entry. -/
def hadamardSign (a b : Bool) : ℂ := if a && b then -1 else 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
/-- Alice's coherent state, including arbitrary input coherences. -/
theorem aliceQuantum_correct (mode : Mode) (ρ : Matrix Bool Bool ℂ)
    (i j : (Bool × Bool) × Bool) :
    aliceQuantum.denote mode ρ i j =
      hadamardSign i.1.1 (xor i.1.2 i.2) * hadamardSign j.1.1 (xor j.1.2 j.2) *
        ρ (xor i.1.2 i.2) (xor j.1.2 j.2) / 4 := by
  rcases i with ⟨⟨a, b⟩, c⟩
  rcases j with ⟨⟨d, e⟩, f⟩
  change ((((Gates.circuit Gates.H).par (.id .qubit)).par (.id .qubit)).denote mode
    ((Gates.cnot.par (.id .qubit)).denote mode
      ((withBell.denote mode ρ).submatrix
        (fun p : (Bool × Bool) × Bool => (p.1.1, p.1.2, p.2))
        (fun p : (Bool × Bool) × Bool => (p.1.1, p.1.2, p.2)))))
      ((a, b), c) ((d, e), f) = _
  have hBell : withBell.denote mode ρ = fun i j =>
      if i.2.1 = i.2.2 ∧ j.2.1 = j.2.2 then ρ i.1 j.1 / 2 else 0 := by
    ext i j
    exact withBell_correct mode ρ i j
  rw [hBell]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [Gates.circuit, Gates.H, Gates.fromQubit, Qubit.H, finTwoEquiv,
      Gates.cnot, Gates.cnotPerm, Circuit.denote, Gate.denote,
      MatrixMap.kron_def, MatrixMap.conj, MatrixMap.submatrix, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, hadamardSign, Complex.ext_iff, ← pow_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow] <;>
    simp <;> constructor <;> ring

/-- Measurement erases classical off-diagonal entries and retains each unnormalized branch. -/
theorem alice_correct (mode : Mode) (ρ : Matrix Bool Bool ℂ)
    (i j : Bool × (Bool × Bool)) :
    alice.denote mode ρ i j =
      if i.1 = j.1 ∧ i.2.1 = j.2.1 then
        hadamardSign i.1 (xor i.2.1 i.2.2) * hadamardSign j.1 (xor j.2.1 j.2.2) *
          ρ (xor i.2.1 i.2.2) (xor j.2.1 j.2.2) / 4 else 0 := by
  rcases i with ⟨a, b, c⟩
  rcases j with ⟨d, e, f⟩
  change ((((Circuit.gate .measure).par (.gate .measure)).par (.id .qubit)).denote mode
    (aliceQuantum.denote mode ρ)) ((a, b), c) ((d, e), f) = _
  have hAlice : aliceQuantum.denote mode ρ = fun i j =>
      hadamardSign i.1.1 (xor i.1.2 i.2) * hadamardSign j.1.1 (xor j.1.2 j.2) *
        ρ (xor i.1.2 i.2) (xor j.1.2 j.2) / 4 := by
    ext i j
    exact aliceQuantum_correct mode ρ i j
  rw [hAlice]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [Circuit.denote, Gate.denote, MatrixMap.kron_def, MatrixMap.measureBasis,
      MatrixMap.submatrix, Matrix.submatrix_apply, Matrix.single,
      Fintype.sum_prod_type, hadamardSign]

set_option maxHeartbeats 1000000 in
/-- Teleportation preserves every complex matrix, hence every normalized or unnormalized density
matrix, with all measurement branches included and no postselection. -/
theorem teleport_correct (mode : Mode) :
    teleport.denote mode = (Circuit.id .qubit).denote mode := by
  ext ρ i j
  change Matrix Bool Bool ℂ at ρ
  change Bool at i j
  change bob.denote mode (alice.denote mode ρ) i j = ρ i j
  have hAlice : alice.denote mode ρ = fun i j =>
      if i.1 = j.1 ∧ i.2.1 = j.2.1 then
        hadamardSign i.1 (xor i.2.1 i.2.2) * hadamardSign j.1 (xor j.2.1 j.2.2) *
          ρ (xor i.2.1 i.2.2) (xor j.2.1 j.2.2) / 4 else 0 := by
    ext i j
    exact alice_correct mode ρ i j
  rw [hAlice]
  cases i <;> cases j <;>
    simp [bob, Gates.circuit, Gates.X, Gates.Z, Gates.fromQubit, Qubit.X, Qubit.Z,
      finTwoEquiv, Circuit.denote, Gate.denote, MatrixMap.conj, MatrixMap.submatrix,
      Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hadamardSign, Function.comp_apply, LinearMap.comp_apply] <;>
    ring

end QWIRE.Examples
