/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Conjugation
public import HeisenbergLogic.Logic
public import HeisenbergLogic.Pauli.Interpretation
public import SQIR.Examples.GHZ

/-! # Bell, GHZ and a non-Clifford T-gate assertion

These examples use the existing SQIR GHZ circuits and their exact prepared states. Bell and
three-qubit GHZ assertions transport each computational Z generator to its explicit stabilizer.
The T example transports X to the normalized sum of X and Y. The actual nonzero initial and
prepared states witness the assertions; validity does not rely on an empty eigenspace.
-/

@[expose] public section

namespace HeisenbergLogic.Examples

open SQIR

local notation "X" => (fun {n : Nat} (q : Fin n) => Subtype.val (Pauli.at q Pauli.x))
local notation "Z" => (fun {n : Nat} (q : Fin n) => Subtype.val (Pauli.at q Pauli.z))

private theorem singleton_intertwines {n : Nat} {g : Gate n} {A B : Operator n}
    (h : g.matrix.val * A = B * g.matrix.val) : Intertwines [g] A B := by
  simpa only [Intertwines, Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using h

private theorem h_spectator {n : Nat} (q r : Fin n) (hqr : q ≠ r) (p : Pauli) :
    Intertwines [.h q] (Pauli.at r p).val (Pauli.at r p).val := by
  apply singleton_intertwines
  exact congrArg Subtype.val (Matrix.unitaryAt_commute hqr
    (qubitUnitary Qubit.H) (Pauli.unitary p)).eq

/-- The actual two-qubit SQIR GHZ circuit prepares Bell's state. -/
def bell : Circuit 2 := SQIR.Examples.GHZ.circuit 2 2 (by decide)

/-- The actual three-qubit adjacent-CNOT GHZ circuit. -/
def ghz3 : Circuit 3 := SQIR.Examples.GHZ.circuit 3 3 (by decide)

/-- Bell preparation sends the first Z generator to XX. -/
theorem bell_z_left : Intertwines bell (Z (0 : Fin 2))
    (X (0 : Fin 2) * X (1 : Fin 2)) := by
  have hH := singleton_intertwines (Conjugation.h_z (0 : Fin 2))
  have hCX := singleton_intertwines
    (Conjugation.cnot_x_control (0 : Fin 2) 1 (by decide))
  simpa [bell, SQIR.Examples.GHZ.circuit] using hH.seq hCX

/-- Bell preparation sends the second Z generator to ZZ. -/
theorem bell_z_right : Intertwines bell (Z (1 : Fin 2))
    (Z (0 : Fin 2) * Z (1 : Fin 2)) := by
  have hH := h_spectator (0 : Fin 2) 1 (by decide) .z
  have hCX := singleton_intertwines
    (Conjugation.cnot_z_target (0 : Fin 2) 1 (by decide))
  simpa [bell, SQIR.Examples.GHZ.circuit] using hH.seq hCX

/-- Bell's two simultaneous stabilizers follow from the two input Z assertions. -/
theorem bell_triple : TripleAll bell [Z (0 : Fin 2), Z (1 : Fin 2)]
    [X (0 : Fin 2) * X (1 : Fin 2), Z (0 : Fin 2) * Z (1 : Fin 2)] :=
  TripleAll.cons bell_z_left.sound (TripleAll.cons bell_z_right.sound (TripleAll.nil bell))

/-- GHZ preparation sends the first Z generator to XXX. -/
theorem ghz3_z_first : Intertwines ghz3 (Z (0 : Fin 3))
    (X (0 : Fin 3) * (X (1 : Fin 3) * X (2 : Fin 3))) := by
  have hH := singleton_intertwines (Conjugation.h_z (0 : Fin 3))
  have h01 := singleton_intertwines
    (Conjugation.cnot_x_control (0 : Fin 3) 1 (by decide))
  have hs := singleton_intertwines
    (Conjugation.cnot_spectator (1 : Fin 3) 2 0 (by decide) (by decide) (by decide) .x)
  have h12 := singleton_intertwines
    (Conjugation.cnot_x_control (1 : Fin 3) 2 (by decide))
  have h := (hH.seq h01).seq (hs.mul h12)
  simpa [ghz3, SQIR.Examples.GHZ.circuit, mul_assoc] using h

/-- GHZ preparation sends the second Z generator to ZZI. -/
theorem ghz3_z_middle : Intertwines ghz3 (Z (1 : Fin 3))
    (Z (0 : Fin 3) * Z (1 : Fin 3)) := by
  have hH := h_spectator (0 : Fin 3) 1 (by decide) .z
  have h01 := singleton_intertwines
    (Conjugation.cnot_z_target (0 : Fin 3) 1 (by decide))
  have hs := singleton_intertwines
    (Conjugation.cnot_spectator (1 : Fin 3) 2 0 (by decide) (by decide) (by decide) .z)
  have h12 := singleton_intertwines
    (Conjugation.cnot_z_control (1 : Fin 3) 2 (by decide))
  simpa [ghz3, SQIR.Examples.GHZ.circuit] using (hH.seq h01).seq (hs.mul h12)

/-- GHZ preparation sends the last Z generator to IZZ. -/
theorem ghz3_z_last : Intertwines ghz3 (Z (2 : Fin 3))
    (Z (1 : Fin 3) * Z (2 : Fin 3)) := by
  have hH := h_spectator (0 : Fin 3) 2 (by decide) .z
  have h01 := singleton_intertwines
    (Conjugation.cnot_spectator (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) .z)
  have h12 := singleton_intertwines
    (Conjugation.cnot_z_target (1 : Fin 3) 2 (by decide))
  simpa [ghz3, SQIR.Examples.GHZ.circuit] using (hH.seq h01).seq h12

/-- All three GHZ stabilizers hold simultaneously for every qualifying input vector. -/
theorem ghz3_triple : TripleAll ghz3 [Z (0 : Fin 3), Z (1 : Fin 3), Z (2 : Fin 3)]
    [X (0 : Fin 3) * (X (1 : Fin 3) * X (2 : Fin 3)),
      Z (0 : Fin 3) * Z (1 : Fin 3), Z (1 : Fin 3) * Z (2 : Fin 3)] :=
  TripleAll.cons ghz3_z_first.sound
    (TripleAll.cons ghz3_z_middle.sound
      (TripleAll.cons ghz3_z_last.sound (TripleAll.nil ghz3)))

/-- The exact non-Pauli output assertion of T on a +1 X eigenvector. -/
theorem t_triple : Triple ([Gate.T (0 : Fin 1)] : Circuit 1) (X (0 : Fin 1))
    ((1 / (Real.sqrt 2 : ℂ)) •
      (X (0 : Fin 1) + (Pauli.at (0 : Fin 1) .y).val)) :=
  (singleton_intertwines (Conjugation.t_x (0 : Fin 1))).sound

private theorem zero_satisfies_z {n : Nat} (q : Fin n) :
    Satisfies (Z q) (Pi.single (SQIR.Examples.GHZ.zero n) 1) := by
  unfold Satisfies
  change (Pauli.at q .z).val.mulVec (Pi.single (SQIR.Examples.GHZ.zero n) 1) = _
  rw [Pauli.at_z_val, Matrix.diagonal_mulVec_single]
  simp [SQIR.Examples.GHZ.zero]

private theorem zero_basis_ne_zero (n : Nat) :
    (Pi.single (SQIR.Examples.GHZ.zero n) 1 : Register n → ℂ) ≠ 0 := by
  intro h
  have he := congrFun h (SQIR.Examples.GHZ.zero n)
  simp at he

private theorem circuit_output_ne_zero {n : Nat} (c : Circuit n)
    (ψ : Register n → ℂ) (hψ : ψ ≠ 0) : c.matrix.val.mulVec ψ ≠ 0 := by
  intro h
  have he := congrArg (fun v => c.matrix.val.conjTranspose.mulVec v) h
  have hl : c.matrix.val.conjTranspose * c.matrix.val = 1 := c.matrix.2.1
  rw [Matrix.mulVec_mulVec, hl, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  exact hψ he

/-- The reused GHZ states, including the vacuum, are actual nonzero prepared vectors. -/
theorem ghz_state_ne_zero (n : Nat) : SQIR.Examples.GHZ.state n n ≠ 0 := by
  have h := circuit_output_ne_zero (SQIR.Examples.GHZ.circuit n n (by omega))
    (Pi.single (SQIR.Examples.GHZ.zero n) 1) (zero_basis_ne_zero n)
  simpa only [SQIR.Examples.GHZ.correct] using h

/-- The actual Bell state satisfies XX and ZZ; the zero input's Z assertions witness validity. -/
theorem bell_state_satisfies : SatisfiesAll
    [X (0 : Fin 2) * X (1 : Fin 2), Z (0 : Fin 2) * Z (1 : Fin 2)]
    (SQIR.Examples.GHZ.state 2 2) := by
  have hi : SatisfiesAll [Z (0 : Fin 2), Z (1 : Fin 2)]
      (Pi.single (SQIR.Examples.GHZ.zero 2) 1) := by
    simp only [satisfiesAll_cons, satisfiesAll_nil, and_true]
    exact ⟨zero_satisfies_z 0, zero_satisfies_z 1⟩
  have h := bell_triple _ hi
  simpa only [bell, SQIR.Examples.GHZ.correct] using h

/-- The actual three-qubit GHZ state satisfies XXX, ZZI and IZZ simultaneously. -/
theorem ghz3_state_satisfies : SatisfiesAll
    [X (0 : Fin 3) * (X (1 : Fin 3) * X (2 : Fin 3)),
      Z (0 : Fin 3) * Z (1 : Fin 3), Z (1 : Fin 3) * Z (2 : Fin 3)]
    (SQIR.Examples.GHZ.state 3 3) := by
  have hi : SatisfiesAll [Z (0 : Fin 3), Z (1 : Fin 3), Z (2 : Fin 3)]
      (Pi.single (SQIR.Examples.GHZ.zero 3) 1) := by
    simp only [satisfiesAll_cons, satisfiesAll_nil, and_true]
    exact ⟨zero_satisfies_z 0, zero_satisfies_z 1, zero_satisfies_z 2⟩
  have h := ghz3_triple _ hi
  simpa only [ghz3, SQIR.Examples.GHZ.correct] using h

/-- The Bell assertions use the same Pauli-string interpretation as the general library. -/
theorem bell_word_state_satisfies : SatisfiesAll
    [PauliString.matrix (![.x, .x] : PauliString 2),
      PauliString.matrix (![.z, .z] : PauliString 2)]
    (SQIR.Examples.GHZ.state 2 2) := by
  simpa [PauliString.matrix, PauliString.unitary, List.ofFn_succ] using bell_state_satisfies

/-- The GHZ assertions are explicitly XXX, ZZI and IZZ under the general string semantics. -/
theorem ghz3_word_state_satisfies : SatisfiesAll
    [PauliString.matrix (![.x, .x, .x] : PauliString 3),
      PauliString.matrix (![.z, .z, .i] : PauliString 3),
      PauliString.matrix (![.i, .z, .z] : PauliString 3)]
    (SQIR.Examples.GHZ.state 3 3) := by
  simpa [PauliString.matrix, PauliString.unitary, List.ofFn_succ] using ghz3_state_satisfies

/-- The reused one-qubit GHZ state is the +1 X eigenstate prepared by a real H gate. -/
theorem plus_state_satisfies_x :
    Satisfies (X (0 : Fin 1)) (SQIR.Examples.GHZ.state 1 1) := by
  have hc : SQIR.Examples.GHZ.circuit 1 1 (by decide) = [Gate.h (0 : Fin 1)] := by
    change [Gate.h (⟨0, by decide⟩ : Fin 1)] = _
    rw [show (⟨0, by decide⟩ : Fin 1) = 0 from Subsingleton.elim _ _]
  rw [← SQIR.Examples.GHZ.correct 1 1 (by decide), hc]
  have h := (singleton_intertwines (Conjugation.h_z (0 : Fin 1))).sound
    (Pi.single (SQIR.Examples.GHZ.zero 1) 1) (zero_satisfies_z 0)
  exact h

/-- Applying the actual T gate to |+⟩ satisfies the exact normalized X+Y assertion. -/
theorem t_state_satisfies :
    Satisfies ((1 / (Real.sqrt 2 : ℂ)) •
      (X (0 : Fin 1) + (Pauli.at (0 : Fin 1) .y).val))
      ((Circuit.matrix ([Gate.T (0 : Fin 1)] : Circuit 1)).val.mulVec
        (SQIR.Examples.GHZ.state 1 1)) :=
  t_triple _ plus_state_satisfies_x

/-- The T-gate witness is nonzero, as the actual unitary preserves a nonzero input. -/
theorem t_state_ne_zero :
    (Circuit.matrix ([Gate.T (0 : Fin 1)] : Circuit 1)).val.mulVec
      (SQIR.Examples.GHZ.state 1 1) ≠ 0 :=
  circuit_output_ne_zero _ _ (ghz_state_ne_zero 1)

end HeisenbergLogic.Examples
