/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Propagation
public import SQIR.Examples.GHZ

/-! # Computed Bell, GHZ and repeated-T assertions

The executable forward transformer computes the displayed assertions. Its universal matrix
soundness theorem turns the checked computations into Hoare proofs for the actual SQIR
circuits. The twelve-qubit GHZ case uses finite symbolic words rather than dense matrices.
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Symbolic.Examples

open SQIR

/-- The explicit stabilizer image of each initial Z under an adjacent-CNOT GHZ preparation. -/
def ghzGenerator {n : Nat} (q : Fin n) : PauliString n :=
  if q.val = 0 then fun _ => .x else
    fun r => if r.val + 1 = q.val ∨ r = q then .z else .i

/-- The actual forward computation sends Bell's first Z generator to XX. -/
theorem bell_left_computed :
    forward (SQIR.Examples.GHZ.circuit 2 2 (by decide)) (Assertion.atom 0 .z) =
      some (Assertion.singleWord (![.x, .x] : PauliString 2)) := by
  decide +kernel

/-- The actual forward computation sends Bell's second Z generator to ZZ. -/
theorem bell_right_computed :
    forward (SQIR.Examples.GHZ.circuit 2 2 (by decide)) (Assertion.atom 1 .z) =
      some (Assertion.singleWord (![.z, .z] : PauliString 2)) := by
  decide +kernel

/-- Computed three-qubit GHZ images are XXX, ZZI and IZZ. -/
theorem ghz3_computed : ∀ q : Fin 3,
    forward (SQIR.Examples.GHZ.circuit 3 3 (by decide)) (Assertion.atom q .z) =
      some (Assertion.singleWord (ghzGenerator q)) := by
  decide +kernel

/-- All twelve input generators are propagated exactly without a 4096-by-4096 matrix. -/
theorem ghz12_computed : ∀ q : Fin 12,
    forward (SQIR.Examples.GHZ.circuit 12 12 (by decide)) (Assertion.atom q .z) =
      some (Assertion.singleWord (ghzGenerator q)) := by
  decide +kernel

/-- The computed twelve-qubit output satisfies the full-register operator equality. -/
theorem ghz12_intertwines (q : Fin 12) :
    Intertwines (SQIR.Examples.GHZ.circuit 12 12 (by decide))
      (Assertion.atom q .z).denote (Assertion.singleWord (ghzGenerator q)).denote :=
  forward_sound (ghz12_computed q)

/-- The twelve-qubit computation is sound for every vector in each input +1 eigenspace. -/
theorem ghz12_triple (q : Fin 12) :
    Triple (SQIR.Examples.GHZ.circuit 12 12 (by decide))
      (Pauli.at q .z).val (PauliString.matrix (ghzGenerator q)) := by
  simpa only [Assertion.denote_atom, Assertion.denote_singleWord] using
    (ghz12_intertwines q).sound

/-- The actual prepared twelve-qubit GHZ vector witnesses all computed stabilizers. -/
theorem ghz12_state_satisfies (q : Fin 12) :
    Satisfies (PauliString.matrix (ghzGenerator q)) (SQIR.Examples.GHZ.state 12 12) := by
  have hi : Satisfies (Pauli.at q .z).val
      (Pi.single (SQIR.Examples.GHZ.zero 12) 1) := by
    unfold Satisfies
    rw [Pauli.at_z_val, Matrix.diagonal_mulVec_single]
    simp [SQIR.Examples.GHZ.zero]
  have h := ghz12_triple q _ hi
  simpa only [SQIR.Examples.GHZ.correct] using h

/-- Repeating the actual existing T gate, in SQIR execution order. -/
def tPower (k : Nat) : Circuit 1 := List.replicate k (Gate.T 0)

/-- Exact root-two arithmetic cancels the X terms after two T gates. -/
theorem t_squared_computed :
    forward (tPower 2) (Assertion.atom 0 .x) = some (Assertion.atom 0 .y) := by
  decide +kernel

/-- Four T gates send X to minus X, retaining the assertion's sign. -/
theorem t_fourth_computed :
    forward (tPower 4) (Assertion.atom 0 .x) =
      some (Assertion.scale (-1) (Assertion.atom 0 .x)) := by
  decide +kernel

/-- Eight T gates return the exact X assertion, after collecting and cancelling terms. -/
theorem t_eighth_computed :
    forward (tPower 8) (Assertion.atom 0 .x) = some (Assertion.atom 0 .x) := by
  decide +kernel

/-- The checked two-T computation supplies a semantic X-to-Y Hoare triple. -/
theorem t_squared_triple :
    Triple (tPower 2) (Pauli.at (0 : Fin 1) .x).val (Pauli.at (0 : Fin 1) .y).val := by
  simpa only [Assertion.denote_atom] using (forward_sound t_squared_computed).sound

/-- The checked eight-T computation preserves the entire X +1 eigenspace. -/
theorem t_eighth_triple :
    Triple (tPower 8) (Pauli.at (0 : Fin 1) .x).val (Pauli.at (0 : Fin 1) .x).val := by
  simpa only [Assertion.denote_atom] using (forward_sound t_eighth_computed).sound

end HeisenbergLogic.Symbolic.Examples
