/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.Relabel
public import Tests.SQIR.UnitarySem.Basic

/-! # Operand-level wire-renaming regressions -/

@[expose] public section
namespace SQIRTests.Relabel
open SQIR

def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Both CNOT operands and phase operands are rewritten, while exact phase values are retained. -/
theorem rewritten_operands :
    Circuit.relabel swap02 ([.phase (-(7 / 4)) 0, .cx 0 1 (by decide)] : Circuit 3) =
      [.phase (-(7 / 4)) 2, .cx 2 1 (by decide)] := by
  simp [Circuit.relabel, Gate.relabel, swap02, Equiv.swap_apply_def]

/-- A non-involutory cycle checks the direction of renaming independently of swaps. -/
def cycle012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem cycle_operands (a : ℚ) :
    Circuit.relabel cycle012 ([.phase a 0, .cx 0 1 (by decide)] : Circuit 3) =
      [.phase a 1, .cx 1 2 (by decide)] := by
  simp [Circuit.relabel, Gate.relabel, cycle012, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

/-- A relocated phase acts on the new target coordinate in the actual matrix semantics. -/
theorem moved_S_amplitude :
    (Circuit.relabel swap02 ([Gate.S 0] : Circuit 3)).matrix.val
      (bits false false true) (bits false false true) = Complex.I := by
  have hm : Circuit.relabel swap02 ([Gate.S 0] : Circuit 3) = [Gate.S 2] := by
    simp [Circuit.relabel, Gate.relabel, Gate.S, swap02]
  rw [hm]
  simp [Circuit.matrix, Gate.matrix_S, Matrix.unitaryAt_apply, qubitUnitary, Qubit.S,
    finTwoEquiv, bits]

/-- Relabeled instruction lists still pass the external operand checker. -/
example :
    RawCircuit.check 3 (Circuit.relabel swap02
      ([.phase (-(7 / 4)) 0, .cx 0 1 (by decide)] : Circuit 3)).erase =
      some [.phase (-(7 / 4)) 2, .cx 2 1 (by decide)] := by
  rw [Circuit.check_relabel, rewritten_operands]

/-- The renamed former control qubit drives CNOT on the correct new position. -/
theorem moved_cnot_amplitude :
    (Circuit.relabel swap02 ([.cx 0 1 (by decide)] : Circuit 3)).matrix.val
      (bits false true true) (bits false false true) = 1 := by
  simp only [Circuit.relabel_cons, Circuit.relabel_nil, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, Gate.relabel, Gate.matrix, Matrix.unitaryPerm_apply]
  have he : (Register.cnot (swap02 0) (swap02 1) (by decide)).symm
      (bits false true true) = bits false false true := by
    funext q
    fin_cases q <;> simp [Register.cnot, swap02, Equiv.swap_apply_def, bits]
  simp [he]

/-- Running the inverse renaming recovers the exact original instruction sequence. -/
example (c : Circuit 3) : (c.relabel swap02).relabel swap02 = c := by
  rw [Circuit.relabel_mul]
  have h : swap02 * swap02 = 1 := Equiv.swap_mul_self 0 2
  rw [h, Circuit.relabel_one]

end SQIRTests.Relabel
