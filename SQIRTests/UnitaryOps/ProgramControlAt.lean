/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.ProgramControlAt

/-! # Same-width control of general real-angle program bodies -/

@[expose] public section
namespace SQIRTests.ProgramControlAt
open SQIR

theorem fresh_target (θ φ lam : ℝ) :
    (UnitaryProgram.single (2 : Fin 3) θ φ lam).Fresh 0 := by
  simp [UnitaryProgram.Fresh, UnitaryProgram.lower, NativeCircuit.Fresh,
    NativeGate.Fresh, NativeGate.support]

/-- The source control position stays inside the same three-qubit register. -/
noncomputable def controlledReal (θ φ lam : ℝ) : UnitaryProgram 3 :=
  (UnitaryProgram.single (2 : Fin 3) θ φ lam).controlAt 0 (fresh_target θ φ lam)

/-- Arbitrary real U3 control emits six native instructions at the requested coordinates. -/
theorem emitted_six (θ φ lam : ℝ) : (controlledReal θ φ lam).lower.length = 6 := by
  simp [controlledReal, UnitaryProgram.lower_controlAt, UnitaryProgram.lower,
    NativeCircuit.controlAt, NativeGate.controlAt, nativeCU_length]

/-- The false-control row is identity on arbitrary coherent spectator indices. -/
theorem false_control (θ φ lam : ℝ) (a b : Register 3) (ha : a 0 = false) :
    (controlledReal θ φ lam).matrix.val a b = (1 : Matrix (Register 3) _ ℂ) a b := by
  rw [controlledReal, UnitaryProgram.controlAt_matrix_apply]
  simp [ha]

/-- The true-control row retains the full real-angle operator of the body. -/
theorem true_control (θ φ lam : ℝ) (a b : Register 3) (ha : a 0 = true) :
    (controlledReal θ φ lam).matrix.val a b =
      (UnitaryProgram.single (2 : Fin 3) θ φ lam).matrix.val a b := by
  rw [controlledReal, UnitaryProgram.controlAt_matrix_apply]
  simp [ha]

end SQIRTests.ProgramControlAt
