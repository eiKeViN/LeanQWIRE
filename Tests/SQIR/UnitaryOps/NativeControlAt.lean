/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeControlAt

/-! # Existing nonleading control, exact native expansion and spectator regressions -/

@[expose] public section
namespace SQIRTests.NativeControlAt
open SQIR

/-- Control position 2 is neither a leading wire nor a body operand; position 1 is a spectator. -/
noncomputable def body : NativeCircuit 5 :=
  [.single 0 (Real.pi / 3) (Real.pi / 5) (Real.pi / 7),
   .cnot 3 4 (by decide), .single 4 (Real.pi / 11) (Real.pi / 13) (Real.pi / 17)]

theorem body_fresh : body.Fresh (2 : Fin 5) := by
  simp [body,NativeCircuit.Fresh,NativeGate.Fresh,NativeGate.support]

theorem body_spectator : body.Fresh (1 : Fin 5) := by
  simp [body,NativeCircuit.Fresh,NativeGate.Fresh,NativeGate.support]

theorem body_not_fresh_at_operand : ¬body.Fresh (0 : Fin 5) := by
  simp [body,NativeCircuit.Fresh,NativeGate.Fresh,NativeGate.support]

noncomputable def controlled : NativeCircuit 5 := body.controlAt 2 body_fresh

/-- The actual emitted list has 6 + 15 + 6 instructions at the original width five. -/
theorem emitted_twenty_seven : controlled.length = 27 := by
  rw [controlled,NativeCircuit.controlAt_length]
  rfl

/-- Spectator freshness concerns the emitted instruction operands, not only a matrix theorem. -/
theorem emitted_spectator : controlled.Fresh (1 : Fin 5) :=
  NativeCircuit.controlAt_fresh 2 1 body body_fresh body_spectator (by decide)

/-- Control true executes the original arbitrary-real body on every amplitude. -/
theorem enabled (a b : Register 5) (ha : a 2 = true) :
    controlled.matrix.val a b = body.matrix.val a b := by
  rw [controlled,NativeCircuit.controlAt_matrix_apply]
  simp only [ha,ite_true]

/-- Control false gives identity, with no extra global phase. -/
theorem disabled (a b : Register 5) (ha : a 2 = false) :
    controlled.matrix.val a b = (1 : Matrix (Register 5) (Register 5) ℂ) a b := by
  rw [controlled,NativeCircuit.controlAt_matrix_apply]
  simp only [ha,Bool.false_eq_true,ite_false]

/-- The body itself has no spurious matrix connection between different control blocks. -/
theorem body_cross_zero (a b : Register 5) (h : a 2 ≠ b 2) : body.matrix.val a b = 0 :=
  NativeCircuit.fresh_matrix_zero body 2 body_fresh a b h

/-- Empty bodies work at any existing control position without allocating another wire. -/
theorem empty_at_nonleading :
    NativeCircuit.controlAt (2 : Fin 3) [] (by simp) = [] := rfl

end SQIRTests.NativeControlAt
