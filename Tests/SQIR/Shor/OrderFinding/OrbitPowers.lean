/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.OrderFinding.OrbitPowers

/-! # Replacement powers may differ outside the valid physical orbit -/
namespace SQIRTests.ShorOrbitPowers
open SQIR SQIR.Shor SQIR.Shor.OrderFinding SQIR.Examples

/-- The valid orbit contains only |0>; its one-step implementation is the identity. -/
def orbit : ZMod 1 → Register 1 := fun _ _ => false

/-- The replacement is an actual phase instruction, rather than an identity program. -/
noncomputable def replacement (_q : Fin 2) : UnitaryProgram 1 := .U1 0 Real.pi

theorem replacement_fixes_zero :
    (UnitaryProgram.U1 (0 : Fin 1) Real.pi).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) = Pi.single (fun _ => false) 1 := by
  funext a
  simp only [UnitaryProgram.U1, UnitaryProgram.matrix, Qubit.U3_phase,
    Matrix.mulVec_single_one, Matrix.col_apply, Register.unitaryAt_zero,
    Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Register.splitSucc,
    Equiv.coe_fn_mk, Matrix.UnitaryGroup.one_val, Matrix.one_apply]
  have he : (fun q : Fin 0 => a q.succ) = (fun _ : Fin 0 => false) := Subsingleton.elim _ _
  have ha : a = (fun _ => false) ↔ a 0 = false := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext q; have hq : q = 0 := Subsingleton.elim _ _; subst q; exact h
  simp only [he, ↓reduceIte, mul_one, Pi.single_apply, ha]
  cases h : a 0 <;> simp [qubitUnitary, Qubit.phase, finTwoEquiv]

theorem identity_shifts : ShiftsOrbit (UnitaryProgram.skip 1) orbit := by
  intro i
  simp only [UnitaryProgram.matrix, Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
  rfl

theorem replacement_implements : ImplementsOrbitPowers replacement orbit := by
  intro q i
  exact replacement_fixes_zero

/-- Basis-only arithmetic contracts preserve the actual emitted QPE output. -/
example : (QPE.variableCircuit replacement).lower.matrix.val.mulVec (initial 2 orbit) =
    (QPE.circuit 2 (UnitaryProgram.skip 1)).lower.matrix.val.mulVec (initial 2 orbit) := by
  exact native_variable_output_eq _ _ orbit identity_shifts
    (implementsOrbitPowers_agrees _ _ orbit identity_shifts replacement_implements)

/-- The full measured integer distribution agrees, so every later classical consumer agrees. -/
example : variableGridSampler replacement orbit =
    gridSampler 2 (UnitaryProgram.skip 1) orbit := by
  exact variableGridSampler_eq _ _ orbit identity_shifts
    (implementsOrbitPowers_agrees _ _ orbit identity_shifts replacement_implements)

end SQIRTests.ShorOrbitPowers
