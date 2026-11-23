/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.ProgramOperations

/-! # Freshness through structured adjoints and compositional native control -/

@[expose] public section
namespace SQIRTests.ProgramOperations
open SQIR

/-- The left idle wire becomes position 2 after a nontrivial rename around a coherent control. -/
noncomputable def body (θ φ lam : ℝ) : UnitaryProgram 3 :=
  .rename (Equiv.swap 0 2)
    (.par (.skip 1) (.controlled (.single (0 : Fin 1) θ φ lam)))

theorem body_fresh (θ φ lam : ℝ) : (body θ φ lam).Fresh 2 := by
  simp [body,UnitaryProgram.Fresh,UnitaryProgram.lower,NativeCircuit.control,
    NativeGate.control,nativeCU,NativeCircuit.map,NativeGate.map,
    NativeCircuit.Fresh,NativeGate.Fresh,NativeGate.support]
  decide

/-- Inverting preserves actual wire freshness even across parallel/rename/control structure. -/
theorem adjoint_can_be_controlled (θ φ lam : ℝ) : (body θ φ lam).dagger.Fresh 2 :=
  (UnitaryProgram.fresh_dagger 2 _).mpr (body_fresh θ φ lam)

/-- The constructed inverse of the controlled body has exactly the same amplitudes. -/
theorem inverse_control (θ φ lam : ℝ) :
    ((body θ φ lam).dagger.controlAt 2 (adjoint_can_be_controlled θ φ lam)).matrix =
      ((body θ φ lam).controlAt 2 (body_fresh θ φ lam)).dagger.matrix :=
  UnitaryProgram.controlAt_dagger_matrix 2 _ (body_fresh θ φ lam)

/-- A variable finite iteration can be controlled before or after repetition. -/
theorem repeat_control (θ φ lam : ℝ) (k : Nat) :
    (((body θ φ lam).repeat k).controlAt 2
      ((UnitaryProgram.fresh_repeat 2 _ k).mpr (Or.inr (body_fresh θ φ lam)))).matrix =
        (((body θ φ lam).controlAt 2 (body_fresh θ φ lam)).repeat k).matrix :=
  UnitaryProgram.controlAt_repeat_matrix 2 _ (body_fresh θ φ lam) k

/-- The zero-copy iteration is fresh even when the original one-qubit body uses that position. -/
theorem no_copies_uses_no_wires (θ : ℝ) :
    ((UnitaryProgram.single (0 : Fin 1) θ 0 0).repeat 0).Fresh 0 := by
  simp [UnitaryProgram.repeat,UnitaryProgram.Fresh,UnitaryProgram.lower]

end SQIRTests.ProgramOperations
