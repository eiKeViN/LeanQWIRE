/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.PQASM.TypeCheck
import VQO.PQASM.SourceSoundness

/-! Literal source typing, invariant preservation and the native semantic bridge. -/

open VQO VQO.PQASM
namespace Tests.VQO.PQASMCore

private def sizes : Fin 1 → Nat := fun _ => 2
private def p0 : Pos sizes := ⟨0, ⟨0, by decide⟩⟩
private def p1 : Pos sizes := ⟨0, ⟨1, by decide⟩⟩
private def initial : ModeEnv 1 := fun _ => .nor
private def final : ModeEnv 1 := fun _ => .had 1

private def prefixCircuit : Expr sizes := .seq (.h p0) (.seq (.oqasm (.rz 2 p0)) (.h p1))

private theorem prefixCircuit_typed : Typed sizes initial prefixCircuit final :=
  Expr.inferMode_sound (by decide)

private theorem zero_invariant : State.Invariant initial (OQASM.State.zero (k := 4) (sizes := sizes)) := by
  constructor
  · intro p; rfl
  · intro x b hm; cases hm

private theorem initial_wellFormed : initial.WellFormed 4 sizes := by
  constructor <;> intro x b hm <;> cases hm

example : prefixCircuit.inverse.inverse = prefixCircuit := Expr.inverse_inverse prefixCircuit
example : prefixCircuit.WellFormed := by decide
example : prefixCircuit.Precise 4 := by decide

/-- RZ on a Had prefix does not prevent the next increasing source H. -/
example : State.Invariant final (prefixCircuit.eval (OQASM.State.zero (k := 4) (sizes := sizes))) :=
  prefixCircuit_typed.eval_invariant _ initial_wellFormed (by decide) zero_invariant

/-- Source derivations produce all native hypotheses with no assumed subcircuit equality. -/
example (L : OQASM.Layout sizes) :
    ((prefixCircuit_typed.ready _ initial_wellFormed (by decide) zero_invariant).compile L).gates.realize.matrix.val.mulVec
      (OQASM.State.denote L (OQASM.State.zero (k := 4) (sizes := sizes))) =
    OQASM.State.denote
      ((prefixCircuit_typed.ready _ initial_wellFormed (by decide) zero_invariant).compile L).layoutOut
      (prefixCircuit.eval (OQASM.State.zero (k := 4) (sizes := sizes))) :=
  (prefixCircuit_typed.ready _ initial_wellFormed (by decide) zero_invariant).compile_sound L

/-- Had rotations are standalone PQASM rules, not additional embedded OQASM rules. -/
example : OQExpr.inferMode (fun _ : Fin 1 => .had 0) (.rz 2 p0) = none := by decide
example : Expr.inferMode (fun _ : Fin 1 => .had 0) (.oqasm (.rz 2 p0)) =
    some (fun _ => .had 0) := by decide

/-- A coherent control is classified by its register, even when its own offset is Nor. -/
example : Expr.inferMode (fun _ : Fin 1 => .had 0)
    (.oqasm (.cu p1 (.rz 2 p0))) = none := by decide
example : ¬ ∃ out, Typed sizes (fun _ => .had 0) (.oqasm (.cu p1 (.rz 2 p0))) out :=
  Expr.inferMode_eq_none_iff.mp (by decide)

/-- The literal source requires H in increasing prefixCircuit order. -/
example : Expr.inferMode initial (.h p1) = none := by decide
example : Expr.inferMode (fun _ : Fin 1 => .had 0) (.h p0) = none := by decide

private def twoSizes : Fin 2 → Nat := fun _ => 2
private def spectatorModes : ModeEnv 2 := fun x => if x = 0 then .had 1 else .nor
private def other : Pos twoSizes := ⟨1, ⟨0, by decide⟩⟩

/-- Had spectators are retained literally by embedded OQASM typing. -/
example : OQTyped twoSizes spectatorModes (.x other) spectatorModes :=
  OQExpr.inferMode_sound (by decide)

#print axioms VQO.PQASM.Expr.inferMode_sound
#print axioms VQO.PQASM.Expr.inferMode_complete
#print axioms VQO.PQASM.OQTyped.eval_invariant
#print axioms VQO.PQASM.Typed.eval_invariant
#print axioms VQO.PQASM.Typed.ready
#print axioms VQO.PQASM.Typed.compile_correct

end Tests.VQO.PQASMCore
