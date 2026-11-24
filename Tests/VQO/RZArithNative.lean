/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.RZArith.RawModular
import VQO.RZArith.Checked
import VQO.RZArith.Word
import Mathlib.Data.Fin.Rev

/-! # Actual Fourier arithmetic compilation with mixed spectator phases -/

namespace VQOTests.RZArithNative
open VQO VQO.OQASM

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

private def sizes : Fin 3 → Nat := ![2, 1, 1]
private def environment : ModeEnv 3 := ![.nor, .nor, .phi 1]

private def program : RZArith.Raw.Expr :=
  RZArith.Raw.sequence [.rev 0, .qft 0 2,
    RZArith.Raw.one_cu_adder 0 2 (1, 0) (RZArith.Raw.nat2fb 3),
    .rqft 0 2, .rev 0]

private def certificate : RZArith.Raw.Checked sizes environment program :=
  (program.check sizes environment).get (by decide)

/-- Reverse all physical positions, including the coherent spectator. -/
private def placement : Layout sizes := (Layout.canonical sizes).trans Fin.revPerm

private def source (control : Bool) : State 5 sizes := fun p =>
  if p.1 = 2 then .phi (p.2.val + 7 : Nat) (Phase.dyadic 5 1)
  else .nor (if p.1 = 0 then p.2.val = 0 else control)
    (3 * p.1.val + p.2.val + 1 : Nat)

private theorem environment_wellFormed : environment.WellFormed 5 sizes := by
  intro x b h
  fin_cases x <;> simp [environment] at h
  subst b
  decide

private theorem source_invariant (control : Bool) : State.Invariant environment (source control) := by
  constructor
  · intro p
    rcases p with ⟨x, i⟩
    fin_cases x <;> simp [environment, source]
  · intro x b h
    fin_cases x <;> simp [environment] at h
    subst b
    refine ⟨fun _ => true, ?_⟩
    intro i
    fin_cases i
    change Phase.dyadic 5 1 = qftPhase 1 (fun _ : Fin 1 => true) (0 : Fin 1)
    decide

/-- This is the actual compiler's gate count, including controlled rotations. -/
example : (certificate.compile placement).gates.length = 32 := by decide

example : (certificate.compile placement).layoutOut = placement := by decide

/-- Complete symbolic evaluation preserves the control, spectator and every
local scalar phase, for both branches of the real controlled adder. -/
private theorem symbolic_result (control : Bool) :
    certificate.expr.eval (source control) =
      RZArith.putNormalLE (source control) 0 (if control then 0 else 1) := by
  cases control <;> decide

/-- The literal checked program's actual native list implements addition of
three to a two-bit word, with wraparound, nonzero scalar phases and a coherent
Fourier spectator on a noncanonical physical placement. -/
example (control : Bool) :
    (certificate.compile placement).gates.realize.matrix.val.mulVec
        (State.denote placement (source control)) =
      State.denote (certificate.compile placement).layoutOut
        (RZArith.putNormalLE (source control) 0 (if control then 0 else 1)) := by
  rw [certificate.compile_sound (by decide) environment_wellFormed
    (source control) (source_invariant control) placement, symbolic_result]

end VQOTests.RZArithNative
