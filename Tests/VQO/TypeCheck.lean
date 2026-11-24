/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OQASM.TypeCheck

/-! # Executable source-mode checks, including invalid coherent controls -/

namespace VQOTests.TypeCheck
open VQO.OQASM

private def sizes : Fin 2 → Nat := fun reg => if reg = 0 then 2 else 1
private def target : Fin 2 := 0
private def other : Fin 2 := 1
private def first : Pos sizes := ⟨target, ⟨0, by decide⟩⟩
private def control : Pos sizes := ⟨other, ⟨0, by decide⟩⟩
private def normal : ModeEnv 2 := fun _ => .nor
private def fourier : ModeEnv 2 := Function.update normal target (.phi 2)

private def addOne : Expr sizes :=
  .seq (.qft target 2) (.seq (.sr 1 target) (.rqft target 2))

/-- A Fourier arithmetic block closes the normal-to-Fourier-to-normal modes. -/
example : addOne.inferMode normal = some normal := by decide

example : Typed sizes normal addOne normal := Expr.inferMode_sound (by decide)

/-- Mode inference records the full intermediate environment. -/
example : (Expr.qft target 2 : Expr sizes).inferMode normal = some fourier := by decide

/-- A series needs Phi mode and must stay below the prefix bound. -/
example : (Expr.sr 1 target : Expr sizes).inferMode normal = none := by decide
example : (Expr.srr 2 target : Expr sizes).inferMode fourier = none := by decide

/-- An inverse Fourier transform must match the current prefix, not just its width. -/
example : (Expr.rqft target 1 : Expr sizes).inferMode fourier = none := by decide
example : (Expr.qft target 3 : Expr sizes).inferMode normal = none := by decide

private def selfControl : Expr sizes := .cu first (.x first)
private def movingControl : Expr sizes := .cu control (.lshift target)
private def openModeControl : Expr sizes := .cu control (.qft target 2)
private def phiControl : Expr sizes := .seq (.qft other 1) (.cu control (.x first))

/-- These failures distinguish aliasing, layout movement, open modes and Phi controls. -/
example : selfControl.inferMode normal = none := by decide
example : movingControl.inferMode normal = none := by decide
example : openModeControl.inferMode normal = none := by decide
example : phiControl.inferMode normal = none := by decide

/-- Checker completeness turns a concrete rejection into an impossibility theorem. -/
example : ¬ ∃ out, Typed sizes normal phiControl out :=
  Expr.inferMode_eq_none_iff.mp (by decide)

private def closedControl : Expr sizes := .cu control addOne
private def closedLayout : Expr sizes :=
  .cu control (.seq (.lshift target) (.rshift target))

/-- Both Fourier modes and virtual layouts may change inside a closed control body. -/
example : closedControl.inferMode normal = some normal := by decide
example : closedLayout.inferMode normal = some normal := by decide
example : Typed sizes normal closedControl normal := Expr.inferMode_sound (by decide)

/-- Well-formedness and conservative precision remain independently decidable. -/
example : addOne.WellFormed := by decide
example : addOne.Precise 3 := by decide
example : ¬ addOne.Precise 2 := by decide

private def emptySizes : Fin 1 → Nat := fun _ => 0
private def emptyQft : Expr emptySizes := .qft 0 0

/-- Typing alone does not assert the positive-width compiler contract. -/
example : emptyQft.inferMode (fun _ => .nor) = some (fun _ => .phi 0) := by decide
example : ¬ emptyQft.WellFormed := by decide

end VQOTests.TypeCheck
