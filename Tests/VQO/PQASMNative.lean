/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.PQASM.Correctness

/-! # Native PQASM semantics with mixed spectators and checked inverse domains -/

namespace VQOTests.PQASMNative
open SQIR SQIR.Shor VQO VQO.PQASM
set_option backward.isDefEq.respectTransparency false

private def sizes : Fin 2 → Nat := fun x => if x = 0 then 2 else 1
private def first : Pos sizes := ⟨0, ⟨0, by decide⟩⟩
private def second : Pos sizes := ⟨0, ⟨1, by decide⟩⟩
private def spectator : Pos sizes := ⟨1, ⟨0, by decide⟩⟩
private def placement : OQASM.Layout sizes := (OQASM.Layout.canonical sizes).trans
  (Equiv.swap (⟨0, by decide⟩ : Fin (OQASM.width sizes)) ⟨2, by decide⟩)

/-- The spectator has an arbitrary relative phase and every factor has scalar phase. -/
private def source : State 4 sizes := fun p =>
  if p = spectator then .phi 3 5 else .nor true 2

private def pair : Expr sizes := .seq (.h first) (.h first)
private def afterFirst : State 4 sizes := (Expr.h first).eval source

example : (Compiler.compile placement (.h first)).map (fun out => out.gates) =
    some [.single (placement first) (1/2) 0 1] := rfl

example : afterFirst spectator = .phi 3 5 := by decide
example : afterFirst first = .phi 2 8 := by decide
example : Domain.check (.h first) source = true := by decide
example : Domain.check pair source = true := by decide
example : pair.eval source = source := by
  funext p
  simp only [pair, Expr.eval]
  by_cases hp : p = first
  · subst p
    have hs : source first = .nor true 2 := by decide
    simp [hs, OQASM.State.hadamard_nor_inverse (by decide : 0 < 4)]
  · simp [hp]

/-- Exact vector soundness retains a nonclassical spectator on a noncanonical layout. -/
example : ((Domain.check_sound (e := pair) (s := source) (by decide)).compile placement).gates.realize.matrix.val.mulVec
    (OQASM.State.denote placement source) =
    OQASM.State.denote
      ((Domain.check_sound (e := pair) (s := source) (by decide)).compile placement).layoutOut
      (pair.eval source) := by
  exact (Domain.check_sound (e := pair) (s := source) (by decide)).compile_sound placement

/-- A genuinely non-Boolean equatorial phase is rejected by explicit H. -/
private def arbitraryPhi : State 4 sizes := fun _ => .phi 7 4
example : Domain.check (.h first) arbitraryPhi = false := by decide
example : Domain.check (.h first) (k := 0) (OQASM.State.zero : State 0 sizes) = false := by decide

/-- Embedded rotations work on mixed values and preserve spectators. -/
private def controlledPhase : Expr sizes := .seq (.h first)
  (.oqasm (.cu second (.rz 3 first)))
example : Domain.check controlledPhase source = true := by decide
example : (Compiler.compile placement controlledPhase).map (fun out => out.gates.length) =
    some 7 := by decide

/-- Virtual placement updates affect the next emitted H operand. -/
example : (Compiler.compile placement (.seq (.oqasm (.lshift 0)) (.h first))).map
    (fun out => out.gates) = some [.single (placement second) (1/2) 0 1] := by
  have hp : (placement.lshift 0) first = placement second := by decide
  simp [Compiler.compile, OQASM.Compiler.compile, hp, SymbolicQPE.hadamard]

private def fourierProgram : Expr sizes := .seq (.oqasm (.qft 0 2))
  (.seq (.oqasm (.sr 1 0)) (.oqasm (.rqft 0 2)))

/-- RQFT accepts the decoded and re-encoded suffix word after a series rotation. -/
example : Domain.check fourierProgram source = true := by decide
example : (Compiler.compile placement fourierProgram).isSome = true := by decide

/-- Arbitrary Phi products are rejected by RQFT when their suffixes disagree. -/
example : Domain.check (.oqasm (.rqft 0 2)) arbitraryPhi = false := by decide

/-- The source domain also rejects unsafe control support and layout changes. -/
example : Domain.check (.oqasm (.cu first (.x first))) source = false := by decide
example : Domain.check (.oqasm (.cu spectator (.x first))) source = false := by decide
example : Domain.check (.oqasm (.cu second (.lshift 0))) source = false := by decide

end VQOTests.PQASMNative
