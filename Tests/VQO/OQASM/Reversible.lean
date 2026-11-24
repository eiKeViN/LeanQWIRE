/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO

/-! Actual OQASM lowering of arithmetic reused through the reversible adapter. -/

@[expose] public section
namespace Tests.VQO.OQASM
open SQIR SQIR.Shor

private def schema : Fin 1 → Nat := fun _ => 5
private def layout : _root_.VQO.OQASM.Layout schema :=
  _root_.VQO.OQASM.Layout.canonical schema

private def arithmetic : _root_.VQO.CLArith.AdderLayout 5 2 :=
  ⟨4, ![2,0], ![3,1]⟩

private theorem arithmetic_valid : arithmetic.Valid := by decide

/-- A permuted physical ripple adder is compiled from an actual OQASM expression. -/
example :
    (_root_.VQO.OQASM.Reversible.compile layout
      (_root_.VQO.CLArith.adder01 arithmetic) (_root_.VQO.CLArith.adder01_valid _ arithmetic_valid)).gates.realize.matrix =
    ((_root_.VQO.CLArith.adder01 arithmetic).compileSymbolic
      (_root_.VQO.CLArith.adder01_valid _ arithmetic_valid)).realize.matrix :=
  _root_.VQO.OQASM.Reversible.compile_matrix layout _ _

/-- Arbitrary retained scalar phases are part of the source-to-actual-compiler theorem. -/
example (x : Register 5) (phases : _root_.VQO.OQASM.Pos schema → _root_.VQO.OQASM.Phase 4) :
    (_root_.VQO.OQASM.Reversible.compile layout
      (_root_.VQO.CLArith.adder01 arithmetic) (_root_.VQO.CLArith.adder01_valid _ arithmetic_valid)).gates.realize.matrix.val.mulVec
        (_root_.VQO.OQASM.State.denote layout (_root_.VQO.OQASM.State.ofBits layout x phases)) =
      _root_.VQO.OQASM.State.denote layout (_root_.VQO.OQASM.State.ofBits layout
        ((_root_.VQO.CLArith.adder01 arithmetic).eval x) phases) :=
  _root_.VQO.OQASM.Reversible.compile_sound layout _ _ x phases

end Tests.VQO.OQASM
