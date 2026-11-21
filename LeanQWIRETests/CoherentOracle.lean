/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Ancilla

/-! # Coherent oracle regression with initialized and asserted scratch

An off-diagonal input is retained across branches with different source assignments and different
initial target values. This detects measuring the source or renormalizing assertion branches.
-/

@[expose] public section

namespace LeanQWIRETests
open LeanQWIRE LeanQWIRE.Oracle

def conjunction : BoolExpr 2 := .and (.var 0) (.var 1)

set_option backward.isDefEq.respectTransparency false in
theorem conjunction_keeps_coherence (mode : Mode) :
    conjunction.oracleCircuit.denote mode
      (Matrix.single ((false, (false, ())), true) ((true, (true, ())), false) 1)
      ((false, (false, ())), true) ((true, (true, ())), true) = 1 := by
  rw [BoolExpr.oracleCircuit_denote]
  rfl

end LeanQWIRETests
