/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphPropagation.Execution
public import HeisenbergLogic.Automation.CliffordLocal

/-!
# Exact graph-circuit propagation at every source register width

The local finite-site execution theorem transfers through the proved equality with the
reference Clifford executor. Consequently this establishes an actual reference execution
result, including phase, all spectators, repeated edges, and arbitrary edge-list order.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open Stabilizer Automation

variable {n : Nat}

/-- Exact reference execution from any previously processed graph prefix. -/
theorem graphCircuit_forward_from (processed remaining : List (Edge n)) (v : Fin n) :
    Clifford.forward (graphCircuit remaining) (graphGenerator processed v) =
      some (graphGenerator (processed ++ remaining) v) :=
  (CliffordLocal.forward_eq _ _).symm.trans
    (graphCircuit_local_forward_from processed remaining v)

/-- Every source input X generator has its exact computed graph image at arbitrary width. -/
theorem graphCircuit_forward (edges : List (Edge n)) (v : Fin n) :
    Clifford.forward (graphCircuit edges) (PhasedPauli.atom v .x) =
      some (graphGenerator edges v) :=
  (CliffordLocal.forward_eq _ _).symm.trans (graphCircuit_local_forward edges v)

end HeisenbergLogic.Applications
