/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphPropagation.CZ

/-! # Width-independent graph-circuit execution from the local Clifford rules -/

@[expose] public section

namespace HeisenbergLogic.Applications

open Stabilizer Automation

variable {n : Nat}

private theorem local_controlledZ (a b : Fin n) (hab : a ≠ b) (r : PhasedPauli n) :
    CliffordLocal.forward (controlledZ a b hab) r =
      some (CliffordLocal.hadamard b (CliffordLocal.cnot a b (CliffordLocal.hadamard b r))) := by
  simp [controlledZ, CliffordLocal.forward, CliffordLocal.forwardGate,
    CliffordLocal.update, Clifford.supported]

/-- Continue an arbitrary source edge list from the exact generator of a processed prefix.
No condition on register width, vertex ordering, or absence of repeated edges is needed. -/
theorem graphCircuit_local_forward_from (processed remaining : List (Edge n)) (v : Fin n) :
    CliffordLocal.forward (graphCircuit remaining) (graphGenerator processed v) =
      some (graphGenerator (processed ++ remaining) v) := by
  induction remaining generalizing processed with
  | nil => simp [graphCircuit, CliffordLocal.forward]
  | cons e es ih =>
    have circuit : graphCircuit (e :: es) =
        controlledZ e.val.1 e.val.2 e.property ++ graphCircuit es := by
      simp [graphCircuit]
    rw [circuit, CliffordLocal.forward_append, local_controlledZ,
      graphGenerator_controlledZ_local]
    simpa only [Option.bind_some, List.append_assoc, List.singleton_append] using
      ih (processed ++ [e])

/-- Every input X generator has its exact graph image for an arbitrary source edge list. -/
theorem graphCircuit_local_forward (edges : List (Edge n)) (v : Fin n) :
    CliffordLocal.forward (graphCircuit edges) (PhasedPauli.atom v .x) =
      some (graphGenerator edges v) := by
  simpa only [graphGenerator_nil, List.nil_append] using
    graphCircuit_local_forward_from [] edges v

end HeisenbergLogic.Applications
