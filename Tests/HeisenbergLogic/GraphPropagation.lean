/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import HeisenbergLogic.Applications.GraphPropagation
import HeisenbergLogic.Applications.GraphCertificates.Basic

/-! # Independent clients of width-independent source graph propagation -/

namespace HeisenbergLogic.Tests.GraphPropagation

open Stabilizer Automation Applications

example {n : Nat} (v : Fin n) :
    Clifford.forward (graphCircuit []) (PhasedPauli.atom v .x) =
      some (PhasedPauli.atom v .x) := by
  simpa using graphCircuit_forward [] v

/-- Reversing an edge does not change incidence, and the extra pair cancels exactly. -/
private def reversedPair : List (Edge 4) :=
  [⟨(2, 0), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(3, 1), by decide⟩]

example : (Clifford.forward (graphCircuit reversedPair)
    (PhasedPauli.atom (0 : Fin 4) .x)).map PhasedPauli.code =
      some (0, [.x, .i, .z, .i]) := by
  rw [graphCircuit_forward]
  decide +kernel

example : (Clifford.forward (graphCircuit reversedPair)
    (PhasedPauli.atom (1 : Fin 4) .x)).map PhasedPauli.code =
      some ((PhasedPauli.atom (1 : Fin 4) .x).code) := by
  rw [graphCircuit_forward]
  decide +kernel

private def repeated : List (Edge 3) :=
  [⟨(0, 2), by decide⟩, ⟨(0, 2), by decide⟩]

example : (Clifford.forward (graphCircuit repeated)
    (PhasedPauli.atom (0 : Fin 3) .x)).map PhasedPauli.code =
      some ((PhasedPauli.atom (0 : Fin 3) .x).code) := by
  rw [graphCircuit_forward]
  decide +kernel

private def disjoint : List (Edge 4) :=
  [⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩]

example : (Clifford.forward (graphCircuit disjoint)
    (PhasedPauli.atom (2 : Fin 4) .x)).map PhasedPauli.code =
      some (0, [.i, .i, .x, .z]) := by
  rw [graphCircuit_forward]
  decide +kernel

/-- A wide-register spectator retains its X assertion and full phase. -/
private def narrowInForty : List (Edge 40) := [⟨(0, 1), by decide⟩]

example : (Clifford.forward (graphCircuit narrowInForty)
    (PhasedPauli.atom (39 : Fin 40) .x)).map PhasedPauli.code =
      some ((PhasedPauli.atom (39 : Fin 40) .x).code) := by
  rw [graphCircuit_forward]
  decide +kernel

/-- Source benchmark checkers retain their original executable Boolean conclusion. -/
example (n k : Nat) (v : Fin n) : GraphBenchmarks.generatorCheck n k v = true :=
  GraphBenchmarks.generatorCheck_eq_true n k v

/-- A proof can resume from a processed prefix without evaluating the prefix again. -/
example {n : Nat} (processed remaining : List (Edge n)) (v : Fin n) :
    Clifford.forward (graphCircuit remaining) (graphGenerator processed v) =
      some (graphGenerator (processed ++ remaining) v) :=
  graphCircuit_forward_from processed remaining v

end HeisenbergLogic.Tests.GraphPropagation
