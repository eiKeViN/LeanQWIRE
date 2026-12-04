/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Benchmarks
public import HeisenbergLogic.Applications.GraphPropagation

/-! # Closed source graph benchmark certificates

The exact propagation theorem certifies the existing executable Boolean check at every
register width. The certificates retain all input X spectators, including the thirty-wire
source register, without repeating circuit reduction for each concrete family.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.GraphBenchmarks

open Stabilizer Automation

/-- A finite output code checks the actual phased row produced by the Clifford path. -/
def generatorCheck (n k : Nat) (q : Fin n) : Bool :=
  let edges := Benchmarks.completeEdges n k
  decide ((Clifford.forward (graphCircuit edges) (PhasedPauli.atom q .x)).map
    PhasedPauli.code = some (graphGenerator edges q).code)

/-- Exact source-circuit propagation proves the unchanged executable generator check. -/
theorem generatorCheck_eq_true (n k : Nat) (q : Fin n) : generatorCheck n k q = true := by
  simp [generatorCheck, graphCircuit_forward]

theorem generatorCheck_sound {n k : Nat} (q : Fin n)
    (h : generatorCheck n k q = true) :
    Intertwines (graphCircuit (Benchmarks.completeEdges n k))
      (PhasedPauli.atom q .x).matrix (graphGenerator (Benchmarks.completeEdges n k) q).matrix := by
  have he := of_decide_eq_true h
  change (Clifford.forward _ _).map PhasedPauli.code = some _ at he
  cases hf : Clifford.forward (graphCircuit (Benchmarks.completeEdges n k))
      (PhasedPauli.atom q .x) with
  | none => simp [hf] at he
  | some row =>
    have hr : row = graphGenerator (Benchmarks.completeEdges n k) q :=
      PhasedPauli.eq_of_code_eq (Option.some.inj (by simpa [hf] using he))
    exact Clifford.forward_sound (hf.trans (congrArg some hr))

/-- Pointwise checked images imply the entire graph assertion conjunction. -/
theorem triple_of_generatorChecks {n k : Nat}
    (h : ∀ q : Fin n, generatorCheck n k q = true) :
    TripleAll (graphCircuit (Benchmarks.completeEdges n k))
      ((graphInitialRows n).map PhasedPauli.matrix)
      ((graphRows (Benchmarks.completeEdges n k)).map PhasedPauli.matrix) := by
  intro ψ hψ B hB
  rcases List.mem_map.mp hB with ⟨row, hrow, rfl⟩
  rcases List.mem_ofFn.mp hrow with ⟨q, rfl⟩
  apply (generatorCheck_sound q (h q)).sound ψ
  apply hψ
  exact List.mem_map.mpr ⟨PhasedPauli.atom q .x, List.mem_ofFn.mpr ⟨q, rfl⟩, rfl⟩

end HeisenbergLogic.Applications.GraphBenchmarks
