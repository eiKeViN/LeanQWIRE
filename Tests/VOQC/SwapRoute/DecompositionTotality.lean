/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.SwapRoute.DecompositionTotality

/-! # Actual decomposition and cleanup totality checks

Directed and reverse CNOT, both SWAP orientations, missing edges, first-touch cleanup and cascade
are computed on genuine mapping instruction lists. The generic existence test has no assumed
successful-result certificate.
-/

@[expose] public section
namespace VOQCTests.MappingDecompositionTotality
open VOQC SQIR

 def forward : ConnectivityGraph 3 := ⟨fun a b => decide (a.val+1=b.val)⟩
 def bidirectional : ConnectivityGraph 3 := ConnectivityGraph.line 3

 def shape {n} : MapGate Unit n → Nat × Nat × Nat
  | .single _ q => (0,q.val,q.val)
  | .cx a b _ => (1,a.val,b.val)
  | .swap a b _ => (2,a.val,b.val)

 def digest {n} (c : MapCircuit Unit n) := List.map shape c

 theorem direct_cnot : (orientCx forward () 0 1 (by decide)).map digest=
    some [(1,0,1)] := by decide +kernel

 theorem reverse_cnot : (orientCx forward () 1 0 (by decide)).map digest=
    some [(0,1,1),(0,0,0),(1,0,1),(0,1,1),(0,0,0)] := by decide +kernel

 theorem bidirectional_swap :
    (decomposeMappingGate bidirectional () (.swap 0 1 (by decide))).map digest=
      some [(1,0,1),(1,1,0),(1,0,1)] := by decide +kernel

 theorem unidirectional_swap :
    (decomposeMappingGate forward () (.swap 0 1 (by decide))).map digest=
      some [(1,0,1),(0,1,1),(0,0,0),(1,0,1),(0,1,1),(0,0,0),(1,0,1)] := by decide +kernel

 theorem reversed_unidirectional_swap :
    (decomposeMappingGate forward () (.swap 1 0 (by decide))).map digest=
      some [(1,0,1),(0,1,1),(0,0,0),(1,0,1),(0,1,1),(0,0,0),(1,0,1)] := by decide +kernel

 theorem missing_edges_rejected :
    (decomposeMappingGate forward () (.cx 0 2 (by decide))).isSome=false ∧
    (decomposeMappingGate forward () (.swap 0 2 (by decide))).isSome=false := by decide +kernel

 def gapped : MapCircuit Unit 3 :=
  [.cx 0 1 (by decide),.single () 2,.swap 1 0 (by decide)]

 theorem gapped_valid : checkUndirected forward gapped=true := by decide +kernel

 theorem cleanup_reverses_edge : digest (cancelCnotsWithSwaps gapped)=
    [(0,2,2),(1,1,0),(1,0,1)] := by decide +kernel

 theorem gapped_cleanup_valid : RespectsUndirected forward (cancelCnotsWithSwaps gapped) :=
  cancelCnotsWithSwaps_respectsUndirected forward gapped ((checkUndirected_iff _ _).mp gapped_valid)

 theorem complete_pipeline_computed : (decomposeSwapsAndCnots forward () gapped).map digest=
    some [(0,2,2),(0,1,1),(0,0,0),(1,0,1),(0,1,1),(0,0,0),(1,0,1)] := by decide +kernel

 def cascade : MapCircuit Unit 3 :=
  [.cx 0 1 (by decide),.single () 2,.cx 0 1 (by decide),
    .swap 0 1 (by decide),.swap 1 0 (by decide)]

 theorem cascading_cleanup : digest (cancelCnotsWithSwaps cascade)=[(0,2,2)] := by decide +kernel

/-- Existence is derived for every valid input; no caller-supplied success equation is required. -/
theorem universal_computed_success {U : Type} {n} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeSwapsAndCnots graph hadamard input=some out :=
  decomposeSwapsAndCnots_exists graph hadamard input hu

 theorem exact_total_contract {U : Type} {n} (graph : ConnectivityGraph n) (hadamard : U)
    (eval : U → Matrix.unitaryGroup Bool ℂ) (hH : eval hadamard=qubitUnitary Qubit.H)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeSwapsAndCnots graph hadamard input=some out ∧
      out.matrix eval=input.matrix eval ∧ RespectsDirected graph out :=
  decomposeSwapsAndCnots_total eval hadamard hH graph input hu

 theorem zero_width : decomposeSwapsAndCnots (ConnectivityGraph.allToAll 0) ()
    ([] : MapCircuit Unit 0)=some [] := rfl

end VOQCTests.MappingDecompositionTotality
