/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphCertificates.K5Ten
public import HeisenbergLogic.Applications.GraphCertificates.K6Ten
public import HeisenbergLogic.Applications.GraphCertificates.K7Ten
public import HeisenbergLogic.Applications.GraphCertificates.K8Ten
public import HeisenbergLogic.Applications.GraphCertificates.K9Ten
public import HeisenbergLogic.Applications.GraphCertificates.K10Ten
public import HeisenbergLogic.Applications.GraphCertificates.K5Five
public import HeisenbergLogic.Applications.GraphCertificates.K5Fifteen
public import HeisenbergLogic.Applications.GraphCertificates.K5Twenty
public import HeisenbergLogic.Applications.GraphCertificates.K5TwentyFive
public import HeisenbergLogic.Applications.GraphCertificates.K5Thirty

/-! # Closed source graph benchmark families

All twelve entries from the two source graph benchmark files have complete checked generator
images and conjunction-level SQIR circuit specifications. The repeated K5/ten-wire entry shares
one certificate. Independent source-size leaves keep each proof evaluation bounded.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.GraphBenchmarks

open Stabilizer

/-- Every complete-graph size from the source's ten-wire benchmark has a closed theorem. -/
theorem completeTen_certified (k : Nat) (hk : k ∈ Benchmarks.graphVertexCounts) :
    TripleAll (graphCircuit (Benchmarks.completeEdges 10 k))
      ((graphInitialRows 10).map PhasedPauli.matrix)
      ((graphRows (Benchmarks.completeEdges 10 k)).map PhasedPauli.matrix) := by
  simp [Benchmarks.graphVertexCounts] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact triple_of_generatorChecks k5_ten
  · exact triple_of_generatorChecks k6_ten
  · exact triple_of_generatorChecks k7_ten
  · exact triple_of_generatorChecks k8_ten
  · exact triple_of_generatorChecks k9_ten
  · exact triple_of_generatorChecks k10_ten

/-- Every source K5 register size is certified, including the thirty-wire spectator case. -/
theorem fiveWithSpectators_certified (n : Nat) (hn : n ∈ Benchmarks.graphRegisterWidths) :
    TripleAll (graphCircuit (Benchmarks.completeEdges n 5))
      ((graphInitialRows n).map PhasedPauli.matrix)
      ((graphRows (Benchmarks.completeEdges n 5)).map PhasedPauli.matrix) := by
  simp [Benchmarks.graphRegisterWidths] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact triple_of_generatorChecks k5_five
  · exact triple_of_generatorChecks k5_ten
  · exact triple_of_generatorChecks k5_fifteen
  · exact triple_of_generatorChecks k5_twenty
  · exact triple_of_generatorChecks k5_twentyfive
  · exact triple_of_generatorChecks k5_thirty

end HeisenbergLogic.Applications.GraphBenchmarks
