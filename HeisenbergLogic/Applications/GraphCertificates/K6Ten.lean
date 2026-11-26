/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphCertificates.K5Ten

/-! # Closed K6 certificate in the 10-wire source register

The certificate leaves form a linear import chain to bound simultaneous heavy kernel work
in cold builds. Separate row lemmas release reduction caches between input generators.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Applications.GraphBenchmarks

private theorem row_0 : generatorCheck 10 6 0 = true := by decide +kernel

private theorem row_1 : generatorCheck 10 6 1 = true := by decide +kernel

private theorem row_2 : generatorCheck 10 6 2 = true := by decide +kernel

private theorem row_3 : generatorCheck 10 6 3 = true := by decide +kernel

private theorem row_4 : generatorCheck 10 6 4 = true := by decide +kernel

private theorem row_5 : generatorCheck 10 6 5 = true := by decide +kernel

private theorem row_6 : generatorCheck 10 6 6 = true := by decide +kernel

private theorem row_7 : generatorCheck 10 6 7 = true := by decide +kernel

private theorem row_8 : generatorCheck 10 6 8 = true := by decide +kernel

private theorem row_9 : generatorCheck 10 6 9 = true := by decide +kernel

/-- Every input X generator, including each spectator, has its exact checked graph image. -/
theorem k6_ten (q : Fin 10) : generatorCheck 10 6 q = true := by
  fin_cases q
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9

end HeisenbergLogic.Applications.GraphBenchmarks
