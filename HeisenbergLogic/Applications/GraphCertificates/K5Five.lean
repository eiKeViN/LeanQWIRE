/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphCertificates.K10Ten

/-! # Closed K5 certificate in the 5-wire source register

The certificate leaves form a linear import chain to bound simultaneous heavy kernel work
in cold builds. Separate row lemmas release reduction caches between input generators.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Applications.GraphBenchmarks

private theorem row_0 : generatorCheck 5 5 0 = true := by decide +kernel

private theorem row_1 : generatorCheck 5 5 1 = true := by decide +kernel

private theorem row_2 : generatorCheck 5 5 2 = true := by decide +kernel

private theorem row_3 : generatorCheck 5 5 3 = true := by decide +kernel

private theorem row_4 : generatorCheck 5 5 4 = true := by decide +kernel

/-- Every input X generator, including each spectator, has its exact checked graph image. -/
theorem k5_five (q : Fin 5) : generatorCheck 5 5 q = true := by
  fin_cases q
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4

end HeisenbergLogic.Applications.GraphBenchmarks
