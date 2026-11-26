/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphCertificates.K5Fifteen

/-! # Closed K5 certificate in the 20-wire source register

The certificate leaves form a linear import chain to bound simultaneous heavy kernel work
in cold builds. Separate row lemmas release reduction caches between input generators.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Applications.GraphBenchmarks

private theorem row_0 : generatorCheck 20 5 0 = true := by decide +kernel

private theorem row_1 : generatorCheck 20 5 1 = true := by decide +kernel

private theorem row_2 : generatorCheck 20 5 2 = true := by decide +kernel

private theorem row_3 : generatorCheck 20 5 3 = true := by decide +kernel

private theorem row_4 : generatorCheck 20 5 4 = true := by decide +kernel

private theorem row_5 : generatorCheck 20 5 5 = true := by decide +kernel

private theorem row_6 : generatorCheck 20 5 6 = true := by decide +kernel

private theorem row_7 : generatorCheck 20 5 7 = true := by decide +kernel

private theorem row_8 : generatorCheck 20 5 8 = true := by decide +kernel

private theorem row_9 : generatorCheck 20 5 9 = true := by decide +kernel

private theorem row_10 : generatorCheck 20 5 10 = true := by decide +kernel

private theorem row_11 : generatorCheck 20 5 11 = true := by decide +kernel

private theorem row_12 : generatorCheck 20 5 12 = true := by decide +kernel

private theorem row_13 : generatorCheck 20 5 13 = true := by decide +kernel

private theorem row_14 : generatorCheck 20 5 14 = true := by decide +kernel

private theorem row_15 : generatorCheck 20 5 15 = true := by decide +kernel

private theorem row_16 : generatorCheck 20 5 16 = true := by decide +kernel

private theorem row_17 : generatorCheck 20 5 17 = true := by decide +kernel

private theorem row_18 : generatorCheck 20 5 18 = true := by decide +kernel

private theorem row_19 : generatorCheck 20 5 19 = true := by decide +kernel

/-- Every input X generator, including each spectator, has its exact checked graph image. -/
theorem k5_twenty (q : Fin 20) : generatorCheck 20 5 q = true := by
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
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19

end HeisenbergLogic.Applications.GraphBenchmarks
