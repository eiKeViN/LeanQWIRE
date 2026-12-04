/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphCertificates.K9Ten

/-! # Closed K10 certificate in the ten-wire source register

The certificate leaves form a linear import chain to bound simultaneous heavy kernel work
in cold builds. Separate row lemmas isolate each checked input generator.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.GraphBenchmarks

/-- Every input X generator has its exact checked graph image. -/
theorem k10_ten (q : Fin 10) : generatorCheck 10 10 q = true :=
  generatorCheck_eq_true 10 10 q

end HeisenbergLogic.Applications.GraphBenchmarks
