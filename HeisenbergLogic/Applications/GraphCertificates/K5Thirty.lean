/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphCertificates.K5TwentyFive

/-! # Closed K5 certificate in the 30-wire source register

The certificate instantiates exact graph propagation for every source generator, including
all spectator coordinates. Its executable Boolean statement is unchanged.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.GraphBenchmarks

/-- Every input X generator, including each spectator, has its exact checked graph image. -/
theorem k5_thirty (q : Fin 30) : generatorCheck 30 5 q = true :=
  generatorCheck_eq_true 30 5 q

end HeisenbergLogic.Applications.GraphBenchmarks
