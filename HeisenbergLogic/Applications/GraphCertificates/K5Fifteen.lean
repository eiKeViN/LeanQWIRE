/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphCertificates.K5Five

/-! # Closed K5 certificate in the 15-wire source register

The certificate instantiates exact graph propagation for every source generator, including
all spectator coordinates. Its executable Boolean statement is unchanged.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.GraphBenchmarks

/-- Every input X generator, including each spectator, has its exact checked graph image. -/
theorem k5_fifteen (q : Fin 15) : generatorCheck 15 5 q = true :=
  generatorCheck_eq_true 15 5 q

end HeisenbergLogic.Applications.GraphBenchmarks
