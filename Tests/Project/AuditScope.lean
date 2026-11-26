/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

/-! Module selection shared by the axiom audit and its coverage reporter. -/

namespace Tests.Project

public def isAuditedModule (moduleName : Lean.Name) : Bool :=
  #[`QWIRE, `SQIR, `VOQC, `VQO, `HeisenbergLogic, `Tests, `ForMathlib, `ForPhyslib, `ForCSlib].any
    (·.isPrefixOf moduleName)

end Tests.Project
