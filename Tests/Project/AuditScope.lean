/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

/-! Module selection shared by the axiom audit and its coverage reporter.

Generated from lakefile.toml by scripts.sync_project_audit; do not edit manually.
-/

namespace Tests.Project

public def isAuditedModule (moduleName : Lean.Name) : Bool :=
  #[`ForMathlib, `ForPhyslib, `HeisenbergLogic, `QWIRE, `SQIR, `TensorLean, `Tests, `VOQC, `VQO, `ViCAR, `VyZX].any
    (·.isPrefixOf moduleName)

end Tests.Project
