/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import QWIRE
import SQIR
import VOQC
import VQO
import HeisenbergLogic
import Tests.QWIRE
import Tests.SQIR
import Tests.VOQC
import Tests.VQO
import Tests.HeisenbergLogic
public meta import Tests.Project.AuditScope
import Lean.Util.CollectAxioms

/-! # Transitive axiom audit of imported project declarations -/

open Lean Elab Command in
public meta def Tests.Project.auditEnvironment : CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked : Nat := 0
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if Tests.Project.isAuditedModule moduleName then
        let axioms ← Lean.collectAxioms n
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {n} ({moduleName})"
        checked := checked + 1
  if checked = 0 then throwError "Project axiom audit found no declarations"
  logInfo m!"Checked {checked} imported project declarations: only propext, Classical.choice, Quot.sound"

run_cmd Tests.Project.auditEnvironment
