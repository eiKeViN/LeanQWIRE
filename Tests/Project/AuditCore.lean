/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Tests.Project.AuditScope
import all Lean.Util.CollectAxioms

/-! Shared transitive axiom checking, without importing implementation or regression roots. -/

open Lean Elab Command in
public meta def Tests.Project.auditEnvironment : CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let declarations := env.constants.toList.toArray.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    let moduleName := env.header.moduleNames[idx.toNat]!
    if Tests.Project.isAuditedModule moduleName then some (n, moduleName) else none
  let entries := Lean.exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  -- Match Lean's native export loop: share the traversal cache across declarations.
  -- Calling `collectAxioms` separately repeats private dependency traversals in legacy imports.
  -- The environment, imported axiom entries and selected declarations are unchanged.
  let collected := Lean.CollectAxioms.runM (env.setExporting false) do
    declarations.mapM fun (n, _) => Lean.CollectAxioms.collectAndGet entries.find? n
  let mut checked : Nat := 0
  for (n, moduleName) in declarations, axioms in collected do
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n} ({moduleName})"
    checked := checked + 1
  if checked = 0 then throwError "Project axiom audit found no declarations"
  logInfo m!"Checked {checked} imported project declarations: only propext, Classical.choice, Quot.sound"
