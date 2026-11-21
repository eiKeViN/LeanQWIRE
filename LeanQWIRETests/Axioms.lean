/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQWIRETests.Semantics
import LeanQWIRETests.SourceSymmetry
import LeanQWIRE.Frontend.Regression
import LeanQWIRETests.OracleArithmetic
import LeanQWIRETests.BooleanOracle
import LeanQWIRETests.CoherentControl
import LeanQWIRETests.CoherentOracle
import LeanQWIRETests.Amplitude
import LeanQWIRETests.DeutschJozsaShare
import Lean.Util.CollectAxioms

/-! # Check transitive axiom dependencies of all imported project declarations -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots := #[`LeanQWIRE, `LeanQWIRETests, `ForMathlib, `ForPhyslib, `ForCSLib]
  let env ← getEnv
  let mut checked : Nat := 0
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if roots.any (·.isPrefixOf moduleName) then
        let axioms ← Lean.collectAxioms n
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {n} ({moduleName})"
        checked := checked + 1
  if checked = 0 then throwError "Project axiom audit found no declarations"
  logInfo m!"Checked {checked} project declarations: only propext, Classical.choice, Quot.sound"
