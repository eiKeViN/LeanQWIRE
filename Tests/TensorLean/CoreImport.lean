/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean
import TensorLean.Tactic
import Lean.Elab.Command

/-! # The core and its generic automation remain independent of concrete diagram clients. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for moduleName in env.header.moduleNames do
    if #[`VyZX, `ViCAR].any (·.isPrefixOf moduleName) then
      throwError "Core TensorLean unexpectedly imports concrete client {moduleName}"
