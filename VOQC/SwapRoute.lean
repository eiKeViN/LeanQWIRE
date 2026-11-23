/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.SwapRoute.Basic
public import VOQC.SwapRoute.Checked
public import VOQC.SwapRoute.Cleanup
public import VOQC.SwapRoute.Decomposition
public import VOQC.SwapRoute.Pipeline
public import VOQC.SwapRoute.DecompositionTotality
public import VOQC.SwapRoute.Totality

/-! # VOQC.SwapRoute public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
