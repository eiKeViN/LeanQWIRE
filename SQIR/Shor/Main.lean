/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Main.ClassicalBody
public import SQIR.Shor.Main.Success
public import SQIR.Shor.Main.VerifiedBody
public import SQIR.Shor.Main.Execution
public import SQIR.Shor.Main.Algorithm
public import SQIR.Shor.Main.SourceBounds

/-! # SQIR.Shor.Main public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
