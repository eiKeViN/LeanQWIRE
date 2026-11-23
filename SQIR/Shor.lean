/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.RCIR
public import SQIR.Shor.QPEGeneral
public import SQIR.Shor.ContFrac
public import SQIR.Shor.Reduction
public import SQIR.Shor.OrderFinding
public import SQIR.Shor.Main
public import SQIR.Shor.ExtrShor
public import SQIR.Shor.Arithmetic
public import SQIR.Shor.Registers
public import SQIR.Shor.Widths
public import SQIR.Shor.Probability
public import SQIR.Shor.Resources
public import SQIR.Shor.CompleteResources

/-! # SQIR.Shor public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
