/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Contexts.Types
public import QWIRE.Contexts.ControlledUnitary
public import QWIRE.Contexts.Gate
public import QWIRE.Contexts.Gates.Basic
public import QWIRE.Contexts.Gates.Control
public import QWIRE.Contexts.Gates.ClassicalLogic

/-! # QWIRE.Contexts public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
