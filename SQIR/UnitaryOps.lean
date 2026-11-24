/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeCU
public import SQIR.UnitaryOps.NativeCnotControl
public import SQIR.UnitaryOps.NativeControlAt
public import SQIR.UnitaryOps.NativeEmbedding
public import SQIR.UnitaryOps.NativeSubregister
public import SQIR.UnitaryOps.NativeLowering
public import SQIR.UnitaryOps.NativeToffoli
public import SQIR.UnitaryOps.ProgramControlAt
public import SQIR.UnitaryOps.ProgramOperations
public import SQIR.UnitaryOps.ProjectorEquations
public import SQIR.UnitaryOps.Projectors
public import SQIR.UnitaryOps.RegisterOperators
public import SQIR.UnitaryOps.Relabel
public import SQIR.UnitaryOps.Structural

/-! # SQIR.UnitaryOps public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
