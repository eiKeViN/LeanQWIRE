/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Basic
public import SQIR.Syntax.Frontend
public import SQIR.Syntax.Program
public import SQIR.Syntax.ProgramGates
public import SQIR.Syntax.RegisterSplit
public import SQIR.Syntax.UnitaryProgram

/-! # SQIR.Syntax public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
