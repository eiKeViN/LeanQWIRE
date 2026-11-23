/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Basic
public import SQIR.UnitarySem.Native
public import SQIR.UnitarySem.PhaseEquivalence
public import SQIR.UnitarySem.Program
public import SQIR.UnitarySem.ProgramPhaseEquivalence
public import SQIR.UnitarySem.Register

/-! # SQIR.UnitarySem public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
