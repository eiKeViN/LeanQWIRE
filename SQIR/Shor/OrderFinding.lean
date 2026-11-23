/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.OrbitStates
public import SQIR.Shor.OrderFinding.Abstract
public import SQIR.Shor.OrderFinding.OrbitPowers
public import SQIR.Shor.OrderFinding.ModularPowers
public import SQIR.Shor.OrderFinding.Initialization
public import SQIR.Shor.OrderFinding.ConstructedCircuit
public import SQIR.Shor.OrderFinding.PhaseRecoveryProbability
public import SQIR.Shor.OrderFinding.OrderRecovery

/-! # SQIR.Shor.OrderFinding public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
