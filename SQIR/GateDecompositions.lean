/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.Basic
public import SQIR.GateDecompositions.FourControlled
public import SQIR.GateDecompositions.MultiControlled
public import SQIR.GateDecompositions.MultiControlledRotations
public import SQIR.GateDecompositions.MultiControlledSyntax
public import SQIR.GateDecompositions.RotationX
public import SQIR.GateDecompositions.RotationXSyntax

/-! # SQIR.GateDecompositions public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
