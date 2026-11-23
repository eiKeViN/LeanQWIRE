/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.Compare
public import SQIR.Shor.Arithmetic.Endian
public import SQIR.Shor.Arithmetic.ModularAdd
public import SQIR.Shor.Arithmetic.ModularAddResources
public import SQIR.Shor.Arithmetic.ModularInverse
public import SQIR.Shor.Arithmetic.ModularLayout
public import SQIR.Shor.Arithmetic.ModularMultiply
public import SQIR.Shor.Arithmetic.ModularMultiplyResources
public import SQIR.Shor.Arithmetic.ModularSum
public import SQIR.Shor.Arithmetic.ModularSumResources
public import SQIR.Shor.Arithmetic.ModularWires
public import SQIR.Shor.Arithmetic.MultiplyCleanup
public import SQIR.Shor.Arithmetic.Ripple
public import SQIR.Shor.Arithmetic.RippleResources
public import SQIR.Shor.Arithmetic.SwapWords
public import SQIR.Shor.Arithmetic.WordOps
public import SQIR.Shor.Arithmetic.WordSemantics

/-! # SQIR.Shor.Arithmetic public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
