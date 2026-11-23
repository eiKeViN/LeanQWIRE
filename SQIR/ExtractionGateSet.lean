/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Control
public import SQIR.ExtractionGateSet.Freshness
public import SQIR.ExtractionGateSet.Frontend
public import SQIR.ExtractionGateSet.Lowering
public import SQIR.ExtractionGateSet.Map
public import SQIR.ExtractionGateSet.Naturality
public import SQIR.ExtractionGateSet.Parallel
public import SQIR.ExtractionGateSet.ParallelTensor
public import SQIR.ExtractionGateSet.Semantics
public import SQIR.ExtractionGateSet.Syntax

/-! # SQIR.ExtractionGateSet public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
