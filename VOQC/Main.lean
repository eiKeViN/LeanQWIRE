/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Statistics
public import VOQC.Main.Conversions
public import VOQC.Main.Nam
public import VOQC.Main.Optimization
public import VOQC.Main.Lcr
public import VOQC.Main.Loop
public import VOQC.Main.Mapping
public import VOQC.Main.Pipeline
public import VOQC.Main.Embedding
public import VOQC.Main.PipelineTotality

/-! # VOQC.Main public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
