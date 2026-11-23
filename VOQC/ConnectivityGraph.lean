/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.ConnectivityGraph.Basic
public import VOQC.ConnectivityGraph.Checking
public import VOQC.ConnectivityGraph.SearchCorrectness
public import VOQC.ConnectivityGraph.Shapes
public import VOQC.ConnectivityGraph.Preferences

/-! # VOQC.ConnectivityGraph public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
