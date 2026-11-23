/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Frontend.Pattern
public import QWIRE.Frontend.Program
public import QWIRE.Frontend.Fresh
public import QWIRE.Frontend.DeBruijn
public import QWIRE.Frontend.Renaming

/-! # QWIRE.Frontend public entry point

This file re-exports the source-responsibility group. Internal implementations import
its concrete leaf modules so that ownership groups do not introduce dependency cycles.
-/
