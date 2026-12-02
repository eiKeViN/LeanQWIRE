/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Tactic.Bridge
public import ViCAR.Tactic.Simp
public import ViCAR.Tactic.Rewrite
public import ViCAR.Tactic.Foliation
public import ViCAR.Tactic.Monoidal

/-!
# Public categorical rewriting tactics

`vicar_to_cat`, `vicar_simp` and `vicar_assoc_rw` use a selected lawful quotient
without replacing its semantic relation by raw equality. Typed weak/strong
foliation, identity trimming and monoidal coherence retain the selected raw
relation and tensor.
-/
