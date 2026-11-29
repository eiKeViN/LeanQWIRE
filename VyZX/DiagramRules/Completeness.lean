/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessBasic
public import VyZX.DiagramRules.CompletenessC
public import VyZX.DiagramRules.CompletenessN
public import VyZX.DiagramRules.CompletenessCHelpers

/-! # The five named source completeness equations

This interface exports SUP, E, C, BW and the conditional N equation, together
with the nine semantic computations in the source companion file. Each equation
uses the original diagram syntax and exact complex denotations. These named
rules do not assert a global completeness theorem for a syntactic rewrite system.
-/
