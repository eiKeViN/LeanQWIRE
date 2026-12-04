/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Examples.VyZX

/-! Concrete source consumers retain natural outcome labels and specified amplitudes. -/

namespace TensorLean.Tests.Examples.VyZX

open _root_.VyZX
open TensorLean.Examples.VyZX

example (a b : ℕ) : ZX.Exact (teleportation a b) ZX.wire := teleportation_correct a b

example (a b : ℕ) : ZX.Exact (teleportation_2 a b) ZX.wire := teleportation_2_correct a b

/-- Outcomes beyond the four Boolean combinations are part of the same theorem. -/
example : ZX.Exact (teleportation_2 2 3) ZX.wire := teleportation_2_correct 2 3

example : ZX.ProportionalBy (1 / 2 : ℂ)
    (ZX.cnotRRaw.compose ZX.cnotRaw) (ZX.wires 2) := cnot_involutive

example : ZX.ProportionalBy (1 / (2 * (Real.sqrt 2 : ℂ))) ZX.threeCnotRaw ZX.swap :=
  _3_cnot_swap_is_swap

example : ZX.ProportionalBy (1 / (Real.sqrt 2 : ℂ)) ZX.overXZ ZX.crossingZX :=
  bi_algebra_rule_X_over_Z

example (n m top bot : ℕ) (α β : ℝ) :
    ZX.ProportionalBy (1 / 2 : ℂ) (ZX.hopfVerticalZX n top bot m α β)
      ((ZX.zSpider n top α).stack (ZX.xSpider bot m β)) :=
  hopf_rule_Z_X_vert n m top bot α β

example (c d : ℂ) : ZX.Exact (ZX.ofConst (c * d))
    ((ZX.ofConst c).stack (ZX.ofConst d)) := zx_of_const_mult c d

/-- This is the actual source H-pair crossing, using a proved native local rule. -/
example : ZX.Exact
    (((ZX.box.stack ZX.wire).compose ZX.swap).compose (ZX.wire.stack ZX.box)) ZX.swap := by
  have hd := TensorLean.VyZXAdapter.boolDomain_wellFormed
  have involution : ZX.Exact (ZX.box.compose ZX.box) ZX.wire := ZX.box_compose
  tensor_vyzx_rw involution at lhs
  tensor_vyzx

/-- The wrapper retains arbitrary mathematical parameters and reflects only structural laws. -/
example (α β : ℝ) : ZX.Exact
    (((ZX.zSpider 1 1 α).stack ZX.wire).compose (ZX.wire.stack (ZX.xSpider 1 1 β)))
    ((ZX.zSpider 1 1 α).stack (ZX.xSpider 1 1 β)) := by
  have hd := TensorLean.VyZXAdapter.boolDomain_wellFormed
  tensor_vyzx

/-- Opaque complex scalar synthesis is quoted semantically, not executed. -/
example (c : ℂ) (α : ℝ) :
    ZX.Exact ((ZX.scale c (ZX.zSpider 1 1 α)).compose ZX.wire)
      (ZX.scale c (ZX.zSpider 1 1 α)) := by
  have hd := TensorLean.VyZXAdapter.boolDomain_wellFormed
  tensor_vyzx

example (α _β : ℝ) : ZX.Exact (ZX.zSpider 1 1 α) (ZX.zSpider 1 1 α) := by
  have hd := TensorLean.VyZXAdapter.boolDomain_wellFormed
  fail_if_success have : ZX.Exact (ZX.zSpider 1 1 α) (ZX.zSpider 1 1 _β) := by tensor_vyzx
  tensor_vyzx

example (_c : ℂ) : ZX.Exact ZX.wire ZX.wire := by
  have hd := TensorLean.VyZXAdapter.boolDomain_wellFormed
  fail_if_success have : ZX.Exact (ZX.scale _c ZX.wire) ZX.wire := by tensor_vyzx
  fail_if_success tensor_vyzx_rw cnot_involutive
  tensor_vyzx

/-- A specified raw factor is accepted when the scalar remains explicit in the goal. -/
example : ZX.Exact ((ZX.cnotRRaw.compose ZX.cnotRaw).compose (ZX.wires 2))
    (ZX.scale (1 / 2 : ℂ) (ZX.wires 2)) := by
  have hd := TensorLean.VyZXAdapter.boolDomain_wellFormed
  tensor_vyzx_rw cnot_involutive.to_scale at lhs occurrence 0
  tensor_vyzx

example : ZX.Exact (ZX.empty.compose ZX.empty) ZX.empty := by
  have hd := TensorLean.VyZXAdapter.boolDomain_wellFormed
  tensor_vyzx

end TensorLean.Tests.Examples.VyZX
