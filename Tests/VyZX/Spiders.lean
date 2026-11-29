/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderRules
public import VyZX.CoreRules.SpiderRulesCrossing
public import VyZX.CoreRules.SpiderCompact
public import VyZX.Examples.ZFusion
public import VyZX.CoreData.Proportional
public import Tests.VyZX.Semantics

/-! # Same-color spider rules in fresh contexts -/

@[expose] public section
namespace VyZXTests
open VyZX

theorem green_fusion_all_arities (n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    ZX.Exact ((ZX.zSpider n k α).compose (ZX.zSpider k m β))
      (ZX.zSpider n m (α + β)) :=
  ZX.z_absolute_fusion n k m hk α β

theorem red_fusion_all_arities (n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    ZX.Exact ((ZX.xSpider n k α).compose (ZX.xSpider k m β))
      (ZX.xSpider n m (α + β)) :=
  ZX.x_absolute_fusion n k m hk α β

theorem green_fusion_inside_context {p n k m q r : Nat} (hk : 0 < k) (α β : ℝ)
    (before : ZX p n) (spectator : ZX q r) :
    ZX.Exact ((before.compose ((ZX.zSpider n k α).compose (ZX.zSpider k m β))).stack spectator).adjoint
      ((before.compose (ZX.zSpider n m (α + β))).stack spectator).adjoint := by
  exact (((ZX.Exact.refl before).compose (ZX.z_absolute_fusion n k m hk α β)).stack
    (ZX.Exact.refl spectator)).adjoint

theorem empty_external_fusion (α β : ℝ) :
    ZX.Exact ((ZX.xSpider 0 3 α).compose (ZX.xSpider 3 0 β))
      (ZX.xSpider 0 0 (α + β)) :=
  ZX.x_absolute_fusion 0 3 0 (by decide) α β

theorem phase_periodic_at_all_arities (n m : Nat) (α : ℝ) (k : ℤ) :
    (ZX.zSpider n m (α + (k : ℝ) * (2 * Real.pi))).denote =
      (ZX.zSpider n m α).denote := zSpider_phase_periodic n m α k

theorem red_split_with_empty_boundary (m : Nat) (α : ℝ) :
    ZX.Exact ((ZX.xSpider 0 1 0).compose (ZX.xSpider 1 m α)) (ZX.xSpider 0 m α) :=
  ZX.x_split_right 0 m α

/-- A disconnected scalar product is not positive-wire spider fusion. -/
theorem zero_connection_nullary_counterexample :
    ¬ ZX.Exact ((ZX.zSpider 0 0 0).compose (ZX.zSpider 0 0 0)) (ZX.zSpider 0 0 0) :=
  ZX.z_zero_connection_not_fusion

/-- Off-diagonal entries expose the zero-connection error for every real phase pair. -/
theorem zero_connection_rectangular_counterexample (α β : ℝ) :
    ¬ ZX.Exact ((ZX.zSpider 1 0 α).compose (ZX.zSpider 0 1 β))
      (ZX.zSpider 1 1 (α + β)) := by
  intro h
  have he := congrArg (fun A : Operator 1 1 => A (bit false) (bit true)) h
  simp [ZX.denote, Matrix.mul_apply, zSpiderMatrix, constant, bit,
    funext_iff] at he

theorem crossing_fusion_with_independent_bypasses (top k bot input output : Nat)
    (hk : 0 < k) (α β : ℝ) (h : top + (k + bot) = (top + k) + bot) :
    ZX.Exact (((ZX.zSpider input (top + k) α).stack (ZX.wires bot)).compose
      (((ZX.wires top).stack (ZX.zSpider (k + bot) output β)).cast h rfl))
      (ZX.zSpider (input + bot) (top + output) (α + β)) :=
  ZX.z_crossing_fusion top k bot input output hk α β h

theorem source_fusion_example_all_external_arities (n k m : Nat) (α β : ℝ) :
    ZX.Exact ((ZX.zSpider n (k + 1) α).compose (ZX.zSpider (k + 1) m β))
      (ZX.zSpider n m (α + β)) :=
  VyZX.Examples.z_absolute_fusion_ex n k m α β

theorem spider_internal_loop_at_all_arities (n m : Nat) (α : ℝ) :
    ZX.Exact (((((ZX.cup.stack (ZX.wires n)).compose
      ((ZX.wire.stack (ZX.zSpider (1 + n) (1 + m) α)).cast
        (by omega) rfl)).cast (by omega) (by omega)).compose
      (ZX.cap.stack (ZX.wires m))).cast rfl (by omega)) (ZX.zSpider n m α) :=
  ZX.zSpider_self_loop n m α (by omega) (by omega) (by omega) (by omega)

end VyZXTests
