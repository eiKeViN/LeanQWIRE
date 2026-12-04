/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic.VyZX
public import VyZX.DiagramRules.Bialgebra
public import VyZX.Examples.Teleportation
public import VyZX.Examples.ThreeCNOTs
public import VyZX.Gates.GateIdentities
public import VyZX.CoreRules.SpiderRules
public import VyZX.CoreRules.GadgetRules

/-!
# Concrete TensorRocq examples through the native VyZX adapter

The source graphs already have scalar-sensitive native VyZX proofs. This module exposes
their precise correspondence and reuses those results without replacing raw CNOT gadgets
by normalized gates. The second teleportation proof additionally exercises TensorLean's
checked compact-graph reasoning and local rewriting, rather than importing its existing
final correctness theorem. Both teleportation conclusions quantify over all natural labels.
-/

@[expose] public section

namespace TensorLean.Examples.VyZX

open _root_.VyZX

/-- The intrinsic source vertical contraction has exactly two common wires. -/
theorem hopf_rule_Z_X_vert (n m top bot : ℕ) (α β : ℝ) :
    ZX.ProportionalBy (1 / 2 : ℂ) (ZX.hopfVerticalZX n top bot m α β)
      ((ZX.zSpider n top α).stack (ZX.xSpider bot m β)) :=
  ZX.hopf_vertical_zx n top bot m α β

/-- Arbitrary source scalar gadgets multiply, retaining their full complex amplitudes. -/
theorem zx_of_const_mult (c d : ℂ) :
    ZX.Exact (ZX.ofConst (c * d)) ((ZX.ofConst c).stack (ZX.ofConst d)) := by
  change _ = _
  ext y x
  simp [ZX.denote_ofConst, ZX.denote_stack, tensor_apply, Subsingleton.elim y x]

/-- The source X-over-Z crossing has the reciprocal-square-root normalization. -/
theorem bi_algebra_rule_X_over_Z :
    ZX.ProportionalBy (1 / (Real.sqrt 2 : ℂ)) ZX.overXZ ZX.crossingZX := by
  simpa only [one_div] using ZX.bi_algebra_x_over_z

/-- The source Hopf contraction retains the explicit one-half scalar. -/
theorem hopf_rule_Z_X : ZX.ProportionalBy (1 / 2 : ℂ)
    ((ZX.zSpider 1 2 0).compose (ZX.xSpider 2 1 0))
    ((ZX.zSpider 1 0 0).compose (ZX.xSpider 0 1 0)) := ZX.hopf_rule_zx

abbrev bell_state_prep := ZX.bellStatePrep

theorem bell_state_prep_correct : ZX.Exact bell_state_prep ZX.cup :=
  ZX.bellStatePrep_correct

noncomputable abbrev teleportation (a b : ℕ) := ZX.teleportation a b

/-- The first literal source graph is exact identity for every natural outcome label. -/
theorem teleportation_correct (a b : ℕ) : ZX.Exact (teleportation a b) ZX.wire :=
  ZX.teleportation_correct a b

noncomputable abbrev bell_measurement (a b : ℕ) := ZX.bellMeasurement a b

theorem bell_measurement_eq (a b : ℕ) :
    ZX.Exact (bell_measurement a b)
      ((((ZX.zSpider 1 1 ((a : ℝ) * Real.pi)).compose
        (ZX.xSpider 1 1 ((b : ℝ) * Real.pi))).stack ZX.wire).compose ZX.cap) :=
  ZX.bellMeasurement_eq a b

noncomputable abbrev teleportation_2 (a b : ℕ) := ZX.teleportation2 a b

/-- The two same-colored corrections cancel for arbitrary integer multiples of π. -/
theorem z_nat_pi_involutive (a : ℕ) :
    ZX.Exact ((ZX.zSpider 1 1 ((a : ℝ) * Real.pi)).compose
      (ZX.zSpider 1 1 ((a : ℝ) * Real.pi))) ZX.wire := by
  have hphase : phase ((a : ℝ) * Real.pi + (a : ℝ) * Real.pi) = phase 0 := by
    rw [phase_add, ← pow_two, _root_.VyZX.Examples.phase_nat_pi_sq]
    simp
  exact (ZX.z_absolute_fusion 1 1 1 (by decide) _ _).trans
    ((ZX.z_phase_congr 1 1 hphase).trans ZX.z_zero_wire)

theorem x_nat_pi_involutive (b : ℕ) :
    ZX.Exact ((ZX.xSpider 1 1 ((b : ℝ) * Real.pi)).compose
      (ZX.xSpider 1 1 ((b : ℝ) * Real.pi))) ZX.wire := by
  have hphase : phase ((b : ℝ) * Real.pi + (b : ℝ) * Real.pi) = phase 0 := by
    rw [phase_add, ← pow_two, _root_.VyZX.Examples.phase_nat_pi_sq]
    simp
  exact (ZX.x_absolute_fusion 1 1 1 (by decide) _ _).trans
    ((ZX.x_phase_congr 1 1 hphase).trans ZX.x_zero_wire)

/-- This compact yanking step is checked by TensorLean for the actual four phase boxes. -/
theorem teleportation_compact_step (a b : ℕ) :
    ZX.Exact
      ((ZX.wire.stack ZX.cup).compose
        (((((ZX.zSpider 1 1 ((a : ℝ) * Real.pi)).compose
          (ZX.xSpider 1 1 ((b : ℝ) * Real.pi))).stack ZX.wire).compose ZX.cap).stack
          ((ZX.xSpider 1 1 ((b : ℝ) * Real.pi)).compose
            (ZX.zSpider 1 1 ((a : ℝ) * Real.pi)))))
      (((ZX.zSpider 1 1 ((a : ℝ) * Real.pi)).compose
        ((ZX.xSpider 1 1 ((b : ℝ) * Real.pi)).compose
          (ZX.xSpider 1 1 ((b : ℝ) * Real.pi)))).compose
            (ZX.zSpider 1 1 ((a : ℝ) * Real.pi))) := by
  have hd := VyZXAdapter.boolDomain_wellFormed
  tensor_vyzx

/-- The literal second source graph is proved from local Bell laws, a checked graph step,
and the two local correction rules. The existing final native theorem is not used. -/
theorem teleportation_2_correct (a b : ℕ) : ZX.Exact (teleportation_2 a b) ZX.wire := by
  have initial := ((ZX.Exact.refl ZX.wire).stack bell_state_prep_correct).compose
    ((bell_measurement_eq a b).stack
      (ZX.Exact.refl ((ZX.xSpider 1 1 ((b : ℝ) * Real.pi)).compose
        (ZX.zSpider 1 1 ((a : ℝ) * Real.pi)))))
  apply initial.trans
  apply (teleportation_compact_step a b).trans
  have hd := VyZXAdapter.boolDomain_wellFormed
  tensor_vyzx_rw (x_nat_pi_involutive b) at lhs
  tensor_vyzx_rw (z_nat_pi_involutive a) at lhs
  tensor_vyzx

/-- Source `_CNOT_R ; _CNOT_` uses raw spiders, hence amplitude 1/2. -/
theorem cnot_involutive : ZX.ProportionalBy (1 / 2 : ℂ)
    (ZX.cnotRRaw.compose ZX.cnotRaw) (ZX.wires 2) := by
  simpa only [one_div] using ZX.cnotRaw_involutive

theorem cnot_is_cnot_r : ZX.Exact ZX.cnotRaw ZX.cnotRRaw := ZX.cnotRaw_eq_cnotRRaw

theorem cnot_inv_is_swapped_cnot :
    ZX.Exact ZX.cnotHadamardReverseRaw ((ZX.swap.compose ZX.cnotRaw).compose ZX.swap) :=
  ZX.cnotHadamardReverseRaw_is_swapped

theorem notc_is_swapp_cnot :
    ZX.Exact ZX.cnotReverseRaw ((ZX.swap.compose ZX.cnotRaw).compose ZX.swap) :=
  ZX.cnotReverseRaw_is_swapped_cnotRaw

theorem cnot_is_swapp_notc :
    ZX.Exact ZX.cnotRaw ((ZX.swap.compose ZX.cnotReverseRaw).compose ZX.swap) :=
  ZX.cnotRaw_is_swapped_cnotReverseRaw

theorem notc_r_is_swapp_cnot_r :
    ZX.Exact ZX.cnotReverseRRaw ((ZX.swap.compose ZX.cnotRRaw).compose ZX.swap) :=
  ZX.cnotReverseRRaw_is_swapped_cnotRRaw

theorem notc_is_notc_r : ZX.Exact ZX.cnotReverseRaw ZX.cnotReverseRRaw :=
  ZX.cnotReverseRaw_eq_cnotReverseRRaw

/-- Three raw gadgets are swap with exactly 1/(2√2), not exact normalized swap. -/
theorem _3_cnot_swap_is_swap :
    ZX.ProportionalBy (1 / (2 * (Real.sqrt 2 : ℂ))) ZX.threeCnotRaw ZX.swap :=
  ZX.threeCnotRaw_proportionalBy

end TensorLean.Examples.VyZX
