/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.CompletenessBasic
public import VyZX.DiagramRules.CompletenessC
public import VyZX.DiagramRules.CompletenessN
public import VyZX.DiagramRules.CompletenessCHelpers

/-! # Five source identities with their actual scalar and phase premises -/
@[expose] public section
namespace VyZXTests
open VyZX

theorem completeness_sup_all_real_phases (α : ℝ) :
    ZX.Exact (ZX.completenessSupLeft α) (ZX.completenessSupRight α) :=
  ZX.completeness_SUP α

theorem completeness_e_exact_vacuum : ZX.Exact ZX.completenessELeft ZX.empty :=
  ZX.completeness_E

theorem completeness_c_all_real_parameters (α β γ : ℝ) :
    ZX.Exact (ZX.completenessCLeft α β γ) (ZX.completenessCRight α β γ) :=
  ZX.completeness_C α β γ

theorem completeness_bw_exact : ZX.Exact ZX.completenessBWLeft ZX.completenessBWRight :=
  ZX.completeness_BW

theorem completeness_n_preserves_full_complex_premise (α β θ₁ θ₂ γ θ₃ : ℝ)
    (h : (2 : ℂ) * phase θ₃ * (Real.cos γ : ℂ) =
      phase θ₁ * (Real.cos α : ℂ) + phase θ₂ * (Real.cos β : ℂ)) :
    ZX.Exact (ZX.completenessNLeft α β θ₁ θ₂) (ZX.completenessNRight γ θ₃) :=
  ZX.completeness_N α β θ₁ θ₂ γ θ₃ h

theorem completeness_n_common_phase_including_zero_cosine (α θ : ℝ) :
    ZX.Exact (ZX.completenessNLeft α α θ θ) (ZX.completenessNRight α θ) :=
  ZX.completeness_N α α θ θ α θ (by ring)

/-- Cancellation leaves θ₃ unrestricted; no division by the vanishing cosine is permitted. -/
theorem completeness_n_genuine_cancellation (θ₃ : ℝ) :
    ZX.Exact (ZX.completenessNLeft 0 0 0 Real.pi)
      (ZX.completenessNRight (Real.pi / 2) θ₃) := by
  apply ZX.completeness_N
  simp

theorem completeness_helper_retains_complex_scale (b₀ b₁ b₂ b₃ : Bool) (γ : ℝ) (c : ℂ) :
    ZX.Exact ((ZX.scale c (((ZX.stateBit b₀).stack (ZX.stateBit b₁)).stack
      ((ZX.stateBit b₂).stack (ZX.stateBit b₃)))).compose (ZX.completenessCMerge γ))
      (ZX.scale (c / 2) (((ZX.stateBit b₀).stack
        (ZX.xSpider 0 1 (if b₁ ^^ b₂ then γ + Real.pi else γ))).stack (ZX.stateBit b₃))) :=
  Completeness.completeness_C_step2 b₀ b₁ b₂ b₃ γ c

end VyZXTests
