/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.MixedMatrices
public import VyZX.DiagramRules.BialgebraHopf
public import VyZX.DiagramRules.Bialgebra
public import VyZX.CoreRules.MixedCopy
public import VyZX.CoreRules.SpiderStatesDuality

/-! # Mixed-color scalar factors and external contexts -/

@[expose] public section
namespace VyZXTests
open VyZX

theorem mixed_hopf_all_arities (n m o : Nat) (α β : ℝ) :
    ZX.ProportionalBy ((1 / 2 : ℂ) ^ (m / 2))
      ((ZX.zSpider n m α).compose (ZX.xSpider m o β))
      ((ZX.zSpider n (m % 2) α).compose (ZX.xSpider (m % 2) o β)) :=
  ZX.hopf_mod_zx n m o α β

theorem mixed_hopf_zero_connections (n o : Nat) (α β : ℝ) :
    ZX.ProportionalBy 1 ((ZX.zSpider n 0 α).compose (ZX.xSpider 0 o β))
      ((ZX.zSpider n 0 α).compose (ZX.xSpider 0 o β)) := by
  simpa using ZX.hopf_mod_zx n 0 o α β

theorem mixed_hopf_with_spectator {n m o p q : Nat} (α β : ℝ) (d : ZX p q) :
    ZX.ProportionalBy ((1 / 2 : ℂ) ^ (m / 2))
      (((ZX.zSpider n m α).compose (ZX.xSpider m o β)).stack d).transpose
      (((ZX.zSpider n (m % 2) α).compose (ZX.xSpider (m % 2) o β)).stack d).transpose := by
  -- Use the specified unit factor, rather than a chosen quotient for the spectator.
  have hs : ZX.ProportionalBy 1 d d := (ZX.exact_iff_by_one d d).mp (ZX.Exact.refl d)
  simpa using ((ZX.hopf_mod_zx n m o α β).stack hs).transpose

/-- These bypasses attach to opposite spiders; they are not merely an outside tensor factor. -/
theorem vertical_hopf_with_independent_bypasses (n top bot m : Nat) (α β : ℝ) :
    ZX.ProportionalBy (1 / 2 : ℂ) (ZX.hopfVerticalZX n top bot m α β)
      ((ZX.zSpider n top α).stack (ZX.xSpider bot m β)) :=
  ZX.hopf_vertical_zx n top bot m α β

/-- Natural π labels and the target real phase both remain universally quantified. -/
theorem raw_state_copy_all_labels (r n : Nat) (α : ℝ) :
    ZX.ProportionalBy (ZX.stateCopyFactor r n α)
      ((ZX.xSpider 0 1 ((r : ℝ) * Real.pi)).compose (ZX.zSpider 1 n α))
      (ZX.repeatState (ZX.xSpider 0 1 ((r : ℝ) * Real.pi)) n) :=
  ZX.x_state_copy r n α

theorem even_copy_to_vacuum (α : ℝ) :
    ZX.ProportionalBy (ZX.stateCopyFactor 2 0 α)
      ((ZX.xSpider 0 1 ((2 : ℝ) * Real.pi)).compose (ZX.zSpider 1 0 α))
      (ZX.repeatState (ZX.xSpider 0 1 ((2 : ℝ) * Real.pi)) 0) :=
  ZX.x_state_copy 2 0 α

theorem odd_copy_to_vacuum (α : ℝ) :
    ZX.ProportionalBy (ZX.stateCopyFactor 3 0 α)
      ((ZX.zSpider 0 1 ((3 : ℝ) * Real.pi)).compose (ZX.xSpider 1 0 α))
      (ZX.repeatState (ZX.zSpider 0 1 ((3 : ℝ) * Real.pi)) 0) :=
  ZX.z_state_copy 3 0 α

theorem normalized_hadamard_copy_all_widths (n : Nat) (α : ℝ) (b : Bool) :
    ZX.Exact ((ZX.hadamardState b).compose (ZX.xSpider 1 n α))
      (ZX.scale (if b then phase α else 1) (ZX.repeatState (ZX.hadamardState b) n)) :=
  ZX.xSpider_hadamardState n α b

theorem bialgebra_keeps_normalized_red_factor :
    ZX.ProportionalBy (Real.sqrt 2 : ℂ)
      ((ZX.xSpider 2 1 0).compose (ZX.zSpider 1 2 0)) ZX.biAlgZX :=
  ZX.bi_algebra_zx

end VyZXTests
