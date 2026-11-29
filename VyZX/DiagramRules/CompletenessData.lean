/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderStatesBasic
public import VyZX.CoreData.Triangle

/-! # The five source completeness-named graph families

These are actual terms in the original ZX grammar. The names refer to the five
equations in the source, rather than a metatheorem about derivability of arbitrary
semantically equal diagrams.
-/
@[expose] public section
namespace VyZX.ZX

noncomputable def completenessSupLeft (α : ℝ) : ZX 0 1 :=
  ((zSpider 0 1 α).stack (zSpider 0 1 (α + Real.pi))).compose (xSpider 2 1 0)

noncomputable def completenessSupRight (α : ℝ) : ZX 0 1 :=
  (zSpider 0 2 (2 * α + Real.pi)).compose (xSpider 2 1 0)

noncomputable def completenessELeft : ZX 0 0 :=
  (zSpider 0 1 (Real.pi / 4)).compose (xSpider 1 0 (-Real.pi / 4))

/-- Inject one green state into a red merge, retaining the other wire as input. -/
noncomputable def completenessInject (α β : ℝ) : ZX 1 1 :=
  ((zSpider 0 1 α).stack wire).compose (xSpider 2 1 β)

noncomputable def completenessCMerge (γ : ℝ) : ZX 4 3 :=
  (wire.stack (xSpider 2 1 γ)).stack wire

noncomputable def completenessCDuplicateMerge (α β γ : ℝ) : ZX 2 3 :=
  ((zSpider 1 2 α).stack (zSpider 1 2 β)).compose (completenessCMerge γ)

noncomputable def completenessCLeftBend (γ : ℝ) : ZX 2 2 :=
  (wire.stack (zSpider 1 2 0)).compose ((xSpider 2 1 (-γ)).stack wire)

noncomputable def completenessCRightBend (γ : ℝ) : ZX 2 2 :=
  ((zSpider 1 2 0).stack wire).compose (wire.stack (xSpider 2 1 γ))

noncomputable def completenessCLeftFinish (γ : ℝ) : ZX 3 3 :=
  (completenessCLeftBend γ).stack wire

noncomputable def completenessCRightFinish (γ : ℝ) : ZX 3 3 :=
  wire.stack (completenessCRightBend γ)

noncomputable def completenessCLeft (α β γ : ℝ) : ZX 1 3 :=
  ((((zSpider 1 2 0).compose
    ((completenessInject β Real.pi).stack (completenessInject α 0))).compose
    (completenessCDuplicateMerge β α γ))).compose (completenessCLeftFinish γ)

noncomputable def completenessCRight (α β γ : ℝ) : ZX 1 3 :=
  ((((zSpider 1 2 0).compose
    ((completenessInject α 0).stack (completenessInject β Real.pi))).compose
    (completenessCDuplicateMerge α β (-γ)))).compose (completenessCRightFinish γ)

noncomputable def completenessBWLeft : ZX 1 1 :=
  (triangleLeft.compose (zSpider 1 1 Real.pi)).compose triangle

noncomputable def completenessBWRight : ZX 1 1 :=
  triangle.compose (xSpider 1 1 Real.pi)

/-- The source symmetric-phase state used in the N equation. -/
noncomputable def completenessCosState (α : ℝ) : ZX 0 1 :=
  ((zSpider 0 1 α).stack (zSpider 0 1 (-α))).compose (xSpider 2 1 0)

/-- The source's fixed four-wire intermediate graph in the N equation. -/
noncomputable def completenessNBridge : ZX 2 2 :=
  (((wire.stack ((xSpider 0 1 (Real.pi / 2)).compose (zSpider 1 2 0))).stack wire)).compose
    ((xSpider 2 1 0).stack (xSpider 2 1 0))

noncomputable def completenessQuarterState : ZX 0 1 :=
  ((zSpider 0 1 (Real.pi / 4)).stack (zSpider 0 1 (Real.pi / 4))).compose (xSpider 2 1 0)

noncomputable def completenessNLeft (α β θ₁ θ₂ : ℝ) : ZX 0 1 :=
  (((((completenessCosState α).compose (zSpider 1 1 θ₁)).stack
    ((completenessCosState β).compose (zSpider 1 1 θ₂))).compose completenessNBridge).compose
      ((zSpider 1 1 (Real.pi / 4)).stack (zSpider 1 1 (Real.pi / 4)))).compose
        (xSpider 2 1 0)

noncomputable def completenessNRight (γ θ₃ : ℝ) : ZX 0 1 :=
  ((completenessCosState γ).stack completenessQuarterState).compose (zSpider 2 1 θ₃)

end VyZX.ZX
