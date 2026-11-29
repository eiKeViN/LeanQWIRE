/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderRulesDerived

/-! # The source's arbitrary-arity green-fusion example

A positive internal width permits exact angle addition for all external widths.
-/
@[expose] public section
namespace VyZX.Examples

/-- `Examples/ZFusion.v:Z_absolute_fusion_ex`, including empty external boundaries. -/
theorem z_absolute_fusion_ex (n k m : Nat) (α β : ℝ) :
    ZX.Exact ((ZX.zSpider n (k + 1) α).compose (ZX.zSpider (k + 1) m β))
      (ZX.zSpider n m (α + β)) :=
  ZX.z_absolute_fusion n (k + 1) m (by omega) α β

end VyZX.Examples
