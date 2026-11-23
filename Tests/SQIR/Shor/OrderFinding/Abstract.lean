/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.Abstract
public import Tests.SQIR.Shor.OrderFinding.Orbit

/-! # Actual circuit-to-postprocessor order-finding acceptance

The target is the nine-CNOT multiplier already independently proved on all
fifteen valid inputs. No eigenstate or probability premise is supplied here.
-/

@[expose] public section
noncomputable section
namespace SQIRTests.ShorAbstractOrderFinding
open SQIR SQIR.Shor SQIR.Shor.OrderFinding SQIRTests.ShorOrbit

/-- The actual physical sampler and executable factor extractor have a positive
success bound at the computed estimator precision. -/
theorem two_fifteen_actual_success :
    (1/16 : ℝ) ≤
      (((modularGridSampler (estimatorWidth 15) (by decide : Nat.Coprime 2 15) multiplier).map
        (fun y => postprocess 2 15 (estimatorWidth 15) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  have h := modular_default_success (n := 4) (a := 2) (N := 15)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [order_two_fifteen]; decide)
    (by rw [order_two_fifteen]; norm_num) multiplier multiplier_implements
  norm_num at h ⊢
  exact h

/-- The initial target really is |1>, with no spectral preparation oracle. -/
example : initial (estimatorWidth 15) (SQIR.Shor.Orbit.modularOrbit 4 2 15) =
    Examples.QPE.joint (Pi.single (fun _ => false) 1) (Pi.single (Register.ofNatBE 4 1) 1) := by
  rw [initial, SQIR.Shor.Orbit.modularOrbit_zero (by decide : 1 < 15)]

/-- Trailing clean workspace occupies actual low-order coordinates in the combined register. -/
example : SQIR.Shor.Orbit.cleanEncoding 4 2 1 = Register.ofNatBE 6 4 := by decide

/-- An actual multiplier with two idle workspace wires satisfies the complete source-facing
sampling/postprocessing theorem, including tracing all target/workspace outcomes. -/
theorem two_fifteen_clean_actual_success :
    (1/16 : ℝ) ≤
      (((cleanModularGridSampler (n := 4) (w := 2) (estimatorWidth 15)
        (by decide : Nat.Coprime 2 15) (multiplier.par (.skip 2))).map
          (fun y => postprocess 2 15 (estimatorWidth 15) y.val)).toOuterMeasure
            {o | o.isSome}).toReal := by
  have h := clean_modular_default_success (n := 4) (w := 2) (a := 2) (N := 15)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [order_two_fifteen]; decide)
    (by rw [order_two_fifteen]; norm_num) (multiplier.par (.skip 2))
    (SQIR.Shor.Orbit.implementsCleanModularMultiply_par_skip 2 multiplier multiplier_implements)
  norm_num at h ⊢
  exact h

end SQIRTests.ShorAbstractOrderFinding
