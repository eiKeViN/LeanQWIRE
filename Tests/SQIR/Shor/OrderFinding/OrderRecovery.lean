/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.OrderFinding.OrderRecovery

/-! # Order recovery applies independently of the factor-extraction conditions -/
namespace SQIRTests.ShorOrderRecovery
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

private theorem order_two_seven : orderOf (2 : ZMod 7) = 3 := by
  apply (ZMod.orderOf_natCast_eq_iff (by decide : 1 < 7) (by decide : 0 < 3)).mpr
  constructor
  · norm_num
  · intro k hk hp
    by_contra hh
    have hk3 : k < 3 := by omega
    interval_cases k <;> norm_num at *

/-- A prime modulus with odd order cannot supply a factor, but exact period recovery succeeds. -/
example : (1/6 : ℝ) ≤
    ((Constructed.gridSampler (estimatorWidth 7) (arithmeticWidth 7) 2 7).toOuterMeasure
      {y | ContinuedFraction.recoverOrder y.val (estimatorWidth 7) 2 7 = some 3}).toReal := by
  have h := Constructed.orderRecovery_success (a := 2) (N := 7)
    (m := estimatorWidth 7) (n := arithmeticWidth 7)
    (by decide) (arithmeticWidth_bounds (by decide)).1 (by decide) (by decide)
    (order_sq_lt_estimator (by decide) (by decide))
  have hphi : Nat.totient 3 = 2 := by decide
  simpa only [Nat.cast_ofNat, order_two_seven, hphi,
    show (2 : ℝ)/(4*3) = 1/6 by norm_num] using h

/-- Period one includes phase index zero, which is coprime to one. -/
example : (1/4 : ℝ) ≤
    ((Constructed.gridSampler (estimatorWidth 15) (arithmeticWidth 15) 1 15).toOuterMeasure
      {y | ContinuedFraction.recoverOrder y.val (estimatorWidth 15) 1 15 = some 1}).toReal := by
  have h := Constructed.orderRecovery_success (a := 1) (N := 15)
    (m := estimatorWidth 15) (n := arithmeticWidth 15)
    (by decide) (arithmeticWidth_bounds (by decide)).1 (by decide) (by decide)
    (order_sq_lt_estimator (by decide) (by decide))
  simpa only [Nat.cast_one, orderOf_one, Nat.totient_one, Nat.cast_one,
    mul_one] using h

#print axioms Constructed.orderRecovery_default_success
#print axioms Constructed.orderRecovery_legacy_success

end SQIRTests.ShorOrderRecovery
