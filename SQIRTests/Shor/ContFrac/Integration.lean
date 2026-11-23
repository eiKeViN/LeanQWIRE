/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.ContFrac.RegisterRecovery
public meta import SQIR.Shor.ContFrac.ClassicalRecovery

/-! # Cross-layer mathematical acceptance in final postprocessor form -/
namespace SQIRTests.ShorMathIntegration
open SQIR SQIR.Shor

/-- An independently proved modular order for a non-dyadic eigenphase example. -/
theorem order_two_mod_twenty_one : orderOf (2 : ZMod 21) = 6 := by
  apply (ZMod.orderOf_natCast_eq_iff (by decide : 1 < 21) (by decide : 0 < 6)).mpr
  constructor
  · norm_num
  · intro k hk hp
    by_contra hh
    have hk6 : k < 6 := by omega
    interval_cases k <;> norm_num at *

/-- Exact integer/rational rounding, Legendre recovery, modular validation and gcd
extraction are connected in one theorem; no order-finder correctness is assumed. -/
theorem rounded_non_dyadic_factor :
    postprocess 2 21 8 (SamplingGrid.nearest 256 6 1) = some 7 := by
  have h := postprocess_nearest (a := 2) (N := 21) (m := 8) (j := 1)
    (by decide) (by decide) (by decide)
    (by norm_num [Nat.cast_ofNat, order_two_mod_twenty_one])
    (by norm_num [Nat.cast_ofNat, order_two_mod_twenty_one])
    (by simpa only [Nat.cast_ofNat, order_two_mod_twenty_one] using (by decide : Even 6))
    (by norm_num [Nat.cast_ofNat, order_two_mod_twenty_one])
  norm_num [Nat.cast_ofNat, order_two_mod_twenty_one] at h
  exact h

/-- The same consumer proof accepts the actual measured-register representation. -/
theorem rounded_register_factor :
    postprocessRegister 2 21 (Register.ofNatBE 8 (SamplingGrid.nearest 256 6 1)) = some 7 := by
  let j : Fin (orderOf (2 : ZMod 21)) := ⟨1, by rw [order_two_mod_twenty_one]; decide⟩
  have h := postprocessRegister_nearest (a := 2) (N := 21) (m := 8)
    (by decide) (by decide) (by decide)
    (by norm_num [Nat.cast_ofNat, order_two_mod_twenty_one]) j
    (by norm_num [j, Nat.cast_ofNat, order_two_mod_twenty_one])
    (by simpa only [Nat.cast_ofNat, order_two_mod_twenty_one] using (by decide : Even 6))
    (by norm_num [Nat.cast_ofNat, order_two_mod_twenty_one])
  norm_num [Nat.cast_ofNat, order_two_mod_twenty_one, j] at h
  exact h

/- Runtime checks exercise the actual optimized consumer, not a separately specified evaluator. -/
#guard postprocess 2 21 8 43 == some 7
#guard postprocess 2 15 8 64 == some 3
#guard postprocess 2 15 8 128 == none

example : ProperFactor 21 7 := postprocess_sound rounded_non_dyadic_factor

end SQIRTests.ShorMathIntegration
