/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ForMathlib.Data.ZMod.Order

/-! # Downstream-shaped modular-order and factor-recovery acceptance checks -/
namespace SQIRTests.ShorOrder

/-- A real modular-order proof, without assuming the period returned by an order finder. -/
theorem order_two_mod_fifteen : orderOf (2 : ZMod 15) = 4 := by
  apply (ZMod.orderOf_natCast_eq_iff (by decide : 1 < 15) (by decide : 0 < 4)).mpr
  constructor
  · norm_num
  · intro k hk hp
    by_contra hh
    have hk4 : k < 4 := by omega
    interval_cases k <;> norm_num at *

/-- The arithmetic orbit bridge scales independently of the magnitudes of the exponents. -/
example (i j : ℕ) : 2^i % 15 = 2^j % 15 ↔ i%4 = j%4 := by
  simpa only [Nat.cast_ofNat, order_two_mod_fifteen] using
    (ZMod.pow_mod_eq_pow_mod_iff (N := 15) (a := 2) (i := i) (j := j) (by decide))

/-- Zero is a period exponent and must not be accidentally rejected by divisibility APIs. -/
example : 2^0 % 15 = 1 := by
  rw [ZMod.pow_mod_eq_one_iff_orderOf_dvd (by decide : 1 < 15), Nat.cast_ofNat, order_two_mod_fifteen]
  exact dvd_zero _

/-- The modular orbit is an injective computational-basis family on one exact period. -/
example : Function.Injective (fun i : Fin 4 => 2^i.val % 15) := by
  have hc : orderOf ((2 : ℕ) : ZMod 15) = 4 := by
    simpa only [Nat.cast_ofNat] using order_two_mod_fifteen
  rw [← hc]
  exact ZMod.pow_mod_injective (N := 15) (a := 2) (by decide)

/-- The actual classical candidates from the recovered order are both proper divisors. -/
example : 1 < Nat.gcd 15 (2^(4/2)-1) ∧ Nat.gcd 15 (2^(4/2)-1) < 15 := by
  have h := ZMod.gcd_half_order_sub_one_proper (N := 15) (a := 2)
    (by decide) (by decide) (by simpa only [Nat.cast_ofNat, order_two_mod_fifteen] using (by decide : Even 4))
    (by norm_num [Nat.cast_ofNat, order_two_mod_fifteen])
  simpa only [Nat.cast_ofNat, order_two_mod_fifteen] using h

example : Nat.gcd 15 (2^(4/2)-1) = 3 ∧ Nat.gcd 15 (2^(4/2)+1) = 5 := by decide

/-- Squarefreeness is unnecessary: a nontrivial root modulo eight also gives proper factors. -/
example : 1 < Nat.gcd 8 (3-1) ∧ Nat.gcd 8 (3-1) < 8 :=
  Nat.gcd_sub_one_proper_of_sq_mod (by decide) (by decide) (by decide) (by decide)

/-- The -1 obstruction is real: its plus candidate is the entire modulus. -/
example : 14^2 % 15 = 1 ∧ Nat.gcd 15 (14+1) = 15 := by decide

end SQIRTests.ShorOrder
