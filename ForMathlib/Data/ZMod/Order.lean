/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.Data.Nat.ModEqFactor
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement

/-! # Natural modular powers and multiplicative order

Bridge the executable natural-number `pow`/`mod` interface to the existing group-theoretic
order on `ZMod` and its unit group. No separate search-based notion of order is introduced.
-/

@[expose] public section
namespace ZMod

/-- The natural modular-power test has the same exact meaning as the residue-ring equation. -/
theorem natCast_pow_eq_one_iff_mod {N a k : ℕ} (hN : 1 < N) :
    (a : ZMod N)^k = 1 ↔ a^k % N = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, natCast_eq_natCast_iff']
  simp [Nat.mod_eq_of_lt hN]

/-- A positive successful modular-power test already certifies that the base is a unit. -/
theorem coprime_of_pow_mod_eq_one {N a r : ℕ} (hN : 1 < N) (hr : 0 < r)
    (hpow : a^r % N = 1) : a.Coprime N := by
  apply (isUnit_iff_coprime a N).mp
  exact (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨r, hr, (natCast_pow_eq_one_iff_mod hN).mpr hpow⟩).isUnit

/-- Passing from a coprime natural base to the unit group preserves its order. -/
theorem orderOf_natCast_eq_unitOfCoprime {N a : ℕ} (ha : a.Coprime N) :
    orderOf (a : ZMod N) = orderOf (unitOfCoprime a ha) := by
  simpa only [coe_unitOfCoprime] using (orderOf_units (y := unitOfCoprime a ha))

/-- A coprime natural base has finite multiplicative order for nonzero modulus. -/
theorem natCast_isOfFinOrder {N a : ℕ} [NeZero N] (ha : a.Coprime N) :
    IsOfFinOrder (a : ZMod N) := by
  rw [← orderOf_pos_iff, orderOf_natCast_eq_unitOfCoprime ha]
  exact orderOf_pos _

theorem orderOf_natCast_pos {N a : ℕ} [NeZero N] (ha : a.Coprime N) :
    0 < orderOf (a : ZMod N) := (natCast_isOfFinOrder ha).orderOf_pos

/-- Euler's totient is a proved multiple of the exact period. -/
theorem orderOf_natCast_dvd_totient {N a : ℕ} [NeZero N] (ha : a.Coprime N) :
    orderOf (a : ZMod N) ∣ N.totient := by
  rw [orderOf_natCast_eq_unitOfCoprime ha, ← card_units_eq_totient N]
  exact orderOf_dvd_card

/-- The period fits strictly inside the modulus, as required by the order register. -/
theorem orderOf_natCast_lt {N a : ℕ} (hN : 1 < N) (ha : a.Coprime N) :
    orderOf (a : ZMod N) < N := by
  let : NeZero N := ⟨by omega⟩
  rw [orderOf_natCast_eq_unitOfCoprime ha]
  calc
    _ ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
    _ = N.totient := card_units_eq_totient N
    _ < N := Nat.totient_lt N hN

/-- The periodicity certificate consumed by classical postprocessing, including exponent zero. -/
theorem pow_mod_eq_one_iff_orderOf_dvd {N a k : ℕ} (hN : 1 < N) :
    a^k % N = 1 ↔ orderOf (a : ZMod N) ∣ k := by
  rw [← natCast_pow_eq_one_iff_mod hN, orderOf_dvd_iff_pow_eq_one]

/-- Equality of modular orbit entries is precisely equality of exponents modulo the period. -/
theorem pow_mod_eq_pow_mod_iff {N a i j : ℕ} [NeZero N] (ha : a.Coprime N) :
    a^i % N = a^j % N ↔ i % orderOf (a : ZMod N) = j % orderOf (a : ZMod N) := by
  have h := (natCast_isOfFinOrder ha).pow_inj_mod (n := i) (m := j)
  simpa only [← Nat.cast_pow, natCast_eq_natCast_iff'] using h

/-- Orbit states labelled by one period have distinct computational-basis values. -/
theorem pow_mod_injective {N a : ℕ} [NeZero N] (ha : a.Coprime N) :
    Function.Injective (fun i : Fin (orderOf (a : ZMod N)) => a^i.val % N) := by
  intro i j hij
  apply Fin.ext
  have h := (pow_mod_eq_pow_mod_iff ha).mp hij
  simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h

/-- Exact source-style minimal-positive order, with all modular tests exposed as naturals. -/
theorem orderOf_natCast_eq_iff {N a r : ℕ} (hN : 1 < N) (hr : 0 < r) :
    orderOf (a : ZMod N) = r ↔
      a^r % N = 1 ∧ ∀ k, 0 < k → a^k % N = 1 → r ≤ k := by
  rw [orderOf_eq_iff hr]
  constructor
  · rintro ⟨h, hmin⟩
    refine ⟨(natCast_pow_eq_one_iff_mod hN).mp h, fun k hk hp => ?_⟩
    by_contra hn
    exact hmin k (by omega) hk ((natCast_pow_eq_one_iff_mod hN).mpr hp)
  · rintro ⟨h, hmin⟩
    exact ⟨(natCast_pow_eq_one_iff_mod hN).mpr h, fun k hkr hk hp =>
      (Nat.not_le_of_lt hkr) (hmin k hk ((natCast_pow_eq_one_iff_mod hN).mp hp))⟩

/-- Half of a positive even multiplicative order is not already a period. -/
theorem half_order_pow_mod_ne_one {N a : ℕ} (hN : 1 < N) (ha : a.Coprime N)
    (heven : Even (orderOf (a : ZMod N))) :
    a^(orderOf (a : ZMod N)/2) % N ≠ 1 := by
  let : NeZero N := ⟨by omega⟩
  have hr := orderOf_natCast_pos ha
  have he := heven.two_dvd
  have hm := Nat.mod_eq_zero_of_dvd he
  intro h
  have hd := (pow_mod_eq_one_iff_orderOf_dvd hN).mp h
  have hh : 0 < orderOf (a : ZMod N)/2 := by omega
  have hl := Nat.le_of_dvd hh hd
  omega

/-- The half-order power is an actual square root of one modulo the modulus. -/
theorem half_order_pow_sq_mod {N a : ℕ} (hN : 1 < N)
    (heven : Even (orderOf (a : ZMod N))) :
    (a^(orderOf (a : ZMod N)/2))^2 % N = 1 := by
  rw [← pow_mul, Nat.div_mul_cancel heven.two_dvd]
  exact (natCast_pow_eq_one_iff_mod hN).mp (pow_orderOf_eq_one (a : ZMod N))

/-- The exact classical reduction consumed after successful order recovery. -/
theorem gcd_half_order_sub_one_proper {N a : ℕ} (hN : 1 < N) (ha : a.Coprime N)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    1 < Nat.gcd N (a^(orderOf (a : ZMod N)/2)-1) ∧
      Nat.gcd N (a^(orderOf (a : ZMod N)/2)-1) < N :=
  Nat.gcd_sub_one_proper_of_sq_mod hN (half_order_pow_sq_mod hN heven)
    (half_order_pow_mod_ne_one hN ha heven) hneg

theorem gcd_half_order_add_one_proper {N a : ℕ} (hN : 1 < N) (ha : a.Coprime N)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    1 < Nat.gcd N (a^(orderOf (a : ZMod N)/2)+1) ∧
      Nat.gcd N (a^(orderOf (a : ZMod N)/2)+1) < N :=
  Nat.gcd_add_one_proper_of_sq_mod hN (half_order_pow_sq_mod hN heven)
    (half_order_pow_mod_ne_one hN ha heven) hneg

end ZMod
