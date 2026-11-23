/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

/-! # Proper factors from a nontrivial modular square root of one

The output is the exact natural gcd used by factorization postprocessing. Both signs yield
proper factors; no primality, squarefreeness, or factorization of the modulus is assumed.
-/

@[expose] public section
namespace Nat

/-- A divisor of a product which divides neither factor has a proper gcd with each factor. -/
theorem gcd_proper_of_dvd_mul {N u v : ℕ} (hN : 0 < N) (h : N ∣ u*v)
    (hu : ¬N ∣ u) (hv : ¬N ∣ v) : 1 < gcd N u ∧ gcd N u < N := by
  have hp : 0 < gcd N u := gcd_pos_of_pos_left _ hN
  have hn : gcd N u ≠ N := by
    intro he
    exact hu (he ▸ gcd_dvd_right N u)
  have h1 : gcd N u ≠ 1 := by
    intro he
    have hc : N.Coprime u := he
    exact hv (hc.dvd_mul_left.mp h)
  constructor
  · omega
  · have hh := gcd_le_left u hN
    omega

/-- The modular `-1` test has a subtraction-free divisibility form. -/
theorem mod_ne_pred_iff_not_dvd_add_one {x N : ℕ} (hN : 0 < N) :
    x % N ≠ N-1 ↔ ¬N ∣ x+1 := by
  have hmod : x % N < N := mod_lt _ hN
  have he : (x+1)%N = (x%N+1)%N := (mod_add_mod x N 1).symm
  constructor
  · intro hn hd
    have hz : (x%N+1)%N = 0 := by rw [← he]; exact mod_eq_zero_of_dvd hd
    by_cases ht : x%N+1 < N
    · rw [mod_eq_of_lt ht] at hz
      omega
    · omega
  · intro hn heq
    apply hn
    apply dvd_of_mod_eq_zero
    rw [he, heq]
    have : N-1+1 = N := by omega
    rw [this, mod_self]

/-- The minus-sign gcd is a proper factor for any nontrivial square root of one modulo N. -/
theorem gcd_sub_one_proper_of_sq_mod {x N : ℕ} (hN : 1 < N)
    (hsq : x^2 % N = 1) (hone : x%N ≠ 1) (hneg : x%N ≠ N-1) :
    1 < gcd N (x-1) ∧ gcd N (x-1) < N := by
  have hx : 1 ≤ x := by
    by_contra hh
    have hz : x = 0 := by omega
    simp [hz] at hsq
  have hm : x^2 ≡ 1 [MOD N] := by simpa [ModEq, mod_eq_of_lt hN] using hsq
  have hd : N ∣ (x-1)*(x+1) := by
    have hdiff : (x-1)*(x+1) = x^2-1 := by
      have hxs := Nat.sub_add_cancel hx
      have hxx : 1 ≤ x^2 := by nlinarith
      have hsqsub := Nat.sub_add_cancel hxx
      nlinarith
    rw [hdiff]
    exact hm.symm.dvd'
  have hminus : ¬N ∣ x-1 := by
    intro hh
    have hm' : 1 ≡ x [MOD N] := (modEq_iff_dvd' hx).mpr hh
    exact hone (by simpa [ModEq, mod_eq_of_lt hN] using hm'.symm)
  exact gcd_proper_of_dvd_mul (by omega) hd hminus
    ((mod_ne_pred_iff_not_dvd_add_one (by omega)).mp hneg)

/-- The plus-sign gcd is also a proper factor under the same exact modular hypotheses. -/
theorem gcd_add_one_proper_of_sq_mod {x N : ℕ} (hN : 1 < N)
    (hsq : x^2 % N = 1) (hone : x%N ≠ 1) (hneg : x%N ≠ N-1) :
    1 < gcd N (x+1) ∧ gcd N (x+1) < N := by
  have hx : 1 ≤ x := by
    by_contra hh
    have hz : x = 0 := by omega
    simp [hz] at hsq
  have hm : x^2 ≡ 1 [MOD N] := by simpa [ModEq, mod_eq_of_lt hN] using hsq
  have hd : N ∣ (x+1)*(x-1) := by
    have hdiff : (x+1)*(x-1) = x^2-1 := by
      have hxs := Nat.sub_add_cancel hx
      have hxx : 1 ≤ x^2 := by nlinarith
      have hsqsub := Nat.sub_add_cancel hxx
      nlinarith
    rw [hdiff]
    exact hm.symm.dvd'
  have hminus : ¬N ∣ x-1 := by
    intro hh
    have hm' : 1 ≡ x [MOD N] := (modEq_iff_dvd' hx).mpr hh
    exact hone (by simpa [ModEq, mod_eq_of_lt hN] using hm'.symm)
  exact gcd_proper_of_dvd_mul (by omega) hd
    ((mod_ne_pred_iff_not_dvd_add_one (by omega)).mp hneg) hminus

end Nat
