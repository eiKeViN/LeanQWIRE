/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Nontrivial coprime factors of numbers which are not prime powers -/
@[expose] public section
namespace Nat

/-- Retain the prime and exponent of a full prime-power component. This form also
provides the cyclic unit group needed in favorable-base counting. -/
theorem exists_prime_pow_coprime_factors_of_not_isPrimePow {N : ℕ} (hN : 1 < N)
    (hnot : ¬IsPrimePow N) :
    ∃ p k v : ℕ, p.Prime ∧ 0 < k ∧ 1 < v ∧ (p^k).Coprime v ∧ p^k*v = N := by
  let p := N.minFac
  have hp : p.Prime := minFac_prime (by omega)
  have hd : p ∣ N := minFac_dvd N
  have he : 0 < N.factorization p := hp.factorization_pos_of_dvd (by omega) hd
  have hv0 : 0 < N / p^(N.factorization p) := ordCompl_pos p (by omega)
  have hv1 : N / p^(N.factorization p) ≠ 1 := by
    intro hh
    exact hnot ((exists_ordCompl_eq_one_iff_isPrimePow (by omega)).mpr ⟨p,hp,hh⟩)
  exact ⟨p, N.factorization p, N / p^(N.factorization p), hp, he, by omega,
    (coprime_ordCompl hp (by omega)).pow_left _, ordProj_mul_ordCompl_eq_self N p⟩

/-- Split off a full prime-power component rather than an arbitrary prime divisor;
the complement is then coprime, including for nonsquarefree composite moduli. -/
theorem exists_coprime_factors_of_not_isPrimePow {N : ℕ} (hN : 1 < N)
    (hnot : ¬IsPrimePow N) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u.Coprime v ∧ u*v = N := by
  obtain ⟨p,k,v,hp,hk,hv,hcop,hprod⟩ :=
    exists_prime_pow_coprime_factors_of_not_isPrimePow hN hnot
  exact ⟨p^k,v,one_lt_pow₀ hp.one_lt (by omega),hv,hcop,hprod⟩

end Nat
