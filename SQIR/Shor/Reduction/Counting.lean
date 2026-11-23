/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Reduction.LocalOrders
public import ForMathlib.RingTheory.ZMod.OrderValuation

/-! # Counting favorable bases in the actual positive sampling interval -/

@[expose] public section
noncomputable section
namespace SQIR.Shor.GoodBases
open scoped Classical

def coprimeIndices (N : ℕ) : Finset (Fin (N - 1)) :=
  Finset.univ.filter (fun i => (i.val + 1).Coprime N)

def goodOrderIndices (N : ℕ) : Finset (Fin (N - 1)) :=
  Finset.univ.filter (fun i => GoodOrder N (i.val + 1))

/-- Ring CRT induces the corresponding unit-group equivalence. -/
def crtUnits {u v : ℕ} (h : u.Coprime v) :
    (ZMod (u * v))ˣ ≃* (ZMod u)ˣ × (ZMod v)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem crtUnits_val {u v : ℕ} [NeZero (u * v)] (h : u.Coprime v)
    (x : (ZMod (u * v))ˣ) :
    ((crtUnits h x).1 : ZMod u) = ((x : ZMod (u * v)).val : ZMod u) ∧
      ((crtUnits h x).2 : ZMod v) = ((x : ZMod (u * v)).val : ZMod v) := by
  have hh := map_natCast (ZMod.chineseRemainder h) (x : ZMod (u * v)).val
  rw [ZMod.natCast_zmod_val] at hh
  change ((ZMod.chineseRemainder h) (x : ZMod (u * v))).1 = _ ∧
    ((ZMod.chineseRemainder h) (x : ZMod (u * v))).2 = _
  exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩

theorem unit_val_pos {N : ℕ} (hN : 1 < N) (x : (ZMod N)ˣ) :
    0 < (x : ZMod N).val := by
  have hc := ZMod.val_coe_unit_coprime x
  by_contra hh
  have hx : (x : ZMod N).val = 0 := by omega
  simp only [hx, Nat.coprime_zero_left] at hc
  omega

/-- Units are indexed by their actual positive representative minus one. -/
def unitIndex {N : ℕ} [NeZero N] (hN : 1 < N) (x : (ZMod N)ˣ) : Fin (N - 1) :=
  ⟨(x : ZMod N).val - 1, by
    have := ZMod.val_lt (x : ZMod N)
    have := unit_val_pos hN x
    omega⟩

@[simp] theorem unitIndex_val_add_one {N : ℕ} [NeZero N] (hN : 1 < N)
    (x : (ZMod N)ˣ) : (unitIndex hN x).val + 1 = (x : ZMod N).val := by
  have := unit_val_pos hN x
  simp only [unitIndex]
  omega

theorem unitIndex_injective {N : ℕ} [NeZero N] (hN : 1 < N) :
    Function.Injective (unitIndex hN) := by
  intro x y hxy
  have h := congrArg (fun i : Fin (N - 1) => i.val + 1) hxy
  simp only [unitIndex_val_add_one] at h
  apply Units.ext
  rw [← ZMod.natCast_zmod_val (x : ZMod N), ← ZMod.natCast_zmod_val (y : ZMod N), h]

/-- This interval's coprime indices are exactly the unit group, without a zero sample. -/
theorem image_unitIndex {N : ℕ} [NeZero N] (hN : 1 < N) :
    Finset.univ.image (unitIndex hN) = coprimeIndices N := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, coprimeIndices,
    Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    rw [unitIndex_val_add_one]
    exact ZMod.val_coe_unit_coprime x
  · intro hi
    refine ⟨ZMod.unitOfCoprime (i.val + 1) hi, ?_⟩
    apply Fin.ext
    have hlt : i.val + 1 < N := by have := i.isLt; omega
    simp only [unitIndex, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt]
    omega

@[simp] theorem card_coprimeIndices {N : ℕ} (hN : 1 < N) :
    (coprimeIndices N).card = N.totient := by
  let : NeZero N := ⟨by omega⟩
  rw [← image_unitIndex hN, Finset.card_image_of_injective _ (unitIndex_injective hN),
    Finset.card_univ, ZMod.card_units_eq_totient]

/-- Every sampled nonunit already yields a proper factor in the initial gcd branch. -/
theorem favorable_of_not_coprime {N : ℕ} (hN : 1 < N) (i : Fin (N - 1))
    (hi : ¬ (i.val + 1).Coprime N) : Favorable N (i.val + 1) := by
  apply Or.inl
  constructor
  · have hg : 0 < Nat.gcd (i.val + 1) N := Nat.gcd_pos_of_pos_left N (by omega)
    have hne : Nat.gcd (i.val + 1) N ≠ 1 := hi
    omega
  · constructor
    · have hg := Nat.gcd_le_left N (by omega : 0 < i.val + 1)
      have := i.isLt
      omega
    · exact Nat.gcd_dvd_right _ _

/-- Unequal local-order pairs inject into the actual sampled bases with favorable order. -/
theorem card_local_mismatch_le_goodOrderIndices {u v : ℕ} (hu : 2 < u) (hv : 2 < v)
    (h : u.Coprime v) [NeZero u] [NeZero v] [NeZero (u * v)] :
    (Finset.univ.filter (fun x : (ZMod u)ˣ × (ZMod v)ˣ =>
      multiplicity 2 (orderOf x.1) ≠ multiplicity 2 (orderOf x.2))).card ≤
        (goodOrderIndices (u * v)).card := by
  have hN : 1 < u * v := by nlinarith
  let f := fun x : (ZMod u)ˣ × (ZMod v)ˣ => unitIndex hN ((crtUnits h).symm x)
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    let z := (crtUnits h).symm x
    have hval := crtUnits_val h z
    have hzx : crtUnits h z = x := (crtUnits h).apply_symm_apply x
    rw [hzx] at hval
    have hne' : multiplicity 2 (orderOf ((z : ZMod (u * v)).val : ZMod u)) ≠
        multiplicity 2 (orderOf ((z : ZMod (u * v)).val : ZMod v)) := by
      rw [← hval.1, ← hval.2, orderOf_units, orderOf_units]
      exact hne
    have hg := goodOrder_of_local_multiplicity_ne hu hv h (ZMod.val_coe_unit_coprime z) hne'
    change f x ∈ goodOrderIndices (u * v)
    simp only [goodOrderIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [f, unitIndex_val_add_one] using hg
  · intro x _ y _ hxy
    exact (crtUnits h).symm.injective (unitIndex_injective hN hxy)

/-- A full odd-prime-power component gives favorable order for at least half the units. -/
theorem totient_le_two_mul_card_goodOrderIndices_of_prime_pow {p k v : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) (hv : 2 < v) (h : (p ^ k).Coprime v) :
    (p ^ k * v).totient ≤ 2 * (goodOrderIndices (p ^ k * v)).card := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let : NeZero v := ⟨by omega⟩
  let : NeZero (p ^ k * v) := ⟨Nat.mul_ne_zero (pow_ne_zero k hp.ne_zero) (by omega)⟩
  have hu : 2 < p ^ k := by
    have hpg : 2 < p := by have := hp.two_le; omega
    exact hpg.trans_le (le_self_pow₀ hp.one_lt.le hk.ne')
  have hc := ZMod.card_units_le_two_mul_card_orderOf_multiplicity_ne_prod
    hp hp2 hk (fun y : (ZMod v)ˣ => multiplicity 2 (orderOf y))
  calc
    (p ^ k * v).totient = Fintype.card (ZMod (p ^ k * v))ˣ :=
      (ZMod.card_units_eq_totient _).symm
    _ = Fintype.card ((ZMod (p ^ k))ˣ × (ZMod v)ˣ) :=
      Fintype.card_congr (crtUnits h).toEquiv
    _ ≤ 2 * (Finset.univ.filter (fun x : (ZMod (p ^ k))ˣ × (ZMod v)ˣ =>
        multiplicity 2 (orderOf x.1) ≠ multiplicity 2 (orderOf x.2))).card := hc
    _ ≤ 2 * (goodOrderIndices (p ^ k * v)).card :=
      Nat.mul_le_mul_left 2 (card_local_mismatch_le_goodOrderIndices hu hv h)

/-- Odd moduli which are not prime powers have favorable order for at least half their units. -/
theorem totient_le_two_mul_card_goodOrderIndices {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hnot : ¬IsPrimePow N) : N.totient ≤ 2 * (goodOrderIndices N).card := by
  obtain ⟨p, k, v, hp, hk, hv, hcop, hprod⟩ :=
    Nat.exists_prime_pow_coprime_factors_of_not_isPrimePow hN hnot
  have hpdiv : p ∣ N := by
    rw [← hprod]
    exact dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') v
  have hp2 : p ≠ 2 := by
    intro hh
    subst p
    exact hodd.not_two_dvd_nat hpdiv
  have hvodd : Odd v := (Nat.odd_mul.mp (hprod ▸ hodd)).2
  obtain ⟨j, hj⟩ := hvodd
  have hv2 : 2 < v := by omega
  rw [← hprod]
  exact totient_le_two_mul_card_goodOrderIndices_of_prime_pow hp hp2 hk hv2 hcop

/-- Source half-count: at least half of the actual positive base interval is favorable.
Nonunits are counted through the initial gcd branch, and units through unequal local orders. -/
theorem card_interval_le_two_mul_card_favorable {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hnot : ¬IsPrimePow N) : N - 1 ≤ 2 * (favorableIndices N).card := by
  have hg := totient_le_two_mul_card_goodOrderIndices hN hodd hnot
  have hdis : Disjoint (goodOrderIndices N) (Finset.univ \ coprimeIndices N) := by
    apply Finset.disjoint_left.mpr
    intro i hi hni
    have hgood := (Finset.mem_filter.mp hi).2
    have hcop : i ∈ coprimeIndices N := by
      simp only [coprimeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hgood.1
    exact (Finset.mem_sdiff.mp hni).2 hcop
  have hsub : goodOrderIndices N ∪ (Finset.univ \ coprimeIndices N) ⊆ favorableIndices N := by
    intro i hi
    simp only [favorableIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hi with hgood | hnon
    · exact Or.inr (Finset.mem_filter.mp hgood).2
    · apply favorable_of_not_coprime hN i
      intro hc
      apply (Finset.mem_sdiff.mp hnon).2
      simp only [coprimeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hc
  have hp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (coprimeIndices N))
  simp only [Finset.card_univ, Fintype.card_fin, card_coprimeIndices hN] at hp
  omega

/-- The uniform source sampler chooses a favorable base with probability at least one half. -/
theorem uniform_favorable_probability_half {N : ℕ} [NeZero (N - 1)]
    (hN : 1 < N) (hodd : Odd N) (hnot : ¬IsPrimePow N) :
    (1 : ℝ) / 2 ≤
      (((ProbDistribution.uniform : ProbDistribution (Fin (N - 1))).toPMF).toOuterMeasure
        {i | Favorable N (i.val + 1)}).toReal := by
  rw [uniform_favorable_probability]
  have hn : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (show 0 < N - 1 by omega)
  apply (le_div_iff₀ hn).mpr
  have hc : ((N - 1 : ℕ) : ℝ) ≤ 2 * ((favorableIndices N).card : ℝ) := by
    exact_mod_cast card_interval_le_two_mul_card_favorable hN hodd hnot
  nlinarith

end SQIR.Shor.GoodBases
