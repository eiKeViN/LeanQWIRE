/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Shor.Reduction.Postprocess
public import ForMathlib.Data.Nat.Factorization.CoprimeSplit
public import ForPhyslib.QuantumInfo.ClassicalInfo.DistributionPMF

/-! # Constructive favorable bases for Shor's classical reduction

For odd moduli which are not prime powers, a coprime prime-power split and the
Chinese remainder theorem construct two actual favorable bases in [1,N).
This proves nonzero favorable mass, not the sharper source half-mass theorem.
-/
@[expose] public section
noncomputable section
namespace SQIR.Shor.GoodBases
open scoped Classical

/-- Exact conditions needed by the already verified order-to-factor reduction. -/
def GoodOrder (N a : ℕ) : Prop :=
  a.Coprime N ∧ Even (orderOf (a : ZMod N)) ∧
    a^(orderOf (a : ZMod N)/2) % N ≠ N-1

/-- Either the initial gcd already factors N, or order finding has a favorable base. -/
def Favorable (N a : ℕ) : Prop := ProperFactor N (Nat.gcd a N) ∨ GoodOrder N a

/-- The exact [1,N) sampling interface, using the source's +1 offset. -/
def favorableIndices (N : ℕ) : Finset (Fin (N-1)) :=
  Finset.univ.filter (fun i => Favorable N (i.val+1))

/-- A favorable unit base feeds the actual executable source factor routine. -/
theorem factor_of_goodOrder {N a : ℕ} (hN : 1 < N) (h : GoodOrder N a) :
    factor a N (orderOf (a : ZMod N)) =
      some (Nat.gcd (a^(orderOf (a : ZMod N)/2)-1) N) :=
  factor_of_good_order hN h.1 h.2.1 h.2.2

/-- A definite CRT residue, with no assumed existence of favorable bases. -/
def crtRoot {u v : ℕ} (h : u.Coprime v) : ZMod (u*v) :=
  (ZMod.chineseRemainder h).symm (1,-1)

theorem crtRoot_square {u v : ℕ} (h : u.Coprime v) : crtRoot h ^ 2 = 1 := by
  apply (ZMod.chineseRemainder h).injective
  simp [crtRoot]

theorem crtRoot_ne_one {u v : ℕ} (hv : 2 < v) (h : u.Coprime v) : crtRoot h ≠ 1 := by
  intro he
  have ht := congrArg (fun z => ((ZMod.chineseRemainder h) z).2) he
  have hn : (-1 : ZMod v) ≠ 1 := by
    intro hh
    have hm := (ZMod.neg_one_eq_one_iff (n := v)).mp hh
    omega
  exact hn (by simpa [crtRoot] using ht)

theorem crtRoot_ne_neg_one {u v : ℕ} (hu : 2 < u) (h : u.Coprime v) : crtRoot h ≠ -1 := by
  intro he
  have ht := congrArg (fun z => ((ZMod.chineseRemainder h) z).1) he
  have hn : (-1 : ZMod u) ≠ 1 := by
    intro hh
    have hm := (ZMod.neg_one_eq_one_iff (n := u)).mp hh
    omega
  exact hn (by simpa [crtRoot] using ht.symm)

/-- Any nontrivial modular involution has exact multiplicative order two. -/
theorem orderOf_eq_two_of_square {N : ℕ} (x : ZMod N) (hsq : x^2=1) (h1 : x≠1) :
    orderOf x = 2 := by
  apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
  refine ⟨hsq, ?_⟩
  intro k hk hkpos
  have : k = 1 := by omega
  simpa [this] using h1

/-- A nontrivial involution has a representative which is a good Shor base. -/
theorem goodOrder_of_square {N : ℕ} (hN : 1 < N) (x : ZMod N)
    (hsq : x^2=1) (h1 : x≠1) (hm : x≠-1) : GoodOrder N x.val := by
  let : NeZero N := ⟨by omega⟩
  have ho : orderOf (x.val : ZMod N) = 2 := by
    rw [ZMod.natCast_zmod_val]
    exact orderOf_eq_two_of_square x hsq h1
  have hp : x.val^2 % N = 1 := by
    apply (ZMod.natCast_pow_eq_one_iff_mod hN).mp
    simpa only [ZMod.natCast_zmod_val] using hsq
  refine ⟨ZMod.coprime_of_pow_mod_eq_one hN (by decide : 0 < 2) hp, ?_, ?_⟩
  · rw [ho]; decide
  · rw [ho]
    simp only [Nat.reduceDiv, pow_one]
    rw [Nat.mod_eq_of_lt (ZMod.val_lt x)]
    intro he
    apply hm
    rw [← ZMod.natCast_zmod_val x, he]
    have headd : ((N-1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    simpa only [Nat.cast_one] using (eq_neg_iff_add_eq_zero.mpr headd)

/-- The constructed representative belongs to the actual positive sampling interval. -/
theorem val_pos_of_square {N : ℕ} (hN : 1 < N) (x : ZMod N) (hsq : x^2=1) :
    0 < x.val := by
  let : NeZero N := ⟨by omega⟩
  let : Fact (1 < N) := ⟨hN⟩
  by_contra hn
  have hv : x.val = 0 := by omega
  have hx : x = 0 := by rw [← ZMod.natCast_zmod_val x, hv]; simp
  simp [hx] at hsq

/-- A genuine CRT split supplies two distinct favorable positive bases. -/
theorem two_le_card_favorable_of_coprime {u v : ℕ} (hu : 2 < u) (hv : 2 < v)
    (h : u.Coprime v) : 2 ≤ (favorableIndices (u*v)).card := by
  have hN : 1 < u*v := by nlinarith
  let : NeZero (u*v) := ⟨by omega⟩
  let x := crtRoot h
  have hs : x^2 = 1 := crtRoot_square h
  have h1 : x ≠ 1 := crtRoot_ne_one hv h
  have hm : x ≠ -1 := crtRoot_ne_neg_one hu h
  have hxneg : x ≠ -x := by
    intro he
    have hh := congrArg (fun z => ((ZMod.chineseRemainder h) z).1) he
    have hn : (-1 : ZMod u) ≠ 1 := by
      intro hh
      have := (ZMod.neg_one_eq_one_iff (n := u)).mp hh
      omega
    exact hn (by simpa [x, crtRoot] using hh.symm)
  have hn1 : -x ≠ 1 := fun hh => hm (neg_eq_iff_eq_neg.mp hh)
  have hnm : -x ≠ -1 := fun hh => h1 (neg_injective hh)
  have hns : (-x)^2 = 1 := by simpa only [neg_sq] using hs
  have hxpos := val_pos_of_square hN x hs
  have hnpos := val_pos_of_square hN (-x) hns
  have hxlt := ZMod.val_lt x
  have hnlt := ZMod.val_lt (-x)
  let i : Fin (u*v-1) := ⟨x.val-1, by omega⟩
  let j : Fin (u*v-1) := ⟨(-x).val-1, by omega⟩
  have hi : i.val+1 = x.val := by dsimp [i]; omega
  have hj : j.val+1 = (-x).val := by dsimp [j]; omega
  have him : i ∈ favorableIndices (u*v) := by
    simp only [favorableIndices, Finset.mem_filter, Finset.mem_univ, true_and, hi]
    exact Or.inr (goodOrder_of_square hN x hs h1 hm)
  have hjm : j ∈ favorableIndices (u*v) := by
    simp only [favorableIndices, Finset.mem_filter, Finset.mem_univ, true_and, hj]
    exact Or.inr (goodOrder_of_square hN (-x) hns hn1 hnm)
  have hij : i ≠ j := by
    intro he
    have hh := congrArg (fun z : Fin (u*v-1) => z.val+1) he
    rw [hi, hj] at hh
    apply hxneg
    simpa only [ZMod.natCast_zmod_val] using
      congrArg (fun n : ℕ => (n : ZMod (u*v))) hh
  have hsub : {i,j} ⊆ favorableIndices (u*v) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact him
    · exact hjm
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_pair hij] using hc

/-- Every intended odd, non-prime-power input has at least two actual favorable bases.
This is a proved weaker bound than the source's half-of-all-bases theorem. -/
theorem two_le_card_favorable {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hnot : ¬IsPrimePow N) : 2 ≤ (favorableIndices N).card := by
  obtain ⟨u,v,hu,hv,hcop,hmul⟩ := Nat.exists_coprime_factors_of_not_isPrimePow hN hnot
  have hod : Odd (u*v) := by simpa only [hmul] using hodd
  obtain ⟨ku,hku⟩ := (Nat.odd_mul.mp hod).1
  obtain ⟨kv,hkv⟩ := (Nat.odd_mul.mp hod).2
  rw [← hmul]
  exact two_le_card_favorable_of_coprime (by omega) (by omega) hcop

/-- Exact event mass under the same Fin(N-1), +1 uniform sampler used by source Main. -/
theorem uniform_favorable_probability (N : ℕ) [NeZero (N-1)] :
    (((ProbDistribution.uniform : ProbDistribution (Fin (N-1))).toPMF).toOuterMeasure
      {i | Favorable N (i.val+1)}).toReal =
        ((favorableIndices N).card : ℝ) / (N-1 : ℕ) := by
  simpa only [favorableIndices, Fintype.card_fin, Set.mem_ofPred_eq] using
    (ProbDistribution.uniform_event_probability (α := Fin (N-1))
      {i | Favorable N (i.val+1)})

/-- A concrete positive lower bound for every intended input, without assuming favorable mass.
The sharper uniform 1/2 bound is a separate outstanding 2-primary counting theorem. -/
theorem uniform_favorable_probability_lowerBound {N : ℕ} [NeZero (N-1)]
    (hN : 1 < N) (hodd : Odd N) (hnot : ¬IsPrimePow N) :
    (2 : ℝ) / (N-1 : ℕ) ≤
      (((ProbDistribution.uniform : ProbDistribution (Fin (N-1))).toPMF).toOuterMeasure
        {i | Favorable N (i.val+1)}).toReal := by
  rw [uniform_favorable_probability]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast two_le_card_favorable hN hodd hnot
  · positivity

end SQIR.Shor.GoodBases
