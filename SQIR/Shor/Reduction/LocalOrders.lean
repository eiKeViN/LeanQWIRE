/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Shor.Reduction.GoodBases
public import ForMathlib.Data.Nat.Factorization.HalfLCM

/-! # Unequal local 2-primary orders imply favorable CRT bases -/
@[expose] public section
namespace SQIR.Shor.GoodBases

/-- CRT identifies the actual global modular order with the lcm of the two local orders. -/
theorem orderOf_crt_natCast {u v a : ℕ} (h : u.Coprime v) :
    orderOf (a : ZMod (u*v)) = (orderOf (a : ZMod u)).lcm (orderOf (a : ZMod v)) := by
  have hh := (ZMod.chineseRemainder h).toMulEquiv.orderOf_eq (a : ZMod (u*v))
  have he : (ZMod.chineseRemainder h) (a : ZMod (u*v)) =
      ((a : ZMod u), (a : ZMod v)) := map_natCast _ a
  change orderOf ((ZMod.chineseRemainder h) (a : ZMod (u*v))) = _ at hh
  rw [he, Prod.orderOf_mk] at hh
  exact hh.symm

private theorem cast_pred_eq_neg_one {N : ℕ} (hN : 0 < N) :
    ((N-1 : ℕ) : ZMod N) = -1 := by
  have hh : ((N-1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  simpa only [Nat.cast_one] using (eq_neg_iff_add_eq_zero.mpr hh)

/-- At unequal local 2-primary depths, the lower-depth component is already one at
half the global order, ruling out the global value -1. -/
theorem goodOrder_of_local_factorization_lt {u v a : ℕ} (hu : 2 < u) (hv : 2 < v)
    (h : u.Coprime v) (ha : a.Coprime (u*v))
    (hlt : (orderOf (a : ZMod u)).factorization 2 < (orderOf (a : ZMod v)).factorization 2) :
    GoodOrder (u*v) a := by
  let : NeZero u := ⟨by omega⟩
  let : NeZero v := ⟨by omega⟩
  have hau : a.Coprime u := ha.coprime_dvd_right ⟨v,rfl⟩
  have hav : a.Coprime v := ha.coprime_dvd_right ⟨u, Nat.mul_comm _ _⟩
  have hru := ZMod.orderOf_natCast_pos hau
  have hrv := ZMod.orderOf_natCast_pos hav
  obtain ⟨h2, hhalf, _⟩ := Nat.half_lcm_divisibility_of_factorization_lt hru.ne' hrv.ne' hlt
  have horder := orderOf_crt_natCast (a := a) h
  rw [← horder] at h2 hhalf
  refine ⟨ha, even_iff_two_dvd.mpr h2, ?_⟩
  intro hneg
  have hN : 0 < u*v := by positivity
  have hglobal : (a : ZMod (u*v))^(orderOf (a : ZMod (u*v))/2) = -1 := by
    calc
      _ = ((a^(orderOf (a : ZMod (u*v))/2) : ℕ) : ZMod (u*v)) := (Nat.cast_pow _ _).symm
      _ = ((a^(orderOf (a : ZMod (u*v))/2) % (u*v) : ℕ) : ZMod (u*v)) :=
        (ZMod.natCast_mod _ _).symm
      _ = ((u*v-1 : ℕ) : ZMod (u*v)) := congrArg (fun n : ℕ => (n : ZMod (u*v))) hneg
      _ = -1 := cast_pred_eq_neg_one hN
  have hlocal : (a : ZMod u)^(orderOf (a : ZMod (u*v))/2) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hhalf
  have hmapped := congrArg (fun z => ((ZMod.chineseRemainder h) z).1) hglobal
  have hmap : (ZMod.chineseRemainder h) (a : ZMod (u*v)) =
      ((a : ZMod u), (a : ZMod v)) := map_natCast _ a
  simp only [map_pow, map_neg, map_one, hmap, Prod.pow_mk, Prod.fst_neg, Prod.fst_one] at hmapped
  rw [hlocal] at hmapped
  have hn := (ZMod.neg_one_eq_one_iff (n := u)).mp hmapped.symm
  omega

/-- Either mismatch direction yields the actual source favorable-order condition. -/
theorem goodOrder_of_local_multiplicity_ne {u v a : ℕ} (hu : 2 < u) (hv : 2 < v)
    (h : u.Coprime v) (ha : a.Coprime (u*v))
    (hne : multiplicity 2 (orderOf (a : ZMod u)) ≠ multiplicity 2 (orderOf (a : ZMod v))) :
    GoodOrder (u*v) a := by
  simp only [Nat.multiplicity_eq_factorization Nat.prime_two] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact goodOrder_of_local_factorization_lt hu hv h ha hlt
  · have hha : a.Coprime (v*u) := by simpa only [Nat.mul_comm] using ha
    have hh := goodOrder_of_local_factorization_lt hv hu h.symm hha hgt
    simpa only [Nat.mul_comm] using hh

end SQIR.Shor.GoodBases
