/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Examples.Bell

/-! # The second source teleportation graph

The measurement is a linear effect for a selected outcome. Correctness retains the
source's unnormalized Bell resource and effects, rather than asserting a measured
program's probabilities or trace preservation.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
open Examples
namespace ZX

noncomputable def bellMeasurement (a b : Nat) : ZX 2 0 :=
  cnotRaw.compose ((zSpider 1 0 ((a : ℝ) * Real.pi)).stack
    (xSpider 1 0 ((b : ℝ) * Real.pi)))

noncomputable def teleportation2 (a b : Nat) : ZX 1 1 :=
  (wire.stack bellStatePrep).compose ((bellMeasurement a b).stack
    ((xSpider 1 1 ((b : ℝ) * Real.pi)).compose (zSpider 1 1 ((a : ℝ) * Real.pi))))

/-- The source's yanking equation remains valid around arbitrary rectangular maps. -/
theorem yank_left_context {n m : Nat} (d : ZX n 1) (e : ZX 1 m) :
    Exact ((d.stack cup).compose (cap.stack e))
      ((d.compose e).cast (Nat.add_zero n).symm (Nat.zero_add m).symm) := by
  change _ = _
  ext y x
  have hi : (SQIR.Register.splitAdd n 0 x).1 = registerCast (Nat.add_zero n).symm x := by
    funext q
    simp only [splitAdd_fst_apply, registerCast_apply]
    rfl
  have ho : (SQIR.Register.splitAdd 0 m y).2 = registerCast (Nat.zero_add m).symm y := by
    funext q
    simp only [splitAdd_snd_apply, registerCast_apply]
    congr 1
    apply Fin.ext
    simp
  have hh (a b c : Bool) : (SQIR.Register.splitAdd 1 2 (Examples.bits3 a b c)).1 =
      constant 1 a := by funext q; fin_cases q; rfl
  have ht (a b c : Bool) : (SQIR.Register.splitAdd 2 1 (Examples.bits3 a b c)).2 =
      constant 1 c := by funext q; fin_cases q; rfl
  have hp0 (a b c : Bool) : (SQIR.Register.splitAdd 2 1 (Examples.bits3 a b c)).1 0 = a := rfl
  have hp1 (a b c : Bool) : (SQIR.Register.splitAdd 2 1 (Examples.bits3 a b c)).1 1 = b := rfl
  have hq0 (a b c : Bool) : (SQIR.Register.splitAdd 1 2 (Examples.bits3 a b c)).2 0 = b := rfl
  have hq1 (a b c : Bool) : (SQIR.Register.splitAdd 1 2 (Examples.bits3 a b c)).2 1 = c := rfl
  simp only [denote_compose, denote_stack, denote_cup, denote_cap, denote_cast,
    Matrix.submatrix_apply, Matrix.mul_apply, Nat.reduceAdd,
    sum_register_one, tensor_apply, hi, ho, cap_entry, cupMatrix]
  rw [Examples.sum_register_three]
  simp only [hh, ht, hp0, hp1, hq0, hq1, Bool.true_eq_false, Bool.false_eq_true,
    ite_true, ite_false, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- The Bell effect is a corrected compact effect with no hidden scalar quotient. -/
theorem bellMeasurement_eq (a b : Nat) :
    Exact (bellMeasurement a b)
      ((((zSpider 1 1 ((a : ℝ) * Real.pi)).compose
        (xSpider 1 1 ((b : ℝ) * Real.pi))).stack wire).compose cap) := by
  change _ = _
  ext y x
  simp only [bellMeasurement, denote_compose, denote_stack, denote_cnotRaw,
    Matrix.mul_smul, denote_zSpider, denote_xSpider, denote_wire, denote_cap]
  cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [Matrix.mul_apply, VyZX.sum_register_two, sum_register_one, tensor_apply,
      cnotMatrix_apply, zSpiderMatrix, xSpider_one_zero,
      xSpider_one_one, cap_entry, constant, VyZX.bits2, Matrix.one_apply,
      SQIR.Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk,
      funext_iff, Fin.forall_fin_succ, h0, h1]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]
  all_goals ring

/-- The literal second source graph is exact identity for every integer outcome label. -/
theorem teleportation2_correct (a b : Nat) : Exact (teleportation2 a b) wire := by
  change _ = _
  have hp := bellStatePrep_correct
  change bellStatePrep.denote = cup.denote at hp
  simp only [teleportation2, denote_compose, denote_stack, hp, denote_cup]
  ext y x
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [bellMeasurement, denote_compose, denote_stack, denote_cnotRaw,
      denote_zSpider, denote_xSpider, denote_wire, Matrix.mul_apply,
      Examples.sum_register_three, VyZX.sum_register_two, sum_register_one,
      tensor_apply, cnotMatrix_apply,
      zSpiderMatrix, xSpider_one_zero, xSpider_one_one, cupMatrix, Matrix.one_apply,
      constant, VyZX.bits2, Examples.bits3, SQIR.Register.splitAdd,
      finSumFinEquiv, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_mk, funext_iff, Fin.forall_fin_succ, hy, hx]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq, phase_nat_pi_sq, phase_pi_nat_sq]

/-- The Boolean-outcome specialization stated by the source example. -/
theorem teleportation2_bool_correct (a b : Bool) :
    Exact (teleportation2 a.toNat b.toNat) wire := teleportation2_correct _ _

end ZX
end VyZX
