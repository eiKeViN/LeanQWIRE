/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Examples.FiniteSemantics
public import VyZX.Gates.GateRules

/-! # The source Bell preparation and first teleportation graph

These graphs have the unnormalized linear semantics of the source examples. Their
correctness equations do not assert an instrument or measurement probability law.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
open Examples
namespace ZX

/-- The source prepares an unnormalized Bell state using two unnormalized red states. -/
def bellStatePrep : ZX 0 2 :=
  (((xSpider 0 1 0).stack (xSpider 0 1 0)).compose (box.stack wire)).compose cnotRaw

/-- The two initial red amplitudes exactly cancel the raw CNOT normalization. -/
theorem bellStatePrep_correct : Exact bellStatePrep cup := by
  change bellStatePrep.denote = cup.denote
  have hh : hadamards 1 * xSpiderMatrix 0 1 0 = zSpiderMatrix 0 1 0 := by
    rw [xSpiderMatrix, hadamards_zero_matrix, Matrix.mul_one,
      ← Matrix.mul_assoc, hadamards_sq, Matrix.one_mul]
  simp only [bellStatePrep, denote_compose, denote_stack, denote_box, denote_wire,
    denote_xSpider, denote_cnotRaw, Matrix.smul_mul]
  rw [← tensor_mul, Matrix.one_mul, hh]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    VyZX.sum_register_two, cnotMatrix_apply, tensor_apply, register_two_eq_iff]
  cases h0 : y 0 <;> cases h1 : y 1 <;>
    simp [zSpider_zero_one, xSpider_zero_one, cnotBits_zero, cnotBits_one,
      SQIR.Register.splitAdd, finSumFinEquiv, VyZX.bits2, cupMatrix, h0, h1]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]

/-- The first source teleportation graph, with integer multiples of π for both outcomes. -/
noncomputable def teleportation (a b : Nat) : ZX 1 1 :=
  (cup.stack (zSpider 1 2 0)).compose
    (((xSpider 1 1 ((b : ℝ) * Real.pi)).compose (zSpider 1 1 ((a : ℝ) * Real.pi))).stack
      (((xSpider 2 1 0).stack (zSpider 1 0 ((a : ℝ) * Real.pi))).compose
        (box.compose (zSpider 1 0 ((b : ℝ) * Real.pi)))))

/-- All integer-labelled branches of the first source graph are the exact identity. -/
theorem teleportation_correct (a b : Nat) : Exact (teleportation a b) wire := by
  change (teleportation a b).denote = wire.denote
  ext y x
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [teleportation, denote_compose, denote_stack, denote_cup, denote_zSpider,
      denote_xSpider, denote_box, denote_wire, Matrix.mul_apply,
      sum_register_four, sum_register_one,
      tensor_apply, cupMatrix, zSpiderMatrix, xSpider_one_one, xSpider_two_one_zero,
      hadamard_entry, constant, bits4,
      SQIR.Register.splitAdd, finSumFinEquiv, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, funext_iff,
      Fin.forall_fin_succ, hy, hx, Matrix.one_apply]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq, phase_nat_pi_sq, phase_pi_nat_sq]

end ZX
end VyZX
