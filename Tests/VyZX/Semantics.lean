/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Proportional
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

/-! # Independent exact regressions for ZX generator semantics

The expected low-dimensional entries below use explicit computational-basis labels.
They include coinciding nullary terms, nonunit proportional factors, and zero graphs.
-/

@[expose] public section
namespace VyZXTests
open VyZX

def bit (b : Bool) : SQIR.Register 1 := fun _ => b
def vacuum : SQIR.Register 0 := Fin.elim0
def pair (a b : Bool) : SQIR.Register 2 := ![a, b]

theorem nullary_z (α : ℝ) :
    (ZX.zSpider 0 0 α).denote vacuum vacuum = 1 + phase α := by
  exact zSpiderMatrix_zero_zero _ _ _

theorem nullary_x (α : ℝ) :
    (ZX.xSpider 0 0 α).denote vacuum vacuum = 1 + phase α := by
  have hh : hadamards 0 = (1 : Operator 0 0) := by
    ext y x
    simp [hadamards, Matrix.one_apply, Subsingleton.elim y x]
  rw [ZX.denote_xSpider, xSpiderMatrix, hh, Matrix.one_mul, Matrix.mul_one]
  exact zSpiderMatrix_zero_zero _ _ _

theorem z_negative_angle (α : ℝ) :
    (ZX.zSpider 1 1 (-α)).denote (bit true) (bit true) = phase (-α) := by
  simp [ZX.denote, zSpiderMatrix, bit, constant, funext_iff]

theorem phase_pi : phase Real.pi = -1 := by
  exact Complex.exp_pi_mul_I

theorem z_pi_entry :
    (ZX.zSpider 1 1 Real.pi).denote (bit true) (bit true) = -1 := by
  rw [show Real.pi = -(-Real.pi) by ring, z_negative_angle]
  simp only [neg_neg, phase_pi]

theorem hadamard_normalization :
    ZX.box.denote (bit false) (bit false) = (Real.sqrt (1 / 2) : ℂ) := by
  simp [ZX.denote, hadamards, hadamard, Qubit.H, bit, finTwoEquiv]

theorem hadamard_negative_entry :
    ZX.box.denote (bit true) (bit true) = -(Real.sqrt (1 / 2) : ℂ) := by
  simp [ZX.denote, hadamards, hadamard, Qubit.H, bit, finTwoEquiv]

theorem cup_equal_bits : ZX.cup.denote (pair true true) vacuum = 1 := by
  rfl

theorem cup_distinct_bits : ZX.cup.denote (pair false true) vacuum = 0 := by
  rfl

theorem cap_equal_bits : ZX.cap.denote vacuum (pair false false) = 1 := by
  rfl

theorem cap_distinct_bits : ZX.cap.denote vacuum (pair true false) = 0 := by
  rfl

theorem scalar_two : ZX.ProportionalBy 2 (ZX.zSpider 0 0 0) ZX.empty := by
  constructor
  · ext y x
    norm_num [ZX.denote, zSpiderMatrix_zero_zero, Matrix.one_apply,
      Matrix.smul_apply, Subsingleton.elim y x]
  · norm_num

theorem scalar_two_is_not_exact : ¬ ZX.Exact (ZX.zSpider 0 0 0) ZX.empty := by
  intro h
  have hentry := congrArg (fun A : Operator 0 0 => A vacuum vacuum) h
  norm_num [ZX.denote, zSpiderMatrix_zero_zero, Matrix.one_apply] at hentry

theorem scalar_two_is_proportional : ZX.Proportional (ZX.zSpider 0 0 0) ZX.empty :=
  ⟨2, scalar_two⟩

theorem zero_graph : (ZX.zSpider 0 0 Real.pi).denote = 0 := by
  ext y x
  simp [ZX.denote, zSpiderMatrix_zero_zero, phase_pi]

theorem zero_graph_proportional_to_itself :
    ZX.Proportional (ZX.zSpider 0 0 Real.pi) (ZX.zSpider 0 0 Real.pi) :=
  ZX.Proportional.refl _

theorem zero_graph_not_proportional_to_empty :
    ¬ ZX.Proportional (ZX.zSpider 0 0 Real.pi) ZX.empty := by
  intro h
  have he := h.zero_iff.mp zero_graph
  have hentry := congrArg (fun A : Operator 0 0 => A vacuum vacuum) he
  norm_num [ZX.denote, Matrix.one_apply] at hentry

theorem zero_factor_rejected {n m : Nat} (d e : ZX n m) :
    ¬ ZX.ProportionalBy 0 d e := by
  intro h
  exact h.2 rfl

/-- The public quotient preserves the actual factor 2, rather than forcing unit modulus. -/
theorem scalar_two_quotient : ZX.quotient (ZX.zSpider 0 0 0) ZX.empty = 2 := by
  have h := scalar_two_is_proportional.by_quotient.1
  have hentry := congrArg (fun A : Operator 0 0 => A vacuum vacuum) h
  norm_num [ZX.denote, zSpiderMatrix_zero_zero, Matrix.one_apply,
    Matrix.smul_apply] at hentry
  exact hentry.symm

end VyZXTests
