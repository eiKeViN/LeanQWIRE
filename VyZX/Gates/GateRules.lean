/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Gates.GateDefinitions
public import VyZX.CoreRules.SemanticComputations
public import VyZX.CoreRules.StateRules

/-! # Exact gate semantics, retaining source normalization factors -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators

/-- The ordered pair of computational bits used by the gate interfaces. -/
def bits2 (a b : Bool) : Register 2 := ![a, b]

def registerTwoEquiv : Register 2 ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := bits2 p.1 p.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

theorem register_two_eq_iff (x y : Register 2) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · intro h; subst y; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext q
    fin_cases q
    · exact h0
    · exact h1

theorem register_one_eq_iff (x y : Register 1) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; subst y; rfl
  · intro h; funext q; fin_cases q; exact h

theorem sum_register_two {M : Type*} [AddCommMonoid M] (f : Register 2 → M) :
    ∑ x, f x = f (bits2 false false) + f (bits2 false true) +
      f (bits2 true false) + f (bits2 true true) := by
  rw [← registerTwoEquiv.symm.sum_comp]
  change (∑ p : Bool × Bool, f (bits2 p.1 p.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

private def bits3 (a b c : Bool) : Register 3 := ![a, b, c]
private def registerThreeEquiv : Register 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun p := bits3 p.1 p.2.1 p.2.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

private theorem sum_register_three {M : Type*} [AddCommMonoid M] (f : Register 3 → M) :
    ∑ x, f x = f (bits3 false false false) + f (bits3 false false true) +
      f (bits3 false true false) + f (bits3 false true true) +
      f (bits3 true false false) + f (bits3 true false true) +
      f (bits3 true true false) + f (bits3 true true true) := by
  rw [← registerThreeEquiv.symm.sum_comp]
  change (∑ p : Bool × Bool × Bool, f (bits3 p.1 p.2.1 p.2.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

@[simp] theorem cnotBits_zero (x : Register 2) : cnotBits x 0 = x 0 := by
  exact Register.cnot_other 0 1 0 (by decide) (by decide) x
@[simp] theorem cnotBits_one (x : Register 2) : cnotBits x 1 = (x 0 ^^ x 1) := by
  simp [cnotBits, Bool.xor_comm]
@[simp] theorem cnotReverseBits_zero (x : Register 2) :
    cnotReverseBits x 0 = (x 0 ^^ x 1) := by simp [cnotReverseBits]
@[simp] theorem cnotReverseBits_one (x : Register 2) : cnotReverseBits x 1 = x 1 := by
  exact Register.cnot_other 1 0 1 (by decide) (by decide) x

@[simp] theorem cnotBits_self (x : Register 2) : cnotBits (cnotBits x) = x := by
  apply (register_two_eq_iff _ _).mpr
  simp
@[simp] theorem cnotReverseBits_self (x : Register 2) :
    cnotReverseBits (cnotReverseBits x) = x := by
  apply (register_two_eq_iff _ _).mpr
  simp

theorem cnotMatrix_apply (y x : Register 2) :
    cnotMatrix y x = if y = cnotBits x then 1 else 0 := by
  classical
  simp only [cnotMatrix, Matrix.unitaryPerm_apply, Equiv.symm_apply_eq]

theorem cnotReverseMatrix_apply (y x : Register 2) :
    cnotReverseMatrix y x = if y = cnotReverseBits x then 1 else 0 := by
  classical
  simp only [cnotReverseMatrix, Matrix.unitaryPerm_apply, Equiv.symm_apply_eq]

namespace ZX

theorem denote_zGate (y x : Register 1) :
    zGate.denote y x = Qubit.Z.val (finTwoEquiv.symm (y 0)) (finTwoEquiv.symm (x 0)) :=
  zSpiderMatrix_pi y x

theorem denote_rzGate (α : ℝ) : (rzGate α).denote =
    (Qubit.phase α).val.submatrix
      (fun y : Register 1 => finTwoEquiv.symm (y 0))
      (fun x : Register 1 => finTwoEquiv.symm (x 0)) :=
  zSpiderMatrix_one_one_phase α

theorem denote_xGate (y x : Register 1) :
    xGate.denote y x = Qubit.X.val (finTwoEquiv.symm (y 0)) (finTwoEquiv.symm (x 0)) := by
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [xGate, xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      hadamard_entry, Qubit.X, finTwoEquiv, hy, hx]
  all_goals field_simp
  all_goals ring_nf
  all_goals norm_num [sqrtTwo_sq]

/-- The source forward CNOT is the standard gate with amplitude `1 / √2`. -/
theorem denote_cnotRaw : cnotRaw.denote = (Real.sqrt 2 : ℂ)⁻¹ • cnotMatrix := by
  classical
  ext y x
  simp only [cnotRaw, denote_compose, denote_stack, denote_zSpider, denote_xSpider,
    denote_wire, Matrix.mul_apply, Nat.reduceAdd, sum_register_three, tensor_apply,
    xSpider_two_one_zero, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    cnotMatrix_apply, register_two_eq_iff]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [zSpiderMatrix, register_two_eq_iff, register_one_eq_iff,
      Register.splitAdd, finSumFinEquiv, Fin.castAdd, Fin.natAdd, bits3, constant, hy0, hy1, hx0, hx1]

/-- The source reverse-control graph has the same exact normalization. -/
theorem denote_cnotReverseRaw :
    cnotReverseRaw.denote = (Real.sqrt 2 : ℂ)⁻¹ • cnotReverseMatrix := by
  classical
  ext y x
  simp only [cnotReverseRaw, denote_compose, denote_stack, denote_zSpider, denote_xSpider,
    denote_wire, Matrix.mul_apply, Nat.reduceAdd, sum_register_three, tensor_apply,
    xSpider_two_one_zero, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    cnotReverseMatrix_apply, register_two_eq_iff]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [zSpiderMatrix, register_two_eq_iff, register_one_eq_iff,
      Register.splitAdd, finSumFinEquiv, Fin.castAdd, Fin.natAdd, bits3, constant,
      hy0, hy1, hx0, hx1]

/-- Prefixing a closed scalar diagram multiplies the entire matrix by its value. -/
theorem denote_scalarPrefix {n m : Nat} (s : ZX 0 0) (d : ZX n m) :
    ((s.stack d).cast (Nat.zero_add n) (Nat.zero_add m)).denote =
      s.constValue • d.denote := by
  rw [denote_cast, denote_stack, denote_scalar, tensor_smul_left, Matrix.submatrix_smul]
  apply congrArg (fun A : Operator n m => s.constValue • A)
  simpa only [denote_cast, denote_stack, denote_empty] using stack_empty_left d

theorem denote_cnotNormalized : cnotNormalized.denote = cnotMatrix := by
  rw [cnotNormalized, denote_scalarPrefix, constValue_scalarSqrt2, denote_cnotRaw,
    smul_smul, mul_inv_cancel₀ sqrtTwo_ne_zero, one_smul]

theorem denote_cnotReverseNormalized : cnotReverseNormalized.denote = cnotReverseMatrix := by
  rw [cnotReverseNormalized, denote_scalarPrefix, constValue_scalarSqrt2, denote_cnotReverseRaw,
    smul_smul, mul_inv_cancel₀ sqrtTwo_ne_zero, one_smul]

/-- Direct bridge to the existing intrinsically bounded SQIR gate convention. -/
theorem denote_cnotNormalized_sqir : cnotNormalized.denote =
    (Gate.cx (0 : Fin 2) 1 (by decide)).matrix.val := denote_cnotNormalized

theorem denote_cnotReverseNormalized_sqir : cnotReverseNormalized.denote =
    (Gate.cx (1 : Fin 2) 0 (by decide)).matrix.val := denote_cnotReverseNormalized

end ZX
end VyZX
