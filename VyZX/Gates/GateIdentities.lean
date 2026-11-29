/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Gates.GateRules
public import VyZX.CoreRules.SpiderStatesBasic

/-! # Source gate equations with exact scalar contracts -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators

@[simp] theorem cnotMatrix_transpose : cnotMatrixᵀ = cnotMatrix := by
  classical
  ext y x
  simp only [Matrix.transpose_apply, cnotMatrix_apply, register_two_eq_iff,
    cnotBits_zero, cnotBits_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp

@[simp] theorem cnotReverseMatrix_transpose : cnotReverseMatrixᵀ = cnotReverseMatrix := by
  classical
  ext y x
  simp only [Matrix.transpose_apply, cnotReverseMatrix_apply, register_two_eq_iff,
    cnotReverseBits_zero, cnotReverseBits_one]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp

@[simp] theorem cnotMatrix_sq : cnotMatrix * cnotMatrix = 1 := by
  change ((Matrix.unitaryPerm cnotBits) * (Matrix.unitaryPerm cnotBits)).val = _
  rw [← Matrix.unitaryPerm_mul]
  have h : cnotBits * cnotBits = 1 := by ext x q; exact congrFun (cnotBits_self x) q
  rw [h, Matrix.unitaryPerm_one]
  rfl

@[simp] theorem cnotReverseMatrix_sq : cnotReverseMatrix * cnotReverseMatrix = 1 := by
  change ((Matrix.unitaryPerm cnotReverseBits) * (Matrix.unitaryPerm cnotReverseBits)).val = _
  rw [← Matrix.unitaryPerm_mul]
  have h : cnotReverseBits * cnotReverseBits = 1 := by
    ext x q; exact congrFun (cnotReverseBits_self x) q
  rw [h, Matrix.unitaryPerm_one]
  rfl

/-- Swapping coordinates reverses the CNOT control and target. -/
theorem cnotReverseMatrix_eq_swap :
    cnotReverseMatrix = swapMatrix * cnotMatrix * swapMatrix := by
  let s := Register.relabel swapWires
  have h : cnotReverseBits = s * cnotBits * s := by
    ext x q
    fin_cases q <;>
      simp [s, Register.relabel, swapWires, cnotBits, cnotReverseBits,
        Register.cnot, Bool.xor_comm]
  simp only [cnotReverseMatrix, h, Matrix.unitaryPerm_mul]
  rfl

theorem cnotMatrix_eq_swap :
    cnotMatrix = swapMatrix * cnotReverseMatrix * swapMatrix := by
  let s := Register.relabel swapWires
  have h : cnotBits = s * cnotReverseBits * s := by
    ext x q
    fin_cases q <;>
      simp [s, Register.relabel, swapWires, cnotBits, cnotReverseBits,
        Register.cnot, Bool.xor_comm]
  simp only [cnotMatrix, h, Matrix.unitaryPerm_mul]
  rfl

namespace ZX

theorem denote_sourceHadamard :
    sourceHadamard.denote = phase (Real.pi / 4) • hadamards 1 := denote_hadamardZXZ

theorem sourceHadamard_is_box :
    ProportionalBy (phase (Real.pi / 4)) sourceHadamard box :=
  ⟨denote_sourceHadamard, phase_ne_zero _⟩

/-- Both source forward-control layouts have exactly the same matrix. -/
theorem cnotRaw_eq_cnotRRaw : Exact cnotRaw cnotRRaw := by
  have h : cnotRRaw = cnotRaw.transpose := rfl
  rw [Exact, h, denote_transpose, denote_cnotRaw, Matrix.transpose_smul, cnotMatrix_transpose]

/-- Both source reverse-control layouts have exactly the same matrix. -/
theorem cnotReverseRaw_eq_cnotReverseRRaw : Exact cnotReverseRaw cnotReverseRRaw := by
  have h : cnotReverseRRaw = cnotReverseRaw.transpose := rfl
  rw [Exact, h, denote_transpose, denote_cnotReverseRaw, Matrix.transpose_smul,
    cnotReverseMatrix_transpose]

theorem denote_cnotRRaw : cnotRRaw.denote = (Real.sqrt 2 : ℂ)⁻¹ • cnotMatrix := by
  rw [← cnotRaw_eq_cnotRRaw, denote_cnotRaw]

theorem denote_cnotReverseRRaw :
    cnotReverseRRaw.denote = (Real.sqrt 2 : ℂ)⁻¹ • cnotReverseMatrix := by
  rw [← cnotReverseRaw_eq_cnotReverseRRaw, denote_cnotReverseRaw]

/-- Conjugating by a Hadamard on each wire is exactly source color exchange. -/
theorem cnotHadamardReverseRaw_is_colorSwap :
    Exact cnotHadamardReverseRaw cnotRaw.colorSwap := by
  rw [Exact, denote_colorSwap]
  simp only [cnotHadamardReverseRaw, denote_compose, denote_stack, denote_box,
    ← hadamards_add, Matrix.mul_assoc]

/-- Hadamard conjugation reverses the control, retaining the raw factor. -/
theorem cnotHadamardReverseRaw_is_reverse :
    Exact cnotHadamardReverseRaw cnotReverseRaw := by
  have hc : cnotRaw.colorSwap = cnotReverseRRaw := rfl
  exact cnotHadamardReverseRaw_is_colorSwap.trans
    (hc ▸ cnotReverseRaw_eq_cnotReverseRRaw.symm)

theorem denote_cnotHadamardReverseRaw :
    cnotHadamardReverseRaw.denote = (Real.sqrt 2 : ℂ)⁻¹ • cnotReverseMatrix := by
  rw [cnotHadamardReverseRaw_is_reverse, denote_cnotReverseRaw]

/-- This is the source NOTC / swapped-CNOT identity, with its exact amplitude. -/
theorem cnotReverseRaw_is_swapped_cnotRaw :
    Exact cnotReverseRaw ((swap.compose cnotRaw).compose swap) := by
  rw [Exact, denote_compose, denote_compose, denote_swap,
    denote_cnotReverseRaw, denote_cnotRaw, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← cnotReverseMatrix_eq_swap]

theorem cnotRaw_is_swapped_cnotReverseRaw :
    Exact cnotRaw ((swap.compose cnotReverseRaw).compose swap) := by
  rw [Exact, denote_compose, denote_compose, denote_swap,
    denote_cnotReverseRaw, denote_cnotRaw, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← cnotMatrix_eq_swap]

theorem cnotHadamardReverseRaw_is_swapped :
    Exact cnotHadamardReverseRaw ((swap.compose cnotRaw).compose swap) :=
  cnotHadamardReverseRaw_is_reverse.trans cnotReverseRaw_is_swapped_cnotRaw

theorem cnotReverseRRaw_is_swapped_cnotRRaw :
    Exact cnotReverseRRaw ((swap.compose cnotRRaw).compose swap) := by
  rw [Exact, denote_compose, denote_compose, denote_swap,
    denote_cnotReverseRRaw, denote_cnotRRaw, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← cnotReverseMatrix_eq_swap]

theorem cnotReverseNormalized_is_swapped :
    Exact cnotReverseNormalized ((swap.compose cnotNormalized).compose swap) := by
  rw [Exact, denote_compose, denote_compose, denote_swap, denote_cnotReverseNormalized,
    denote_cnotNormalized, ← Matrix.mul_assoc, ← cnotReverseMatrix_eq_swap]

/-- The source raw circuit is proportional to the exact standard gate by `1 / √2`. -/
theorem cnotRaw_normalized :
    ProportionalBy (Real.sqrt 2 : ℂ)⁻¹ cnotRaw cnotNormalized := by
  constructor
  · rw [denote_cnotRaw, denote_cnotNormalized]
  · exact inv_ne_zero sqrtTwo_ne_zero

theorem cnotReverseRaw_normalized :
    ProportionalBy (Real.sqrt 2 : ℂ)⁻¹ cnotReverseRaw cnotReverseNormalized := by
  constructor
  · rw [denote_cnotReverseRaw, denote_cnotReverseNormalized]
  · exact inv_ne_zero sqrtTwo_ne_zero

/-- Squaring the raw graph gives amplitude one half, exactly as in the source. -/
theorem cnotRaw_double : (cnotRaw.compose cnotRaw).denote =
    (2 : ℂ)⁻¹ • (wires 2).denote := by
  rw [denote_compose, denote_cnotRaw, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, cnotMatrix_sq, denote_wires, ← mul_inv, ← pow_two, sqrtTwo_sq]

theorem cnotRRaw_cnotRaw : (cnotRRaw.compose cnotRaw).denote =
    (2 : ℂ)⁻¹ • (wires 2).denote := by
  rw [denote_compose, ← cnotRaw_eq_cnotRRaw]
  exact cnotRaw_double

theorem cnotRaw_involutive :
    ProportionalBy (2 : ℂ)⁻¹ (cnotRRaw.compose cnotRaw) (wires 2) :=
  ⟨cnotRRaw_cnotRaw, by norm_num⟩

theorem cnotNormalized_double : Exact (cnotNormalized.compose cnotNormalized) (wires 2) := by
  rw [Exact, denote_compose, denote_cnotNormalized, denote_wires, cnotMatrix_sq]

theorem cnotReverseNormalized_double :
    Exact (cnotReverseNormalized.compose cnotReverseNormalized) (wires 2) := by
  rw [Exact, denote_compose, denote_cnotReverseNormalized, denote_wires, cnotReverseMatrix_sq]

/-- Exact basis action of the raw source graph, with its non-unit amplitude. -/
theorem cnotRaw_basisState (b : Register 2) :
    Exact ((basisState b).compose cnotRaw)
      (scale (Real.sqrt 2 : ℂ)⁻¹ (basisState (cnotBits b))) := by
  classical
  ext y x
  rw [compose_basisState, denote_cnotRaw, denote_scale]
  simp [Matrix.smul_apply, cnotMatrix_apply]

theorem cnotNormalized_basisState (b : Register 2) :
    Exact ((basisState b).compose cnotNormalized) (basisState (cnotBits b)) := by
  classical
  ext y x
  rw [compose_basisState, denote_cnotNormalized]
  simp [cnotMatrix_apply]

theorem cnotReverseRaw_basisState (b : Register 2) :
    Exact ((basisState b).compose cnotReverseRaw)
      (scale (Real.sqrt 2 : ℂ)⁻¹ (basisState (cnotReverseBits b))) := by
  classical
  ext y x
  rw [compose_basisState, denote_cnotReverseRaw, denote_scale]
  simp [Matrix.smul_apply, cnotReverseMatrix_apply]

theorem cnotReverseNormalized_basisState (b : Register 2) :
    Exact ((basisState b).compose cnotReverseNormalized) (basisState (cnotReverseBits b)) := by
  classical
  ext y x
  rw [compose_basisState, denote_cnotReverseNormalized]
  simp [cnotReverseMatrix_apply]

/-- The two one-wire bit preparations agree with the ordered two-bit basis ket. -/
theorem stateBits_basisState (a b : Bool) :
    Exact ((stateBit a).stack (stateBit b)) (basisState (bits2 a b)) := by
  classical
  ext y x
  simp only [denote_stack, tensor_apply, denote_stateBit, denote_basisState]
  change (if y 0 = a then (1 : ℂ) else 0) * (if y 1 = b then 1 else 0) =
    if y = bits2 a b then 1 else 0
  have h : y = bits2 a b ↔ y 0 = a ∧ y 1 = b := register_two_eq_iff y (bits2 a b)
  simp only [h]
  split_ifs <;> simp_all

theorem cnotRaw_stateBits (a b : Bool) :
    Exact (((stateBit a).stack (stateBit b)).compose cnotRaw)
      (scale (Real.sqrt 2 : ℂ)⁻¹ ((stateBit a).stack (stateBit (a ^^ b)))) := by
  have hin := stateBits_basisState a b
  have hout := stateBits_basisState a (a ^^ b)
  have hbits : cnotBits (bits2 a b) = bits2 a (a ^^ b) := by
    apply (register_two_eq_iff _ _).mpr
    simp [bits2]
  have h := cnotRaw_basisState (bits2 a b)
  rw [hbits] at h
  rw [Exact, denote_compose, hin, ← denote_compose, h]
  simp only [denote_scale]
  rw [hout]

theorem cnotReverseRaw_stateBits (a b : Bool) :
    Exact (((stateBit a).stack (stateBit b)).compose cnotReverseRaw)
      (scale (Real.sqrt 2 : ℂ)⁻¹ ((stateBit (a ^^ b)).stack (stateBit b))) := by
  have hin := stateBits_basisState a b
  have hout := stateBits_basisState (a ^^ b) b
  have hbits : cnotReverseBits (bits2 a b) = bits2 (a ^^ b) b := by
    apply (register_two_eq_iff _ _).mpr
    simp [bits2]
  have h := cnotReverseRaw_basisState (bits2 a b)
  rw [hbits] at h
  rw [Exact, denote_compose, hin, ← denote_compose, h]
  simp only [denote_scale]
  rw [hout]

theorem cnotHadamardReverseRaw_stateBits (a b : Bool) :
    Exact (((stateBit a).stack (stateBit b)).compose cnotHadamardReverseRaw)
      (scale (Real.sqrt 2 : ℂ)⁻¹ ((stateBit (a ^^ b)).stack (stateBit b))) := by
  rw [Exact, denote_compose, cnotHadamardReverseRaw_is_reverse, ← denote_compose]
  exact cnotReverseRaw_stateBits a b

end ZX
end VyZX
