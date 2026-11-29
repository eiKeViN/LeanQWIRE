/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Gates.GateRules

/-! # Three controlled-NOT graphs implement wire swap

The source's three raw CNOT graphs retain their cumulative amplitude `1/(2√2)`.
The normalized three-gate circuit implements the exact permutation matrix.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix

theorem cnot_reverse_cnot_matrix : cnotMatrix * cnotReverseMatrix * cnotMatrix = swapMatrix := by
  have he : cnotBits * cnotReverseBits * cnotBits = Register.relabel swapWires := by
    apply Equiv.ext
    intro x
    funext q
    fin_cases q <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [Equiv.Perm.mul_apply, Register.relabel, swapWires, h0, h1]
  simpa only [cnotMatrix, cnotReverseMatrix, Matrix.unitaryPerm_mul,
    Matrix.UnitaryGroup.mul_val, swapMatrix] using
      congrArg (fun e => (Matrix.unitaryPerm e).val) he

namespace ZX

/-- The raw source three-CNOT graph has the stated nonunit normalization factor. -/
theorem threeCnotRaw_denote :
    threeCnotRaw.denote = (1 / (2 * (Real.sqrt 2 : ℂ))) • swapMatrix := by
  simp only [threeCnotRaw, denote_compose, denote_cnotRaw, denote_cnotReverseRaw,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Matrix.mul_assoc, cnot_reverse_cnot_matrix]
  congr 1
  field_simp
  ring_nf
  norm_num [sqrtTwo_sq]

theorem threeCnotRaw_proportionalBy :
    ProportionalBy (1 / (2 * (Real.sqrt 2 : ℂ))) threeCnotRaw swap := by
  refine ⟨threeCnotRaw_denote, ?_⟩
  exact one_div_ne_zero (mul_ne_zero (by norm_num) sqrtTwo_ne_zero)

/-- Adding the explicit √2 normalization at each CNOT yields exact swap semantics. -/
theorem threeCnotNormalized_correct : Exact threeCnotNormalized swap := by
  change _ = _
  simp only [threeCnotNormalized, denote_compose, denote_cnotNormalized,
    denote_cnotReverseNormalized, denote_swap]
  rw [← Matrix.mul_assoc, cnot_reverse_cnot_matrix]

end ZX
end VyZX
