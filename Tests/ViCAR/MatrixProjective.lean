/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.MatrixProjective
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.NormNum

/-!
# Projective matrix consumers and source block-sum convention

Nonzero scalar orbits identify distinct amplitude representatives while keeping
zero separate. The last examples check the literal bounded guard from upstream
`MatrixExampleBase.v` against the standard block-diagonal construction. The imported
Coq negation notation has precedence 75, so it includes the disjunction in its scope.
-/

@[expose] public section

namespace ViCAR.Tests.MatrixProjective

open CategoryTheory
open ViCAR.MatrixProjective
open scoped Matrix Kronecker

noncomputable section

/-- A one-dimensional object makes scalar information directly observable. -/
abbrev oneDim : Mat ℚ := FintypeCat.of (Fin 1)

def unitMatrix : Matrix oneDim oneDim ℚ := fun _ _ => 1

def doubledMatrix : Matrix oneDim oneDim ℚ := 2 • unitMatrix

theorem distinct_amplitudes : doubledMatrix ≠ unitMatrix := by
  intro h
  have h := congrArg (fun A : Matrix oneDim oneDim ℚ => A 0 0) h
  norm_num [doubledMatrix, unitMatrix] at h

theorem same_projective_class :
    (data ℚ).quotientMap doubledMatrix = (data ℚ).quotientMap unitMatrix := by
  apply (quotient_eq_iff _ _).2
  exact ⟨2, by norm_num, rfl⟩

theorem zero_is_not_nonzero :
    ¬ rel ℚ (0 : Matrix oneDim oneDim ℚ) unitMatrix := by
  intro h
  have h := (rel_zero_iff h).1 rfl
  have h := congrArg (fun A : Matrix oneDim oneDim ℚ => A 0 0) h
  norm_num [unitMatrix] at h

/-- Empty dimensions still have a valid zero orbit. -/
example (X Y : Mat ℚ) : rel ℚ (0 : Matrix X Y ℚ) 0 := rel_of_eq rfl

/-- An arbitrary rectangular amplitude may be rescaled before transposing. -/
theorem rescaled_rectangular_transpose (X Y : Mat ℚ) (A : Matrix X Y ℚ)
    (c : ℚ) (hc : c ≠ 0) :
    (data ℚ).quotientMap (c • A)ᵀ = (data ℚ).quotientMap Aᵀ := by
  apply (data ℚ).quotientMap_eq_iff _ _ |>.2
  exact rel_transpose ((rel_iff _ _).2 ⟨c, hc, rfl⟩)

set_option backward.isDefEq.respectTransparency.types false in
attribute [local instance] FintypeCat.fintype in
/-- Distinct rectangular factors can independently change scale and then tensor. -/
theorem independently_rescaled_tensor (X Y X' Y' : Mat ℚ)
    (A : Matrix X Y ℚ) (B : Matrix X' Y' ℚ) (c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0) :
    (data ℚ).quotientMap (A := FintypeCat.of (X × X'))
        (B := FintypeCat.of (Y × Y')) ((c • A) ⊗ₖ (d • B)) =
      (data ℚ).quotientMap (A := FintypeCat.of (X × X'))
        (B := FintypeCat.of (Y × Y')) (A ⊗ₖ B) := by
  apply (data ℚ).quotientMap_eq_iff _ _ |>.2
  exact rel_kronecker ((rel_iff _ _).2 ⟨c, hc, rfl⟩)
    ((rel_iff _ _).2 ⟨d, hd, rfl⟩)

/-- The parsed `direct_sum'` guards, including truncated natural subtraction.
QuantumLib declares `¬` at precedence 75, outside the tighter `||` operator. -/
def sourceDirectSum (n m o p : Nat) (A B : Nat → Nat → ℚ) (i j : Nat) : ℚ :=
  if (i < n && j < m) then A i j
  else if ((!(i < n || j < m)) && i < n + o && j < m + p) then B (i - n) (j - m)
  else 0

/-- The source-style one-by-one identity vanishes outside its declared bounds. -/
def sourceUnit (i j : Nat) : ℚ := if i = 0 && j = 0 then 1 else 0

theorem source_unit_well_formed (i j : Nat) (h : 1 ≤ i ∨ 1 ≤ j) :
    sourceUnit i j = 0 := by
  rcases h with h | h
  · have hi : i ≠ 0 := Nat.ne_of_gt h
    simp [sourceUnit, hi]
  · have hj : j ≠ 0 := Nat.ne_of_gt h
    simp [sourceUnit, hj]

/-- Negating the whole disjunction keeps the source lower-left entry zero. -/
theorem source_direct_sum_lower_left :
    sourceDirectSum 1 1 1 1 (fun _ _ => 0) sourceUnit 1 0 = 0 := by
  decide

/-- Native block-diagonal matrices have the same zero off-diagonal entry. -/
theorem standard_direct_sum_lower_left :
    Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 unitMatrix
      (Sum.inr 0) (Sum.inl 0) = 0 := rfl

/-- The source lower-right diagonal entry still comes from the second block. -/
theorem source_direct_sum_lower_right :
    sourceDirectSum 1 1 1 1 (fun _ _ => 0) sourceUnit 1 1 = 1 := by
  decide

end

end ViCAR.Tests.MatrixProjective
