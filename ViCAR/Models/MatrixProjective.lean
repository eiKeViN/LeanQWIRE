/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category.Native
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrices modulo nonzero scalars

The scalar policy used by the projective ZX consumer is the native action of
`Kˣ` on matrices. Its zero orbit is retained: zero matrices can compose and tensor
with arbitrary matrices. Ordinary projective space instead excludes zero vectors.
-/

@[expose] public section

noncomputable section

namespace ViCAR.MatrixProjective

-- Native matrix hom types are hidden behind the `Mat` object synonym.
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix Kronecker

open CategoryTheory

universe u

variable (K : Type u) [Field K]

/-- Equality up to an invertible scalar, including the zero orbit. -/
def rel : HomRel (Mat K) := fun {X Y} =>
  (MulAction.orbitRel Kˣ (Matrix X Y K)).r

variable {K}

/-- The orbit relation is precisely multiplication by some nonzero scalar. -/
theorem rel_iff {X Y : Mat K} (A B : Matrix X Y K) :
    rel K A B ↔ ∃ c : K, c ≠ 0 ∧ A = c • B := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.ne_zero, hc.symm⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Units.mk0 c hc, h.symm⟩

/-- Exact equality always respects the projective scalar policy. -/
theorem rel_of_eq {X Y : Mat K} {A B : Matrix X Y K} (h : A = B) : rel K A B := by
  subst B
  exact (MulAction.orbitRel Kˣ (Matrix X Y K)).refl A

set_option backward.isDefEq.respectTransparency.types false in
attribute [local instance] FintypeCat.fintype in
/-- Scalar orbits are compatible with left-first matrix composition. -/
instance congruence : Congruence (rel K) where
  equivalence := fun {X Y} => (MulAction.orbitRel Kˣ (Matrix X Y K)).iseqv
  comp_left := by
    intro X Y Z f g g' h
    obtain ⟨c, hc, h⟩ := (rel_iff g g').1 h
    apply (rel_iff _ _).2
    refine ⟨c, hc, ?_⟩
    change (show Matrix X Y K from f) * (show Matrix Y Z K from g) =
      c • ((show Matrix X Y K from f) * (show Matrix Y Z K from g'))
    rw [h, Matrix.mul_smul]
  comp_right := by
    intro X Y Z f f' g h
    obtain ⟨c, hc, h⟩ := (rel_iff f f').1 h
    apply (rel_iff _ _).2
    refine ⟨c, hc, ?_⟩
    change (show Matrix X Y K from f) * (show Matrix Y Z K from g) =
      c • ((show Matrix X Y K from f') * (show Matrix Y Z K from g))
    rw [h, Matrix.smul_mul]

variable (K)

/-- The native finite-matrix category with its nonzero-scalar congruence. -/
def data : CategoryData (Mat K) := CategoryData.ofCongruence (Mat K) (rel K)

/-- Projective matrices retain the same finite index objects. -/
abbrev Category := (data K).QuotientCat

instance categoryLaws : CategoryLaws (data K) :=
  CategoryData.ofCongruence_laws (Mat K) (rel K)

variable {K}

/-- Quotient equality preserves and reflects exactly the nonzero-scalar relation. -/
@[simp] theorem quotient_eq_iff {X Y : Mat K} (A B : Matrix X Y K) :
    (data K).quotientMap A = (data K).quotientMap B ↔
      ∃ c : K, c ≠ 0 ∧ A = c • B :=
  ((data K).quotientMap_eq_iff A B).trans (rel_iff A B)

/-- A projective equality never identifies a nonzero matrix with zero. -/
theorem rel_zero_iff {X Y : Mat K} {A B : Matrix X Y K} (h : rel K A B) :
    A = 0 ↔ B = 0 := by
  obtain ⟨c, hc, h⟩ := (rel_iff A B).1 h
  rw [h]
  constructor
  · intro hz
    have := congrArg (fun A : Matrix X Y K => c⁻¹ • A) hz
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] using this
  · rintro rfl
    exact smul_zero c

/-- Transpose preserves the same nonzero scalar witness. -/
theorem rel_transpose {X Y : Mat K} {A B : Matrix X Y K} (h : rel K A B) :
    rel K Aᵀ Bᵀ := by
  obtain ⟨c, hc, h⟩ := (rel_iff A B).1 h
  apply (rel_iff _ _).2
  exact ⟨c, hc, congrArg Matrix.transpose h⟩

/-- Independent nonzero scalar choices multiply under Kronecker tensor. -/
theorem rel_kronecker {X Y X' Y' : Mat K}
    {A B : Matrix X Y K} {C D : Matrix X' Y' K}
    (h : rel K A B) (k : rel K C D) :
    @rel K _ (FintypeCat.of (X × X')) (FintypeCat.of (Y × Y'))
      (A ⊗ₖ C) (B ⊗ₖ D) := by
  obtain ⟨c, hc, rfl⟩ := (rel_iff A B).1 h
  obtain ⟨d, hd, rfl⟩ := (rel_iff C D).1 k
  apply (rel_iff _ _).2
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

end ViCAR.MatrixProjective
