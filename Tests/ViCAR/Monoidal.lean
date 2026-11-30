/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Monoidal
public import Tests.ViCAR.Category
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! # Independent acceptance of monoidal semantic quotients

A list-sum model has distinct raw syntax and semantic equivalence. The tensor,
associator, unitors and symmetry lift to Mathlib only after their laws are
proved. Native Mathlib categories supply all adapter laws automatically.
-/

@[expose] public section

namespace Tests.ViCAR.Monoidal

open _root_.ViCAR CategoryTheory
open scoped MonoidalCategory
open Tests.ViCAR.Category

/-- The tensor appends lists, just as raw sequential composition does. -/
def listTensor : MonoidalData sumData where
  tensorObj _ _ := ()
  tensorUnit := ()
  tensorHom f g := f ++ g
  associator _ _ _ := ⟨[], []⟩
  leftUnitor _ := ⟨[], []⟩
  rightUnitor _ := ⟨[], []⟩

instance listTensor_laws : MonoidalLaws listTensor where
  tensor_congr := by
    intro A B A' B' f g f' g' hf hg
    change f.sum = g.sum at hf
    change f'.sum = g'.sum at hg
    change (f ++ f').sum = (g ++ g').sum
    simp only [List.sum_append, hf, hg]
  associator_iso _ _ _ := ⟨rfl, rfl⟩
  leftUnitor_iso _ := ⟨rfl, rfl⟩
  rightUnitor_iso _ := ⟨rfl, rfl⟩
  tensor_id _ _ := rfl
  tensor_comp f g f' g' := by
    change ((f ++ f') ++ (g ++ g')).sum = ((f ++ g) ++ (f' ++ g')).sum
    simp only [List.sum_append]
    omega
  associator_naturality f g h := by
    change (((f ++ g) ++ h) ++ []).sum = ([] ++ (f ++ (g ++ h))).sum
    simp [List.sum_append]
  leftUnitor_naturality f := by
    change (([] ++ f) ++ []).sum = ([] ++ f).sum
    simp
  rightUnitor_naturality f := by
    change ((f ++ []) ++ []).sum = ([] ++ f).sum
    simp
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Symmetry is represented by the empty list, not by syntactic tensor commutativity. -/
def listBraiding : BraidedData listTensor where
  braiding _ _ := ⟨[], []⟩

instance listBraiding_laws : BraidedLaws listBraiding where
  braiding_iso _ _ := ⟨rfl, rfl⟩
  naturality_right A {E F} f := by
    change (([] ++ f) ++ []).sum = ([] ++ (f ++ [])).sum
    simp
  naturality_left f F := by
    change ((f ++ []) ++ []).sum = ([] ++ ([] ++ f)).sum
    simp
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

instance listBraiding_symmetricLaws : SymmetricLaws listBraiding where
  symmetry _ _ := rfl

/-- Raw tensor order is retained, despite its different semantic equivalence. -/
theorem raw_tensor_not_commutative :
    listTensor.tensorHom (A := ()) (B := ()) (A' := ()) (B' := ()) [1] [2] ≠
      listTensor.tensorHom (A := ()) (B := ()) (A' := ()) (B' := ()) [2] [1] := by decide

/-- Specialized representatives keep the one-object boundary explicit. -/
private def q (f : List ℕ) : (⟨()⟩ : sumData.QuotientCat) ⟶ ⟨()⟩ :=
  sumData.quotientMap (A := ()) (B := ()) f

/-- The explicit adapter equips the actual quotient with the selected tensor. -/
theorem tensor_quotient_compute :
    letI := listTensor.monoidalCategory
    q [1] ⊗ₘ q [2] = q [1, 2] := rfl

/-- The lifted tensor respects the original non-syntactic relation. -/
theorem tensor_quotient_ignores_decomposition :
    letI := listTensor.monoidalCategory
    q [1, 1] ⊗ₘ q [3] = q [2] ⊗ₘ q [3] := by
  change sumData.quotientMap (A := ()) (B := ()) [1, 1, 3] =
    sumData.quotientMap (A := ()) (B := ()) [2, 3]
  exact (sumData.quotientMap_eq_iff _ _).2 (by decide)

/-- A real Mathlib symmetric instance is obtained after proving the raw laws. -/
example : letI := listTensor.monoidalCategory; SymmetricCategory sumData.QuotientCat :=
  listBraiding.symmetricCategory

/-- The lifted braiding can be used by Mathlib's actual symmetry theorem. -/
theorem lifted_symmetry :
    letI := listTensor.monoidalCategory
    letI := listBraiding.symmetricCategory
    (β_ (⟨()⟩ : sumData.QuotientCat) ⟨()⟩).hom ≫ (β_ _ _).hom = 𝟙 _ :=
  @SymmetricCategory.symmetry _ _ _ listBraiding.symmetricCategory _ _

/-- Data with a tensor that does not preserve the unit has no monoidal laws. -/
def badTensor : MonoidalData sumData :=
  { listTensor with tensorHom := fun _ _ => [1] }

theorem badTensor_no_laws : ¬ MonoidalLaws badTensor := by
  intro h
  have bad := h.tensor_id () ()
  change (1 : ℕ) = 0 at bad
  omega

/-- Explicit tensor values do not install conflicting global instances. -/
example : True := by
  fail_if_success have _ : MonoidalCategory sumData.QuotientCat := inferInstance
  fail_if_success have _ : MonoidalLaws badTensor := inferInstance
  trivial

/-- Native structures require no repeated coherence proofs from the consumer. -/
example (C : Type*) [Category C] [MonoidalCategory C] :
    MonoidalLaws (MonoidalData.ofCategory C) := inferInstance

example (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C] :
    BraidedLaws (BraidedData.ofCategory C) := inferInstance

example (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricLaws (BraidedData.ofCategory C) := inferInstance

/-- Concrete native Type products are accepted by the automatic adapter. -/
example : MonoidalLaws (MonoidalData.ofCategory (Type)) := inferInstance

example :
    letI := (MonoidalData.ofCategory (Type)).monoidalCategory
    SymmetricCategory (CategoryData.ofCategory (Type)).QuotientCat :=
  (BraidedData.ofCategory (Type)).symmetricCategory

end Tests.ViCAR.Monoidal
