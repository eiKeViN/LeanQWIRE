/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import ViCAR.Classes.Category

/-!
# Independent acceptance of raw categorical quotients

Lists retain their concrete syntax, while the consumer identifies lists with
the same sum. The normalizing functor deliberately fails to preserve raw
identities and composition by equality: its laws hold in the chosen relation.
Distinct natural-transformation components likewise become equal only after
descent. Unlawful data has usable operations without a category instance.
-/

@[expose] public section

namespace Tests.ViCAR.Category

open _root_.ViCAR CategoryTheory

/-- A one-object raw model whose equivalence forgets list decomposition. -/
abbrev sumData : CategoryData Unit where
  Hom _ _ := List ℕ
  Rel f g := f.sum = g.sum
  id _ := []
  comp f g := f ++ g

/-- The semantic relation, rather than raw list equality, satisfies the laws. -/
instance sumData_laws : CategoryLaws sumData where
  equiv _ _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  comp_congr := by
    intro A B C f f' g g' hf hg
    change (f ++ g).sum = (f' ++ g').sum
    change f.sum = f'.sum at hf
    change g.sum = g'.sum at hg
    simp only [List.sum_append, hf, hg]
  id_comp := by intro A B f; rfl
  comp_id := by intro A B f; change (f ++ []).sum = f.sum; simp
  assoc := by
    intro A B C D f g h
    change ((f ++ g) ++ h).sum = (f ++ (g ++ h)).sum
    rw [List.append_assoc]

/-- The only hom of this test model, with its endpoints specified explicitly. -/
abbrev q (f : List ℕ) : (⟨()⟩ : sumData.QuotientCat) ⟶ ⟨()⟩ :=
  sumData.quotientMap (A := ()) (B := ()) f

/-- Distinct raw representations may denote the quotient identity. -/
theorem raw_empty_ne_zero : ([] : sumData.Hom () ()) ≠ [0] := by decide

theorem empty_zero_sameClass :
    q [] = q [0] :=
  (sumData.quotientMap_eq_iff _ _).2 (by decide)

/-- Reflection identifies exactly the requested relation, not its extra closure. -/
theorem class_equality_iff_sum (f g : sumData.Hom () ()) :
    q f = q g ↔ f.sum = g.sum :=
  sumData.quotientMap_eq_iff f g

theorem different_decompositions_sameClass :
    q [1, 1] = q [2] :=
  (class_equality_iff_sum _ _).2 (by decide)

theorem different_decompositions_not_raw_equal :
    ([1, 1] : sumData.Hom () ()) ≠ [2] := by decide

theorem different_sums_differentClasses :
    q [1] ≠ q [2] := by
  intro h
  have bad : ([1] : List ℕ).sum = [2].sum := (class_equality_iff_sum _ _).1 h
  exact (by decide : (1 : ℕ) ≠ 2) bad

/-- Raw execution retains the selected left-to-right list order. -/
theorem composition_raw_order :
    sumData.comp (A := ()) (B := ()) (C := ()) [1] [2] = [1, 2] := rfl

theorem composition_quotient_value :
    q [1] ≫ q [2] = q [3] := by
  rw [← sumData.quotientMap_comp]
  exact (class_equality_iff_sum _ _).2 (by decide)

/-- Replacing a list by its total is functorial only modulo the relation. -/
def normalize : RawFunctor sumData sumData where
  obj := id
  map f := [f.sum]
  map_rel := by
    intro A B f g h
    change [f.sum].sum = [g.sum].sum
    change f.sum = g.sum at h
    simpa only [List.sum_singleton] using h
  map_id _ := rfl
  map_comp f g := by
    change [(f ++ g).sum].sum = ([f.sum] ++ [g.sum]).sum
    simp

theorem normalize_not_raw_identity_preserving :
    normalize.map (A := ()) (B := ()) (sumData.id ()) ≠ sumData.id () := by decide

theorem normalize_not_raw_composition_preserving :
    normalize.map (A := ()) (B := ()) (sumData.comp (A := ()) (B := ()) (C := ()) [1] [2]) ≠
      sumData.comp (A := ()) (B := ()) (C := ())
        (normalize.map (A := ()) (B := ()) [1]) (normalize.map (A := ()) (B := ()) [2]) := by
  decide

/-- Descent restores ordinary identity preservation without changing raw syntax. -/
theorem normalize_preserves_quotient_identity :
    normalize.toQuotient.map (𝟙 (⟨()⟩ : sumData.QuotientCat)) =
      𝟙 (normalize.toQuotient.obj ⟨()⟩) :=
  normalize.toQuotient.map_id _

theorem normalize_preserves_quotient_composition (f g : sumData.Hom () ()) :
    normalize.toQuotient.map (q f ≫ q g) =
      normalize.toQuotient.map (q f) ≫
        normalize.toQuotient.map (q g) :=
  normalize.toQuotient.map_comp _ _

theorem normalize_map_representative :
    normalize.toQuotient.map (q [1, 1]) =
      q [2] := rfl

/-- An empty representative of the semantic identity component. -/
def emptyComponents : RawNatTrans normalize normalize where
  app _ := []
  naturality f := by
    change ([f.sum] ++ []).sum = ([] ++ [f.sum]).sum
    simp

/-- A different raw representative of the same semantic component. -/
def zeroComponents : RawNatTrans normalize normalize where
  app _ := [0]
  naturality f := by
    change ([f.sum] ++ [0]).sum = ([0] ++ [f.sum]).sum
    simp

theorem raw_transformations_different : emptyComponents ≠ zeroComponents := by
  intro h
  have bad := congrArg (fun α : RawNatTrans normalize normalize => α.app ()) h
  exact raw_empty_ne_zero bad

theorem transformation_classes_equal :
    emptyComponents.toQuotient = zeroComponents.toQuotient :=
  (RawNatTrans.toQuotient_eq_iff _ _).2 (fun _ => rfl)

theorem transformation_class_reflection :
    emptyComponents.toQuotient = zeroComponents.toQuotient ↔
      ∀ A, sumData.Rel (emptyComponents.app A) (zeroComponents.app A) :=
  RawNatTrans.toQuotient_eq_iff _ _

/-- Data with a non-reflexive relation remains available for structural parsing. -/
abbrev unlawfulData : CategoryData Unit where
  Hom _ _ := Bool
  Rel _ _ := False
  id _ := false
  comp f g := f && g

theorem unlawful_operations_still_available :
    unlawfulData.comp (A := ()) true (unlawfulData.id ()) = false := rfl

theorem unlawful_has_no_laws : ¬ CategoryLaws unlawfulData := by
  intro h
  exact (h.equiv () ()).refl false

/-- A lawful quotient instance must not appear from the operations alone. -/
example : True := by
  fail_if_success have _ : CategoryLaws unlawfulData := inferInstance
  fail_if_success have _ : Category unlawfulData.QuotientCat := inferInstance
  trivial

/-- Existing Mathlib instances provide both bridges without repeating their laws. -/
example (C : Type*) [Category C] : CategoryLaws (CategoryData.ofCategory C) :=
  inferInstance

example (C : Type*) [Category C] :
    Category (CategoryData.ofCategory C).QuotientCat := inferInstance

/-- Functions are a concrete existing consumer, not only an abstract parameter. -/
theorem native_function_bridge (f g : ℕ ⟶ ℕ) :
    (CategoryData.ofCategory (Type)).quotientMap (A := ℕ) (B := ℕ) f =
      (CategoryData.ofCategory (Type)).quotientMap (A := ℕ) (B := ℕ) g ↔ f = g :=
  (CategoryData.ofCategory (Type)).quotientMap_eq_iff (A := ℕ) (B := ℕ) f g

end Tests.ViCAR.Category

