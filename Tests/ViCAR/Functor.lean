/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Functor
public import Tests.ViCAR.Category

/-! # Independent opposite and bifunctor consumers

The concrete list representation is retained while its relation identifies lists
with equal sums. Interchange of arguments and inverse components therefore work
semantically without asserting false equalities of lists.
-/

@[expose] public section

namespace Tests.ViCAR.Functor

open _root_.ViCAR CategoryTheory
open Tests.ViCAR.Category

/-- Reverse composition reverses the actual raw operands before quotienting. -/
theorem opposite_composition_order :
    sumData.opposite.comp (A := Opposite.op ()) (B := Opposite.op ())
      (C := Opposite.op ()) [1] [2] = [2, 1] := rfl

/-- The opposite comparison retains the original representative. -/
theorem opposite_representative (f : List ℕ) :
    sumData.oppositeQuotientFunctor.map
        (sumData.opposite.quotientMap (A := Opposite.op ()) (B := Opposite.op ()) f) =
      (q f).op := rfl

/-- A genuine native categorical equivalence, not just an object correspondence. -/
example : sumData.opposite.QuotientCat ≌ sumData.QuotientCatᵒᵖ :=
  sumData.oppositeQuotientEquivalence

/-- Concatenation is a bimap modulo sums, despite raw interleaving differences. -/
def appendBifunctor : RawBifunctor sumData sumData sumData where
  obj _ _ := ()
  map f g := f ++ g
  map_rel := by
    intro A B A' B' f g f' g' hf hg
    change f.sum = g.sum at hf
    change f'.sum = g'.sum at hg
    change (f ++ f').sum = (g ++ g').sum
    simp only [List.sum_append, hf, hg]
  map_id _ _ := rfl
  map_comp f g f' g' := by
    change ((f ++ g) ++ (f' ++ g')).sum = ((f ++ f') ++ (g ++ g')).sum
    simp only [List.sum_append]
    omega

theorem bimap_does_not_assert_raw_interchange :
    ([1] ++ [2]) ++ ([3] ++ [4]) ≠
      (([1] ++ [3]) ++ ([2] ++ [4]) : List ℕ) := by decide

theorem bimap_native_composition :
    appendBifunctor.toQuotient.map
        (Prod.mkHom (q [1]) (q [3]) ≫ Prod.mkHom (q [2]) (q [4])) =
      appendBifunctor.toQuotient.map (Prod.mkHom (q [1]) (q [3])) ≫
        appendBifunctor.toQuotient.map (Prod.mkHom (q [2]) (q [4])) :=
  appendBifunctor.toQuotient.map_comp _ _

theorem bimap_representative :
    appendBifunctor.toQuotient.map (Prod.mkHom (q [1, 1]) (q [2])) = q [1, 1, 2] := rfl

theorem commuted_bimap_representative :
    appendBifunctor.commute.toQuotient.map (Prod.mkHom (q [1]) (q [2])) = q [2, 1] := rfl

/-- The empty raw representative of an identity component. -/
def emptyBiComponents : RawBiNatTrans appendBifunctor appendBifunctor where
  app _ _ := []
  naturality f g := by
    change ((f ++ g) ++ []).sum = ([] ++ (f ++ g)).sum
    simp

/-- A distinct raw representative with the same semantic component. -/
def zeroBiComponents : RawBiNatTrans appendBifunctor appendBifunctor where
  app _ _ := [0]
  naturality f g := by
    change ((f ++ g) ++ [0]).sum = ([0] ++ (f ++ g)).sum
    simp

theorem bi_components_distinct : emptyBiComponents ≠ zeroBiComponents := by
  intro h
  have bad := congrArg
    (fun α : RawBiNatTrans appendBifunctor appendBifunctor => α.app () ()) h
  exact (by decide : ([] : List ℕ) ≠ [0]) bad

theorem bi_transformations_equal_after_descent :
    emptyBiComponents.toQuotient = zeroBiComponents.toQuotient :=
  (RawBiNatTrans.toQuotient_eq_iff _ _).2 (fun _ _ => rfl)

/-- The raw inverse may differ from the forward component and still be lawful. -/
def differingInverseBiIso : RawBiNatIso appendBifunctor appendBifunctor where
  app _ _ := ⟨[], [0]⟩
  app_laws _ _ := ⟨rfl, rfl⟩
  naturality := emptyBiComponents.naturality

theorem bi_iso_hom_inv :
    differingInverseBiIso.toQuotient.hom ≫ differingInverseBiIso.toQuotient.inv =
      𝟙 appendBifunctor.toQuotient :=
  differingInverseBiIso.toQuotient.hom_inv_id

/-- A raw contrafunctor on the commutative sum relation, with contravariance proved. -/
def sumContra : RawContraFunctor sumData sumData where
  obj _ := ()
  map f := f
  map_rel h := h
  map_id _ := rfl
  map_comp f g := by
    have hgf : List.sum (List.append g f) = List.sum g + List.sum f := List.sum_append
    have hfg : List.sum (List.append f g) = List.sum f + List.sum g := List.sum_append
    exact hgf.trans ((Nat.add_comm _ _).trans hfg.symm)

theorem contra_native_composition {A B C : sumData.QuotientCatᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) :
    (RawContraFunctor.toQuotient sumContra).map (f ≫ g) =
      (RawContraFunctor.toQuotient sumContra).map f ≫
        (RawContraFunctor.toQuotient sumContra).map g :=
  (RawContraFunctor.toQuotient sumContra).map_comp f g

/-- Unary natural isomorphism with different raw forward/inverse identity representatives. -/
def unaryZeroInverseIso : RawNatIso normalize normalize where
  app _ := ⟨[], [0]⟩
  app_laws _ := ⟨rfl, rfl⟩
  naturality := emptyComponents.naturality

/-- Exchanging the identity representatives gives a different raw isomorphism. -/
def unaryZeroForwardIso : RawNatIso normalize normalize where
  app _ := ⟨[0], []⟩
  app_laws _ := ⟨rfl, rfl⟩
  naturality := zeroComponents.naturality

theorem unary_raw_isomorphisms_different : unaryZeroInverseIso ≠ unaryZeroForwardIso := by
  intro h
  have bad := congrArg (fun α : RawNatIso normalize normalize => (α.app ()).hom) h
  exact (by decide : ([] : List ℕ) ≠ [0]) bad

theorem unary_isomorphisms_equal_after_descent :
    unaryZeroInverseIso.toQuotient = unaryZeroForwardIso.toQuotient :=
  (RawNatIso.toQuotient_eq_iff _ _).2 (fun _ => rfl)

/-- Forgetting the inverse recovers the chosen source forward transformation. -/
theorem unary_forward_transformation :
    unaryZeroInverseIso.hom = emptyComponents := rfl

/-- The inverse transformation keeps its distinct raw representative. -/
theorem unary_inverse_transformation :
    unaryZeroInverseIso.inv = zeroComponents := rfl

theorem unary_inverse_naturality (f : sumData.Hom () ()) :
    sumData.Rel
      (sumData.comp (normalize.map f) (unaryZeroInverseIso.inv.app ()))
      (sumData.comp (unaryZeroInverseIso.inv.app ()) (normalize.map f)) :=
  unaryZeroInverseIso.inv.naturality f

theorem unary_inverse_representative :
    unaryZeroInverseIso.toQuotient.inv.app ⟨()⟩ = q [0] := rfl

theorem unary_isomorphism_inverse_laws :
    unaryZeroInverseIso.toQuotient.hom ≫ unaryZeroInverseIso.toQuotient.inv =
      𝟙 normalize.toQuotient :=
  unaryZeroInverseIso.toQuotient.hom_inv_id

/-- Even unlawful source operations support raw functors and naturality data. -/
def lawlessSourceFunctor : RawFunctor unlawfulData sumData where
  obj _ := ()
  map _ := []
  map_rel _ := rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forward and inverse components for a natural isomorphism from unlawful source data. -/
def lawlessSourceIso : RawNatIso lawlessSourceFunctor lawlessSourceFunctor where
  app _ := ⟨[], [0]⟩
  app_laws _ := ⟨rfl, rfl⟩
  naturality _ := rfl

/-- Inverse naturality uses target coherence only; the source has no category laws. -/
theorem lawless_source_inverse_naturality (f : unlawfulData.Hom () ()) :
    sumData.Rel
      (sumData.comp (lawlessSourceFunctor.map f) (lawlessSourceIso.inv.app ()))
      (sumData.comp (lawlessSourceIso.inv.app ()) (lawlessSourceFunctor.map f)) :=
  lawlessSourceIso.inv.naturality f

example : True := by
  fail_if_success have _ : CategoryLaws unlawfulData := inferInstance
  have inverse : RawNatTrans lawlessSourceFunctor lawlessSourceFunctor := lawlessSourceIso.inv
  trivial

end Tests.ViCAR.Functor

