/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import ViCAR.Models.Cat

/-!
# Category-of-categories and indexed-family acceptance

The two explicit functors below disagree on objects, but become equal precisely
in the source natural-isomorphism quotient. Empty and infinite products exercise
the index-polymorphic interface rather than a finite-family replacement.
-/

@[expose] public section

namespace Tests.ViCAR.Cat

open CategoryTheory ViCAR.Models

/-- The identity of the two-object codiscrete category. -/
def boolIdentity : Codiscrete Bool ⥤ Codiscrete Bool := 𝟭 _

/-- A functor with constant object map, hence different from the identity. -/
def boolConstant : Codiscrete Bool ⥤ Codiscrete Bool := Codiscrete.functor (fun _ => false)

theorem boolFunctors_different : boolIdentity ≠ boolConstant := by
  intro h
  have e := congrArg (fun F : Codiscrete Bool ⥤ Codiscrete Bool =>
    (F.obj ⟨true⟩).as) h
  exact Bool.noConfusion e

theorem boolFunctors_naturallyIsomorphic : naturallyIsomorphic boolIdentity boolConstant :=
  ⟨Codiscrete.natIso⟩

theorem boolFunctors_sameClass :
    catProjection.map boolIdentity.toCatHom = catProjection.map boolConstant.toCatHom :=
  (functor_class_eq_iff _ _).2 boolFunctors_naturallyIsomorphic

theorem boolFunctors_sameRawClass :
    catData.quotientMap boolIdentity.toCatHom = catData.quotientMap boolConstant.toCatHom :=
  (catData_map_eq_iff _ _).2 boolFunctors_naturallyIsomorphic

theorem boolFunctors_class_reflects :
    catProjection.map boolIdentity.toCatHom = catProjection.map boolConstant.toCatHom ↔
      naturallyIsomorphic boolIdentity boolConstant := functor_class_eq_iff _ _

theorem transformation_component_bridge (α β : boolIdentity ⟶ boolConstant) :
    α = β ↔ ∀ X, α.app X = β.app X := natTrans_eq_iff_components α β

/-- Composition of infinitely indexed morphisms is still pointwise composition. -/
theorem infinite_product_comp (X Y Z : ℕ → Codiscrete Bool) (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : ℕ) : (f ≫ g) i = f i ≫ g i := rfl

theorem infinite_product_ext (X Y : ℕ → Codiscrete Bool) (f g : X ⟶ Y) :
    f = g ↔ ∀ i, f i = g i := pi_morphism_eq_iff f g

/-- Empty indexed products retain the empty-family morphism type. -/
theorem empty_product_ext (X Y : PEmpty → Codiscrete Bool) (f g : X ⟶ Y) : f = g :=
  (pi_morphism_eq_iff f g).2 (fun i => PEmpty.elim i)

theorem assembled_projection (F : ℕ → (Codiscrete Bool ⥤ Codiscrete Bool)) (i : ℕ)
    (X : Codiscrete Bool) :
    (productFunctor F ⋙ productComponent (fun _ : ℕ => Codiscrete Bool) i).obj X =
      (F i).obj X := rfl

example : catProjection.Full := inferInstance
example : catProjection.EssSurj := inferInstance

example (C D : Cat) :
    Nonempty (catProjection.obj C ≅ catProjection.obj D) ↔ Nonempty (C ≌ D) :=
  nonempty_catProjection_obj_iso_iff C D

section RawRelation

/-- The first counter is semantic; the second records irrelevant raw history. -/
def counters : ViCAR.CategoryData PUnit where
  Hom _ _ := ℕ × ℕ
  Rel f g := f.1 = g.1
  id _ := (0, 0)
  comp f g := (f.1 + g.1, f.2 + g.2)

instance : ViCAR.CategoryLaws counters where
  equiv _ _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  comp_congr hf hg := by change _ + _ = _ + _; rw [hf, hg]
  id_comp f := Nat.zero_add f.1
  comp_id f := Nat.add_zero f.1
  assoc f g h := Nat.add_assoc f.1 g.1 h.1

def identityRaw : ViCAR.RawFunctor counters counters where
  obj X := X
  map f := f
  map_rel h := h
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Different histories produce genuinely different raw transformations. -/
def history (n : ℕ) : ViCAR.RawNatTrans identityRaw identityRaw where
  app _ := (0, n)
  naturality f := by
    change f.1 + 0 = 0 + f.1
    exact Nat.add_comm _ _

theorem histories_different : history 1 ≠ history 2 := by
  intro h
  have e := congrArg (fun α : ViCAR.RawNatTrans identityRaw identityRaw =>
    (α.app PUnit.unit).2) h
  exact (by decide : (1 : ℕ) ≠ 2) e

theorem histories_sameFunctorCategoryArrow :
    (rawFunctorCategory counters counters).quotientMap (history 1) =
      (rawFunctorCategory counters counters).quotientMap (history 2) :=
  (rawFunctorCategory_map_eq_iff _ _ _ _).2 (fun _ => rfl)

theorem history_comp_keeps_semantic_counter (m n : ℕ) :
    counters.Rel ((rawNatCompose counters counters (history m) (history n)).app PUnit.unit)
      ((history 0).app PUnit.unit) := rfl

theorem raw_infinite_family_sameArrow :
    (rawProductCategory (fun _ : ℕ => counters)).quotientMap
        (A := fun _ => PUnit.unit) (B := fun _ => PUnit.unit) (fun i => (0, i)) =
      (rawProductCategory (fun _ : ℕ => counters)).quotientMap
        (A := fun _ => PUnit.unit) (B := fun _ => PUnit.unit) (fun i => (0, i + 1)) :=
  (ViCAR.CategoryData.quotientMap_eq_iff _ _ _).2 (fun _ => rfl)

/-- Comparison retains the native transformation represented by a raw history. -/
example :
    (ViCAR.rawFunctorCategoryComparison counters counters).map
      ((rawFunctorCategory counters counters).quotientMap (history 7)) =
      (history 7).toQuotient := rfl

example : (ViCAR.rawFunctorCategoryComparison counters counters).Faithful := inferInstance
example : (ViCAR.rawFunctorCategoryComparison counters counters).Full := inferInstance
example : (ViCAR.rawFunctorCategoryComparison counters counters).EssSurj := inferInstance

noncomputable example : (rawFunctorCategory counters counters).QuotientCat ≌
    (counters.QuotientCat ⥤ counters.QuotientCat) :=
  ViCAR.rawFunctorCategoryEquivalence counters counters

/-- Native transformation lifting chooses a history but recovers its actual semantics. -/
example :
    (ViCAR.RawNatTrans.ofQuotient counters counters (history 7).toQuotient).toQuotient =
      (history 7).toQuotient := by simp

example (F : counters.QuotientCat ⥤ counters.QuotientCat) :
    (ViCAR.RawFunctor.ofQuotient counters counters F).toQuotient = F := by simp

example (f : counters.Hom PUnit.unit PUnit.unit) :
    counters.Rel
      ((ViCAR.RawFunctor.ofQuotient counters counters identityRaw.toQuotient).map f) f :=
  ViCAR.RawFunctor.ofQuotient_toQuotient_map_rel counters counters identityRaw f

/-- This source deliberately has no reflexive relation. -/
def lawlessSource : ViCAR.CategoryData PUnit where
  Hom _ _ := PUnit
  Rel _ _ := False
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

theorem lawlessSource_has_no_laws : ¬ ViCAR.CategoryLaws lawlessSource := by
  intro h
  exact (h.equiv PUnit.unit PUnit.unit).refl PUnit.unit

/-- A constant interpretation still exists from that lawless source. -/
def lawlessInterpretation : ViCAR.RawFunctor lawlessSource counters where
  obj _ := PUnit.unit
  map _ := (0, 0)
  map_rel h := False.elim h
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The raw functor category needs only target laws, even for this impossible source. -/
example : ViCAR.CategoryLaws (ViCAR.rawFunctorCategory lawlessSource counters) :=
  inferInstance

example : ViCAR.RawNatTrans lawlessInterpretation lawlessInterpretation :=
  rawNatCompose lawlessSource counters
    (rawNatIdentity lawlessSource counters lawlessInterpretation)
    (rawNatIdentity lawlessSource counters lawlessInterpretation)

example {I : Type} {C : I → Type}
    (cC : ∀ i, ViCAR.CategoryData (C i)) (i : I) [ViCAR.CategoryLaws (cC i)] :
    ViCAR.RawFunctor (ViCAR.rawProductCategory cC) (cC i) := rawProductComponent cC i

/-- Assembly uses the supplied functor laws, requiring no laws on any raw category. -/
example {I : Type} {A : Type} {C : I → Type}
    (cA : ViCAR.CategoryData A) (cC : ∀ i, ViCAR.CategoryData (C i))
    (F : ∀ i, ViCAR.RawFunctor cA (cC i)) :
    ViCAR.RawFunctor cA (ViCAR.rawProductCategory cC) := rawProductFunctor cC cA F

end RawRelation

end Tests.ViCAR.Cat
