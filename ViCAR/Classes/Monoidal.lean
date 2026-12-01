/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import ViCAR.Classes.Category

/-!
# Monoidal structures on raw morphisms

The raw operations and their laws are separate. Once the laws have been supplied,
`MonoidalData.monoidalCategory` equips the hom-setoid quotient with Mathlib's
monoidal structure. It is an explicit value, rather than a global instance:
clients can choose distinct tensor products on the same category.
-/

@[expose] public section

universe u v

namespace ViCAR

open CategoryTheory
open scoped MonoidalCategory

/-- A pair of raw arrows, without an assertion that they are inverse. -/
structure IsoData {Obj : Type u} (D : CategoryData.{u,v} Obj) (A B : Obj) where
  /-- Forward arrow. -/
  hom : D.Hom A B
  /-- Reverse arrow. -/
  inv : D.Hom B A

/-- The inverse laws for a raw pair of arrows, modulo the chosen relation. -/
class IsoLaws {Obj : Type u} {D : CategoryData.{u,v} Obj} {A B : Obj}
    (I : IsoData D A B) : Prop where
  hom_inv_id : D.Rel (D.comp I.hom I.inv) (D.id A)
  inv_hom_id : D.Rel (D.comp I.inv I.hom) (D.id B)

/-- Raw tensor operations and structural arrows. Coherence is supplied separately. -/
structure MonoidalData {Obj : Type u} (D : CategoryData.{u,v} Obj) where
  /-- Tensor product of objects. -/
  tensorObj : Obj → Obj → Obj
  /-- Tensor unit. -/
  tensorUnit : Obj
  /-- Tensor product of raw arrows. -/
  tensorHom : {A B A' B' : Obj} → D.Hom A B → D.Hom A' B' →
    D.Hom (tensorObj A A') (tensorObj B B')
  /-- Associator and its candidate inverse. -/
  associator : ∀ A B C, IsoData D (tensorObj (tensorObj A B) C) (tensorObj A (tensorObj B C))
  /-- Left unitor and its candidate inverse. -/
  leftUnitor : ∀ A, IsoData D (tensorObj tensorUnit A) A
  /-- Right unitor and its candidate inverse. -/
  rightUnitor : ∀ A, IsoData D (tensorObj A tensorUnit) A

/-- Congruence and monoidal coherence, all stated on the original raw arrows. -/
class MonoidalLaws {Obj : Type u} {D : CategoryData.{u,v} Obj}
    (M : MonoidalData D) : Prop where
  tensor_congr : ∀ {A B A' B'} {f g : D.Hom A B} {f' g' : D.Hom A' B'},
    D.Rel f g → D.Rel f' g' → D.Rel (M.tensorHom f f') (M.tensorHom g g')
  associator_iso : ∀ A B C, IsoLaws (M.associator A B C)
  leftUnitor_iso : ∀ A, IsoLaws (M.leftUnitor A)
  rightUnitor_iso : ∀ A, IsoLaws (M.rightUnitor A)
  tensor_id : ∀ A B, D.Rel (M.tensorHom (D.id A) (D.id B)) (D.id (M.tensorObj A B))
  tensor_comp : ∀ {A B C A' B' C'}
    (f : D.Hom A B) (g : D.Hom B C) (f' : D.Hom A' B') (g' : D.Hom B' C'),
    D.Rel (D.comp (M.tensorHom f f') (M.tensorHom g g'))
      (M.tensorHom (D.comp f g) (D.comp f' g'))
  associator_naturality : ∀ {A B C A' B' C'}
    (f : D.Hom A A') (g : D.Hom B B') (h : D.Hom C C'),
    D.Rel (D.comp (M.tensorHom (M.tensorHom f g) h) (M.associator A' B' C').hom)
      (D.comp (M.associator A B C).hom (M.tensorHom f (M.tensorHom g h)))
  leftUnitor_naturality : ∀ {A B} (f : D.Hom A B),
    D.Rel (D.comp (M.tensorHom (D.id M.tensorUnit) f) (M.leftUnitor B).hom)
      (D.comp (M.leftUnitor A).hom f)
  rightUnitor_naturality : ∀ {A B} (f : D.Hom A B),
    D.Rel (D.comp (M.tensorHom f (D.id M.tensorUnit)) (M.rightUnitor B).hom)
      (D.comp (M.rightUnitor A).hom f)
  pentagon : ∀ A B C E,
    D.Rel
      (D.comp (M.tensorHom (M.associator A B C).hom (D.id E))
        (D.comp (M.associator A (M.tensorObj B C) E).hom
          (M.tensorHom (D.id A) (M.associator B C E).hom)))
      (D.comp (M.associator (M.tensorObj A B) C E).hom
        (M.associator A B (M.tensorObj C E)).hom)
  triangle : ∀ A B,
    D.Rel (D.comp (M.associator A M.tensorUnit B).hom
        (M.tensorHom (D.id A) (M.leftUnitor B).hom))
      (M.tensorHom (M.rightUnitor A).hom (D.id B))

/-- Raw braiding and candidate inverse, without coherence assumptions. -/
structure BraidedData {Obj : Type u} {D : CategoryData.{u,v} Obj} (M : MonoidalData D) where
  /-- Interchange the two tensor factors. -/
  braiding : ∀ A B, IsoData D (M.tensorObj A B) (M.tensorObj B A)

/-- Braiding inverse, naturality and both hexagon laws modulo the raw relation. -/
class BraidedLaws {Obj : Type u} {D : CategoryData.{u,v} Obj} {M : MonoidalData D}
    (B : BraidedData M) : Prop where
  braiding_iso : ∀ A E, IsoLaws (B.braiding A E)
  naturality_right : ∀ (A) {E F} (f : D.Hom E F),
    D.Rel (D.comp (M.tensorHom (D.id A) f) (B.braiding A F).hom)
      (D.comp (B.braiding A E).hom (M.tensorHom f (D.id A)))
  naturality_left : ∀ {A E} (f : D.Hom A E) F,
    D.Rel (D.comp (M.tensorHom f (D.id F)) (B.braiding E F).hom)
      (D.comp (B.braiding A F).hom (M.tensorHom (D.id F) f))
  hexagon_forward : ∀ A E F,
    D.Rel
      (D.comp (M.associator A E F).hom (D.comp (B.braiding A (M.tensorObj E F)).hom
        (M.associator E F A).hom))
      (D.comp (M.tensorHom (B.braiding A E).hom (D.id F))
        (D.comp (M.associator E A F).hom (M.tensorHom (D.id E) (B.braiding A F).hom)))
  hexagon_reverse : ∀ A E F,
    D.Rel
      (D.comp (M.associator A E F).inv (D.comp (B.braiding (M.tensorObj A E) F).hom
        (M.associator F A E).inv))
      (D.comp (M.tensorHom (D.id A) (B.braiding E F).hom)
        (D.comp (M.associator A F E).inv (M.tensorHom (B.braiding A F).hom (D.id E))))

/-- Symmetry is an additional law on a specified braiding. -/
class SymmetricLaws {Obj : Type u} {D : CategoryData.{u,v} Obj} {M : MonoidalData D}
    (B : BraidedData M) : Prop where
  symmetry : ∀ A E, D.Rel (D.comp (B.braiding A E).hom (B.braiding E A).hom)
    (D.id (M.tensorObj A E))

namespace IsoData

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D] {A B : Obj}

/-- A raw inverse pair gives an actual isomorphism in the semantic quotient. -/
def toQuotientIso (I : IsoData D A B) (h : IsoLaws I) :
    (⟨A⟩ : D.QuotientCat) ≅ ⟨B⟩ where
  hom := D.quotientMap I.hom
  inv := D.quotientMap I.inv
  hom_inv_id := (D.quotientMap_eq_iff _ _).2 h.hom_inv_id
  inv_hom_id := (D.quotientMap_eq_iff _ _).2 h.inv_hom_id

end IsoData

namespace MonoidalData

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  (M : MonoidalData D) [MonoidalLaws M]

/-- The tensor descends to the quotient because it respects the raw relation. -/
def quotientTensor {A B A' B' : D.QuotientCat} (f : A ⟶ B) (g : A' ⟶ B') :
    (⟨M.tensorObj A.obj A'.obj⟩ : D.QuotientCat) ⟶ ⟨M.tensorObj B.obj B'.obj⟩ :=
  Quotient.liftOn₂ f g (fun f g => D.quotientMap (M.tensorHom f g))
    (fun _ _ _ _ hf hg => Quotient.sound (MonoidalLaws.tensor_congr hf hg))

@[simp] theorem quotientTensor_mk {A B A' B' : Obj} (f : D.Hom A B) (g : D.Hom A' B') :
    M.quotientTensor (D.quotientMap f) (D.quotientMap g) =
      D.quotientMap (M.tensorHom f g) := rfl

/-- Lift the specified structural operations, retaining their original inverse proofs. -/
@[instance_reducible] def quotientMonoidalStruct : MonoidalCategoryStruct D.QuotientCat where
  tensorObj A B := ⟨M.tensorObj A.obj B.obj⟩
  tensorUnit := ⟨M.tensorUnit⟩
  tensorHom := M.quotientTensor
  whiskerLeft A {_ _} f := M.quotientTensor (𝟙 A) f
  whiskerRight {_ _} f A := M.quotientTensor f (𝟙 A)
  associator A B C := (M.associator A.obj B.obj C.obj).toQuotientIso
    (MonoidalLaws.associator_iso _ _ _)
  leftUnitor A := (M.leftUnitor A.obj).toQuotientIso (MonoidalLaws.leftUnitor_iso _)
  rightUnitor A := (M.rightUnitor A.obj).toQuotientIso (MonoidalLaws.rightUnitor_iso _)

/-- Build Mathlib's monoidal category from the raw congruence and coherence laws.

The choice is explicit so that two different tensors can coexist on the same carrier.
-/
@[instance_reducible] def monoidalCategory : MonoidalCategory D.QuotientCat := by
  letI := M.quotientMonoidalStruct
  apply MonoidalCategory.ofTensorHom
  · rintro ⟨A⟩ ⟨B⟩
    exact (D.quotientMap_eq_iff _ _).2 (MonoidalLaws.tensor_id A B)
  · exact fun _ {_ _} _ => rfl
  · exact fun {_ _} _ _ => rfl
  · intro A B C A' B' C' f f' g g'
    refine Quotient.inductionOn₂ f f' (fun f f' => ?_)
    refine Quotient.inductionOn₂ g g' (fun g g' => ?_)
    exact (D.quotientMap_eq_iff _ _).2 (MonoidalLaws.tensor_comp f g f' g')
  · intro A B C A' B' C' f g h
    refine Quotient.inductionOn₃ f g h (fun f g h => ?_)
    exact (D.quotientMap_eq_iff _ _).2 (MonoidalLaws.associator_naturality f g h)
  · intro A B f
    refine Quotient.inductionOn f (fun f => ?_)
    exact (D.quotientMap_eq_iff _ _).2 (MonoidalLaws.leftUnitor_naturality f)
  · intro A B f
    refine Quotient.inductionOn f (fun f => ?_)
    exact (D.quotientMap_eq_iff _ _).2 (MonoidalLaws.rightUnitor_naturality f)
  · rintro ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨E⟩
    exact (D.quotientMap_eq_iff _ _).2 (MonoidalLaws.pentagon A B C E)
  · rintro ⟨A⟩ ⟨B⟩
    exact (D.quotientMap_eq_iff _ _).2 (MonoidalLaws.triangle A B)

end MonoidalData

namespace BraidedData

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  {M : MonoidalData D} [MonoidalLaws M] (B : BraidedData M) [BraidedLaws B]

/-- Descend the specified raw braiding to the monoidal quotient. -/
@[instance_reducible] def braidedCategory :
    letI := M.monoidalCategory; BraidedCategory D.QuotientCat := by
  letI := M.monoidalCategory
  refine { braiding := ?_
           braiding_naturality_right := ?_
           braiding_naturality_left := ?_
           hexagon_forward := ?_
           hexagon_reverse := ?_ }
  · exact fun A E => (B.braiding A.obj E.obj).toQuotientIso (BraidedLaws.braiding_iso _ _)
  · intro A E F f
    refine Quotient.inductionOn f (fun f => ?_)
    exact (D.quotientMap_eq_iff _ _).2 (BraidedLaws.naturality_right A.obj f)
  · intro A E f F
    refine Quotient.inductionOn f (fun f => ?_)
    exact (D.quotientMap_eq_iff _ _).2 (BraidedLaws.naturality_left f F.obj)
  · rintro ⟨A⟩ ⟨E⟩ ⟨F⟩
    exact (D.quotientMap_eq_iff _ _).2 (BraidedLaws.hexagon_forward A E F)
  · rintro ⟨A⟩ ⟨E⟩ ⟨F⟩
    exact (D.quotientMap_eq_iff _ _).2 (BraidedLaws.hexagon_reverse A E F)

/-- The symmetry law descends without introducing any stronger raw equality. -/
@[instance_reducible] def symmetricCategory [SymmetricLaws B] :
    letI := M.monoidalCategory; SymmetricCategory D.QuotientCat := by
  letI := M.monoidalCategory
  letI := B.braidedCategory
  refine { symmetry := ?_ }
  rintro ⟨A⟩ ⟨E⟩
  exact (D.quotientMap_eq_iff _ _).2 (SymmetricLaws.symmetry A E)

end BraidedData

namespace IsoData

/-- Reuse a Mathlib isomorphism as raw data over the equality adapter. -/
def ofIso {C : Type u} [Category.{v} C] {A B : C} (I : A ≅ B) :
    IsoData (CategoryData.ofCategory C) A B where
  hom := I.hom
  inv := I.inv

instance ofIso_laws {C : Type u} [Category.{v} C] {A B : C} (I : A ≅ B) :
    IsoLaws (ofIso I) where
  hom_inv_id := I.hom_inv_id
  inv_hom_id := I.inv_hom_id

end IsoData

namespace MonoidalData

/-- Any existing Mathlib monoidal category supplies raw tensor data immediately. -/
def ofCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    MonoidalData (CategoryData.ofCategory C) where
  tensorObj := MonoidalCategory.tensorObj
  tensorUnit := 𝟙_ C
  tensorHom := MonoidalCategory.tensorHom
  associator A B E := IsoData.ofIso (α_ A B E)
  leftUnitor A := IsoData.ofIso (λ_ A)
  rightUnitor A := IsoData.ofIso (ρ_ A)

/-- The adapter reuses all native laws; consumers supply no new proofs. -/
instance ofCategory_laws (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    MonoidalLaws (ofCategory C) where
  tensor_congr := by intros; subst_vars; rfl
  associator_iso A B E := IsoData.ofIso_laws (α_ A B E)
  leftUnitor_iso A := IsoData.ofIso_laws (λ_ A)
  rightUnitor_iso A := IsoData.ofIso_laws (ρ_ A)
  tensor_id := MonoidalCategory.id_tensorHom_id
  tensor_comp f g f' g' := MonoidalCategory.tensorHom_comp_tensorHom f f' g g'
  associator_naturality := MonoidalCategory.associator_naturality
  leftUnitor_naturality {A B} f := by
    change A ⟶ B at f
    change (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ B).hom = (λ_ A).hom ≫ f
    rw [MonoidalCategory.id_tensorHom]
    exact MonoidalCategory.leftUnitor_naturality f
  rightUnitor_naturality {A B} f := by
    change A ⟶ B at f
    change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ B).hom = (ρ_ A).hom ≫ f
    rw [MonoidalCategory.tensorHom_id]
    exact MonoidalCategory.rightUnitor_naturality f
  pentagon A B E F := by
    change ((α_ A B E).hom ⊗ₘ 𝟙 F) ≫ (α_ A (B ⊗ E) F).hom ≫
      (𝟙 A ⊗ₘ (α_ B E F).hom) =
        (α_ (A ⊗ B) E F).hom ≫ (α_ A B (E ⊗ F)).hom
    simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc] using
      MonoidalCategory.pentagon A B E F
  triangle A B := by
    change (α_ A (𝟙_ C) B).hom ≫ (𝟙 A ⊗ₘ (λ_ B).hom) = ((ρ_ A).hom ⊗ₘ 𝟙 B)
    simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
      MonoidalCategory.triangle A B

end MonoidalData

namespace BraidedData

/-- Existing Mathlib braiding as raw data, attached to its precise tensor choice. -/
def ofCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] :
    BraidedData (MonoidalData.ofCategory C) where
  braiding A B := IsoData.ofIso (β_ A B)

instance ofCategory_laws (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : BraidedLaws (ofCategory C) where
  braiding_iso A B := IsoData.ofIso_laws (β_ A B)
  naturality_right A {E F} f := by
    change E ⟶ F at f
    change (𝟙 A ⊗ₘ f) ≫ (β_ A _).hom = (β_ A _).hom ≫ (f ⊗ₘ 𝟙 A)
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact BraidedCategory.braiding_naturality_right A f
  naturality_left {A E} f B := by
    change A ⟶ E at f
    change (f ⊗ₘ 𝟙 B) ≫ (β_ _ B).hom = (β_ _ B).hom ≫ (𝟙 B ⊗ₘ f)
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact BraidedCategory.braiding_naturality_left f B
  hexagon_forward A B E := by
    change (α_ A B E).hom ≫ (β_ A (B ⊗ E)).hom ≫ (α_ B E A).hom =
      ((β_ A B).hom ⊗ₘ 𝟙 E) ≫ (α_ B A E).hom ≫ (𝟙 B ⊗ₘ (β_ A E).hom)
    simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Category.assoc] using
      BraidedCategory.hexagon_forward A B E
  hexagon_reverse A B E := by
    change (α_ A B E).inv ≫ (β_ (A ⊗ B) E).hom ≫ (α_ E A B).inv =
      (𝟙 A ⊗ₘ (β_ B E).hom) ≫ (α_ A E B).inv ≫ ((β_ A E).hom ⊗ₘ 𝟙 B)
    simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Category.assoc] using
      BraidedCategory.hexagon_reverse A B E

instance ofCategory_symmetricLaws (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : SymmetricLaws (ofCategory C) where
  symmetry := SymmetricCategory.symmetry

end BraidedData

end ViCAR
