/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category.Rewrite
public import ViCAR.Classes.Monoidal

/-!
# Raw tensor and isomorphism rewriting

Congruence, interchange and whiskered composition formulas hold in the selected
semantic relation. Candidate inverse pairs can be cancelled only with `IsoLaws`.
These helpers retain raw arrows and do not select a native quotient tensor.
-/

@[expose] public section

universe u v

namespace ViCAR

namespace IsoData

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  {A B : Obj} (I : IsoData D A B) [IsoLaws I]

/-- Cancel a forward/inverse pair before a remaining raw composite. -/
theorem hom_inv_comp {C : Obj} (f : D.Hom A C) :
    D.Rel (D.comp I.hom (D.comp I.inv f)) f :=
  D.rel_trans (D.rel_symm (CategoryLaws.assoc I.hom I.inv f))
    (D.rel_trans (D.rel_comp_right (IsoLaws.hom_inv_id (I := I)) f)
      (CategoryLaws.id_comp f))

/-- Cancel an inverse/forward pair before a remaining raw composite. -/
theorem inv_hom_comp {C : Obj} (f : D.Hom B C) :
    D.Rel (D.comp I.inv (D.comp I.hom f)) f :=
  D.rel_trans (D.rel_symm (CategoryLaws.assoc I.inv I.hom f))
    (D.rel_trans (D.rel_comp_right (IsoLaws.inv_hom_id (I := I)) f)
      (CategoryLaws.id_comp f))

end IsoData

namespace CategoryData

open CategoryTheory

variable {Obj : Type u} (D : CategoryData.{u,v} Obj) [CategoryLaws D]
  {A B : Obj} {I : IsoData D A B} [IsoLaws I]

/-- The quotient cancels a raw forward/inverse pair with actual inverse laws. -/
theorem quotientMap_hom_inv_id :
    D.quotientMap I.hom ≫ D.quotientMap I.inv = 𝟙 (⟨A⟩ : D.QuotientCat) :=
  (D.quotientMap_eq_iff _ _).2 (IsoLaws.hom_inv_id (I := I))

/-- The quotient cancels a raw inverse/forward pair with actual inverse laws. -/
theorem quotientMap_inv_hom_id :
    D.quotientMap I.inv ≫ D.quotientMap I.hom = 𝟙 (⟨B⟩ : D.QuotientCat) :=
  (D.quotientMap_eq_iff _ _).2 (IsoLaws.inv_hom_id (I := I))

/-- Cancel a raw forward/inverse pair before any quotient morphism. -/
theorem quotientMap_hom_inv_id_assoc {C : D.QuotientCat}
    (f : (⟨A⟩ : D.QuotientCat) ⟶ C) :
    D.quotientMap I.hom ≫ D.quotientMap I.inv ≫ f = f := by
  rw [← Category.assoc, D.quotientMap_hom_inv_id, Category.id_comp]

/-- Cancel a raw inverse/forward pair before any quotient morphism. -/
theorem quotientMap_inv_hom_id_assoc {C : D.QuotientCat}
    (f : (⟨B⟩ : D.QuotientCat) ⟶ C) :
    D.quotientMap I.inv ≫ D.quotientMap I.hom ≫ f = f := by
  rw [← Category.assoc, D.quotientMap_inv_hom_id, Category.id_comp]

end CategoryData

namespace MonoidalData

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  (M : MonoidalData D) [MonoidalLaws M]

/-- Interpret a raw tensor in its explicitly selected quotient tensor. -/
theorem quotientMap_tensorHom {A B A' B' : Obj}
    (f : D.Hom A B) (g : D.Hom A' B') :
    D.quotientMap (M.tensorHom f g) =
      M.quotientTensor (D.quotientMap f) (D.quotientMap g) := rfl

/-- A lawful raw associator has its recorded inverse laws available to inference. -/
instance associator_isoLaws (A B C : Obj) : IsoLaws (M.associator A B C) :=
  MonoidalLaws.associator_iso A B C

/-- A lawful raw left unitor has its recorded inverse laws available to inference. -/
instance leftUnitor_isoLaws (A : Obj) : IsoLaws (M.leftUnitor A) :=
  MonoidalLaws.leftUnitor_iso A

/-- A lawful raw right unitor has its recorded inverse laws available to inference. -/
instance rightUnitor_isoLaws (A : Obj) : IsoLaws (M.rightUnitor A) :=
  MonoidalLaws.rightUnitor_iso A

/-- Tensoring a semantic equivalence with a fixed left arrow preserves it. -/
theorem rel_tensor_left {A B A' B' : Obj} (f : D.Hom A B)
    {g h : D.Hom A' B'} (hgh : D.Rel g h) :
    D.Rel (M.tensorHom f g) (M.tensorHom f h) :=
  MonoidalLaws.tensor_congr (D.rel_refl f) hgh

/-- Tensoring a semantic equivalence with a fixed right arrow preserves it. -/
theorem rel_tensor_right {A B A' B' : Obj} {f g : D.Hom A B}
    (hfg : D.Rel f g) (h : D.Hom A' B') :
    D.Rel (M.tensorHom f h) (M.tensorHom g h) :=
  MonoidalLaws.tensor_congr hfg (D.rel_refl h)

/-- Split the left composite, executing the right arrow in the first layer. -/
theorem tensor_comp_left {A B C A' B' : Obj}
    (f : D.Hom A B) (g : D.Hom B C) (h : D.Hom A' B') :
    D.Rel (M.tensorHom (D.comp f g) h)
      (D.comp (M.tensorHom f h) (M.tensorHom g (D.id B'))) := by
  apply D.rel_symm
  exact D.rel_trans (MonoidalLaws.tensor_comp f g h (D.id B'))
    (M.rel_tensor_left (D.comp f g) (CategoryLaws.comp_id h))

/-- Split the right composite, executing the left arrow in the first layer. -/
theorem tensor_comp_right {A B A' B' C' : Obj}
    (f : D.Hom A B) (g : D.Hom A' B') (h : D.Hom B' C') :
    D.Rel (M.tensorHom f (D.comp g h))
      (D.comp (M.tensorHom f g) (M.tensorHom (D.id B) h)) := by
  apply D.rel_symm
  exact D.rel_trans (MonoidalLaws.tensor_comp f (D.id B) g h)
    (M.rel_tensor_right (CategoryLaws.comp_id f) (D.comp g h))

/-- Split the left composite, executing the right arrow in the second layer. -/
theorem tensor_comp_left_alt {A B C A' B' : Obj}
    (f : D.Hom A B) (g : D.Hom B C) (h : D.Hom A' B') :
    D.Rel (M.tensorHom (D.comp f g) h)
      (D.comp (M.tensorHom f (D.id A')) (M.tensorHom g h)) := by
  apply D.rel_symm
  exact D.rel_trans (MonoidalLaws.tensor_comp f g (D.id A') h)
    (M.rel_tensor_left (D.comp f g) (CategoryLaws.id_comp h))

/-- Split the right composite, executing the left arrow in the second layer. -/
theorem tensor_comp_right_alt {A B A' B' C' : Obj}
    (f : D.Hom A B) (g : D.Hom A' B') (h : D.Hom B' C') :
    D.Rel (M.tensorHom f (D.comp g h))
      (D.comp (M.tensorHom (D.id A) g) (M.tensorHom f h)) := by
  apply D.rel_symm
  exact D.rel_trans (MonoidalLaws.tensor_comp (D.id A) f g h)
    (M.rel_tensor_right (CategoryLaws.id_comp f) (D.comp g h))

/-- Arrows acting first on the right and then on the left give their tensor. -/
theorem id_tensorHom_comp_tensorHom_id {A B A' B' : Obj}
    (f : D.Hom A B) (g : D.Hom A' B') :
    D.Rel (D.comp (M.tensorHom (D.id A) g) (M.tensorHom f (D.id B')))
      (M.tensorHom f g) :=
  D.rel_trans (MonoidalLaws.tensor_comp (D.id A) f g (D.id B'))
    (MonoidalLaws.tensor_congr (CategoryLaws.id_comp f) (CategoryLaws.comp_id g))

/-- Arrows acting first on the left and then on the right give their tensor. -/
theorem tensorHom_id_comp_id_tensorHom {A B A' B' : Obj}
    (f : D.Hom A B) (g : D.Hom A' B') :
    D.Rel (D.comp (M.tensorHom f (D.id A')) (M.tensorHom (D.id B) g))
      (M.tensorHom f g) :=
  D.rel_trans (MonoidalLaws.tensor_comp f (D.id B) (D.id A') g)
    (MonoidalLaws.tensor_congr (CategoryLaws.comp_id f) (CategoryLaws.id_comp g))

/-- Right identity whiskering preserves sequential composition. -/
theorem tensor_comp_id_right {A B C : Obj}
    (f : D.Hom A B) (g : D.Hom B C) (X : Obj) :
    D.Rel (M.tensorHom (D.comp f g) (D.id X))
      (D.comp (M.tensorHom f (D.id X)) (M.tensorHom g (D.id X))) :=
  M.tensor_comp_left f g (D.id X)

/-- Left identity whiskering preserves sequential composition. -/
theorem tensor_comp_id_left (X : Obj) {A B C : Obj}
    (f : D.Hom A B) (g : D.Hom B C) :
    D.Rel (M.tensorHom (D.id X) (D.comp f g))
      (D.comp (M.tensorHom (D.id X) f) (M.tensorHom (D.id X) g)) :=
  M.tensor_comp_right (D.id X) f g

end MonoidalData

namespace BraidedData

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} {M : MonoidalData D}
  (B : BraidedData M) [BraidedLaws B]

/-- A lawful raw braiding has its recorded inverse laws available to inference. -/
instance braiding_isoLaws (A C : Obj) : IsoLaws (B.braiding A C) :=
  BraidedLaws.braiding_iso A C

end BraidedData

end ViCAR
