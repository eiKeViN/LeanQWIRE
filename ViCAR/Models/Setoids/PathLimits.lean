/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.PathCategory.Cones
public import ViCAR.Classes.Category.Paths
public import ViCAR.Models.Setoids.Quotient

/-!
# Native universal properties for lawless raw diagrams

The original raw limit and colimit are a native limit and colimit of the free
path interpretation. Generator compatibility is precisely path compatibility.
Native cones can be consumed by the representative constructions by choosing
representatives of their legs; the resulting morphisms are independent of those
choices because the hom quotient retains exactly pointwise target equivalence.
No laws on the raw indexing data occur in this file.
-/

@[expose] public section

universe u v

namespace ViCAR.Setoids

open CategoryTheory CategoryTheory.Limits

variable {K : Type u} {D : CategoryData.{u,v} K} (F : RawFunctor D data)

/-- Raw cone equations are equivalent to native compatibility with every free path. -/
theorem rawCone_compatible_iff {X : Obj.{u}} (leg : (j : K) → Map X (F.obj j)) :
    (∀ (i j : K) (f : D.Hom i j), Map.Rel (Map.comp (leg i) (F.map f)) (leg j)) ↔
      ∀ (i j : Paths (RawCarrier D)) (p : i ⟶ j),
        map (leg i.obj) ≫ F.toPaths.map p = map (leg j.obj) := by
  constructor
  · intro h
    apply (Paths.cone_compatible_iff F.toPaths (fun i => map (leg i.obj))).2
    intro i j f
    rw [RawFunctor.toPaths_map_toPath]
    exact (map_eq_iff _ _).2 (h i.obj j.obj f)
  · intro h i j f
    apply (map_eq_iff _ _).1
    have hh := h ((Paths.of (RawCarrier D)).obj ⟨i⟩)
      ((Paths.of (RawCarrier D)).obj ⟨j⟩) ((Paths.of (RawCarrier D)).map f)
    change map (leg i) ≫ F.toPaths.map
      (Quiver.Hom.toPath (show (show RawCarrier D from ⟨i⟩) ⟶ ⟨j⟩ from f)) =
        map (leg j) at hh
    simp only [RawFunctor.toPaths_map_toPath] at hh
    change map (Map.comp (leg i) (F.map f)) = map (leg j) at hh
    exact hh

/-- Raw cocone equations are equivalent to compatibility with every free path. -/
theorem rawCocone_compatible_iff {X : Obj.{u}} (leg : (j : K) → Map (F.obj j) X) :
    (∀ (i j : K) (f : D.Hom i j), Map.Rel (Map.comp (F.map f) (leg j)) (leg i)) ↔
      ∀ (i j : Paths (RawCarrier D)) (p : i ⟶ j),
        F.toPaths.map p ≫ map (leg j.obj) = map (leg i.obj) := by
  constructor
  · intro h
    apply (Paths.cocone_compatible_iff F.toPaths (fun i => map (leg i.obj))).2
    intro i j f
    rw [RawFunctor.toPaths_map_toPath]
    exact (map_eq_iff _ _).2 (h i.obj j.obj f)
  · intro h i j f
    apply (map_eq_iff _ _).1
    have hh := h ((Paths.of (RawCarrier D)).obj ⟨i⟩)
      ((Paths.of (RawCarrier D)).obj ⟨j⟩) ((Paths.of (RawCarrier D)).map f)
    change F.toPaths.map
      (Quiver.Hom.toPath (show (show RawCarrier D from ⟨i⟩) ⟶ ⟨j⟩ from f)) ≫
        map (leg j) = map (leg i) at hh
    simp only [RawFunctor.toPaths_map_toPath] at hh
    change map (Map.comp (F.map f) (leg j)) = map (leg i) at hh
    exact hh

/-- Choose a representative of a native setoid morphism. -/
noncomputable def homRepresentative {A B : Cat.{u}} (f : A ⟶ B) : Map A.obj B.obj := f.out

/-- Choosing a representative preserves the exact native morphism. -/
@[simp] theorem map_homRepresentative {A B : Cat.{u}} (f : A ⟶ B) :
    map (homRepresentative f) = f := Quotient.out_eq f

/-- A native free-path cone satisfies exactly the original raw generator square. -/
theorem cone_generator (c : Limits.Cone F.toPaths) {i j : K} (f : D.Hom i j) :
    c.π.app ((Paths.of (RawCarrier D)).obj ⟨i⟩) ≫ map (F.map f) =
      c.π.app ((Paths.of (RawCarrier D)).obj ⟨j⟩) := by
  calc
    _ = c.π.app ((Paths.of (RawCarrier D)).obj ⟨i⟩) ≫
        F.toPaths.map ((Paths.of (RawCarrier D)).map f) :=
      congrArg (fun q => c.π.app ((Paths.of (RawCarrier D)).obj ⟨i⟩) ≫ q)
        (F.toPaths_map_toPath f).symm
    _ = _ := c.w ((Paths.of (RawCarrier D)).map f)

/-- The cocone version of the exact native generator square. -/
theorem cocone_generator (c : Limits.Cocone F.toPaths) {i j : K} (f : D.Hom i j) :
    map (F.map f) ≫ c.ι.app ((Paths.of (RawCarrier D)).obj ⟨j⟩) =
      c.ι.app ((Paths.of (RawCarrier D)).obj ⟨i⟩) := by
  calc
    _ = F.toPaths.map ((Paths.of (RawCarrier D)).map f) ≫
        c.ι.app ((Paths.of (RawCarrier D)).obj ⟨j⟩) :=
      congrArg (fun q => q ≫ c.ι.app ((Paths.of (RawCarrier D)).obj ⟨j⟩))
        (F.toPaths_map_toPath f).symm
    _ = _ := c.w ((Paths.of (RawCarrier D)).map f)

namespace RawCone

variable {F} {X : Obj.{u}}

/-- Extend a representative cone along all paths by native composition. -/
def toPaths (c : RawCone F X) : Limits.Cone F.toPaths :=
  Paths.coneOfGenerators F.toPaths (fun j => map (c.leg j.obj)) (by
    intro i j f
    exact (rawCone_compatible_iff F c.leg).1 (fun _ _ f => c.comm f) i j f.toPath)

@[simp] theorem toPaths_pt (c : RawCone F X) : c.toPaths.pt = object X := rfl

@[simp] theorem toPaths_π_app (c : RawCone F X) (j : K) :
    c.toPaths.π.app ((Paths.of (RawCarrier D)).obj ⟨j⟩) = map (c.leg j) := rfl

/-- Choose representative legs of an arbitrary native cone over the free diagram. -/
noncomputable def ofPaths (c : Limits.Cone F.toPaths) : RawCone F c.pt.obj where
  leg j := homRepresentative (c.π.app ((Paths.of (RawCarrier D)).obj ⟨j⟩))
  comm {i j} f := by
    apply (map_eq_iff _ _).1
    exact (congrArg (fun q => q ≫ map (F.map f))
      (map_homRepresentative (c.π.app ((Paths.of (RawCarrier D)).obj ⟨i⟩)))).trans
      ((cone_generator F c f).trans
        (map_homRepresentative (c.π.app ((Paths.of (RawCarrier D)).obj ⟨j⟩))).symm)

@[simp] theorem map_ofPaths_leg (c : Limits.Cone F.toPaths) (j : K) :
    map ((ofPaths c).leg j) = c.π.app ((Paths.of (RawCarrier D)).obj ⟨j⟩) :=
  map_homRepresentative _

/-- Representative choices disappear again at the native cone boundary. -/
@[simp] theorem toPaths_ofPaths (c : Limits.Cone F.toPaths) : (ofPaths c).toPaths = c := by
  cases c with
  | mk pt π =>
    cases pt with
    | mk X =>
      have hπ : (ofPaths { pt := object X, π := π }).toPaths.π = π := by
        apply NatTrans.ext
        funext j
        exact map_ofPaths_leg { pt := object X, π := π } j.obj
      exact congrArg (Limits.Cone.mk (object X)) hπ

/-- Pointwise equivalence of legs is the exact relation used for raw cones. -/
def setoid (F : RawFunctor D data) (X : Obj.{u}) : Setoid (RawCone F X) where
  r c d := ∀ j, Map.Rel (c.leg j) (d.leg j)
  iseqv := ⟨fun _ _ => Map.Rel.refl _, fun h j => Map.Rel.symm (h j),
    fun h k j => Map.Rel.trans (h j) (k j)⟩

/-- Raw cones modulo their actual leg relation are exactly native cones with this vertex. -/
noncomputable def quotientEquiv (F : RawFunctor D data) (X : Obj.{u}) :
    Quotient (setoid F X) ≃
      ((Functor.const (Paths (RawCarrier D))).obj (object X) ⟶ F.toPaths) where
  toFun q := Quotient.liftOn q (fun c => c.toPaths.π) (by
    intro c d h
    apply NatTrans.ext
    funext j
    exact (map_eq_iff _ _).2 (h j.obj))
  invFun α := Quotient.mk _ (ofPaths { pt := object X, π := α })
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun c => ?_)
    apply Quotient.sound
    intro j
    exact (map_eq_iff _ _).1 (map_ofPaths_leg c.toPaths j)
  right_inv α := by
    apply NatTrans.ext
    funext j
    exact map_ofPaths_leg { pt := object X, π := α } j.obj

end RawCone

namespace RawCocone

variable {F} {X : Obj.{u}}

/-- Extend a representative cocone from generators to every native free path. -/
def toPaths (c : RawCocone F X) : Limits.Cocone F.toPaths :=
  Paths.coconeOfGenerators F.toPaths (fun j => map (c.leg j.obj)) (by
    intro i j f
    exact (rawCocone_compatible_iff F c.leg).1 (fun _ _ f => c.comm f) i j f.toPath)

@[simp] theorem toPaths_pt (c : RawCocone F X) : c.toPaths.pt = object X := rfl

@[simp] theorem toPaths_ι_app (c : RawCocone F X) (j : K) :
    c.toPaths.ι.app ((Paths.of (RawCarrier D)).obj ⟨j⟩) = map (c.leg j) := rfl

/-- Choose representative legs of an arbitrary native cocone. -/
noncomputable def ofPaths (c : Limits.Cocone F.toPaths) : RawCocone F c.pt.obj where
  leg j := homRepresentative (c.ι.app ((Paths.of (RawCarrier D)).obj ⟨j⟩))
  comm {i j} f := by
    apply (map_eq_iff _ _).1
    exact (congrArg (fun q => map (F.map f) ≫ q)
      (map_homRepresentative (c.ι.app ((Paths.of (RawCarrier D)).obj ⟨j⟩)))).trans
      ((cocone_generator F c f).trans
        (map_homRepresentative (c.ι.app ((Paths.of (RawCarrier D)).obj ⟨i⟩))).symm)

@[simp] theorem map_ofPaths_leg (c : Limits.Cocone F.toPaths) (j : K) :
    map ((ofPaths c).leg j) = c.ι.app ((Paths.of (RawCarrier D)).obj ⟨j⟩) :=
  map_homRepresentative _

@[simp] theorem toPaths_ofPaths (c : Limits.Cocone F.toPaths) : (ofPaths c).toPaths = c := by
  cases c with
  | mk pt ι =>
    cases pt with
    | mk X =>
      have hι : (ofPaths { pt := object X, ι := ι }).toPaths.ι = ι := by
        apply NatTrans.ext
        funext j
        exact map_ofPaths_leg { pt := object X, ι := ι } j.obj
      exact congrArg (Limits.Cocone.mk (object X)) hι

/-- The native cocone identifies precisely pointwise equivalent representative legs. -/
def setoid (F : RawFunctor D data) (X : Obj.{u}) : Setoid (RawCocone F X) where
  r c d := ∀ j, Map.Rel (c.leg j) (d.leg j)
  iseqv := ⟨fun _ _ => Map.Rel.refl _, fun h j => Map.Rel.symm (h j),
    fun h k j => Map.Rel.trans (h j) (k j)⟩

/-- Raw cocones modulo their leg relation are exactly native cocones with this vertex. -/
noncomputable def quotientEquiv (F : RawFunctor D data) (X : Obj.{u}) :
    Quotient (setoid F X) ≃
      (F.toPaths ⟶ (Functor.const (Paths (RawCarrier D))).obj (object X)) where
  toFun q := Quotient.liftOn q (fun c => c.toPaths.ι) (by
    intro c d h
    apply NatTrans.ext
    funext j
    exact (map_eq_iff _ _).2 (h j.obj))
  invFun α := Quotient.mk _ (ofPaths { pt := object X, ι := α })
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun c => ?_)
    apply Quotient.sound
    intro j
    exact (map_eq_iff _ _).1 (map_ofPaths_leg c.toPaths j)
  right_inv α := by
    apply NatTrans.ext
    funext j
    exact map_ofPaths_leg { pt := object X, ι := α } j.obj

end RawCocone

/-- The original compatible-family construction satisfies the full native limit property. -/
noncomputable def rawLimitPathIsLimit : IsLimit (rawLimitCone F).toPaths where
  lift c := map (rawLimitLift (RawCone.ofPaths c))
  fac c j := by
    change map (Map.comp (rawLimitLift (RawCone.ofPaths c))
      (rawLimitProjection F j.obj)) = c.π.app j
    exact ((map_eq_iff _ _).2 (rawLimitLift_projection (RawCone.ofPaths c) j.obj)).trans
      (RawCone.map_ofPaths_leg c j.obj)
  uniq c m hm := by
    revert hm
    refine Quotient.inductionOn m (fun m hm => ?_)
    apply (map_eq_iff _ _).2
    apply rawLimitLift_unique (RawCone.ofPaths c) m
    intro j
    apply (map_eq_iff _ _).1
    exact (hm ((Paths.of (RawCarrier D)).obj ⟨j⟩)).trans (RawCone.map_ofPaths_leg c j).symm

/-- The original generated-relation construction satisfies the full native colimit property. -/
noncomputable def rawColimitPathIsColimit : IsColimit (rawColimitCocone F).toPaths where
  desc c := map (rawColimitDesc (RawCocone.ofPaths c))
  fac c j := by
    change map (Map.comp (rawColimitInjection F j.obj)
      (rawColimitDesc (RawCocone.ofPaths c))) = c.ι.app j
    exact ((map_eq_iff _ _).2 (rawColimitInjection_desc (RawCocone.ofPaths c) j.obj)).trans
      (RawCocone.map_ofPaths_leg c j.obj)
  uniq c m hm := by
    revert hm
    refine Quotient.inductionOn m (fun m hm => ?_)
    apply (map_eq_iff _ _).2
    apply rawColimitDesc_unique (RawCocone.ofPaths c) m
    intro j
    apply (map_eq_iff _ _).1
    exact (hm ((Paths.of (RawCarrier D)).obj ⟨j⟩)).trans (RawCocone.map_ofPaths_leg c j).symm

/-- Interpreting representative setoids as types preserves this lawless-index limit. -/
noncomputable def rawLimitTypeIsLimit :
    IsLimit (quotientFunctor.mapCone (rawLimitCone F).toPaths) :=
  isLimitOfPreserves quotientFunctor (rawLimitPathIsLimit F)

/-- Interpreting representative setoids as types preserves this lawless-index colimit. -/
noncomputable def rawColimitTypeIsColimit :
    IsColimit (quotientFunctor.mapCocone (rawColimitCocone F).toPaths) :=
  isColimitOfPreserves quotientFunctor (rawColimitPathIsColimit F)

end ViCAR.Setoids
