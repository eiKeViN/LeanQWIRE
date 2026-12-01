# Compiled Mathlib-study probes

These are ten independent Lean files tested against LeanQWIRE `8991196`, Lean 4.36.0
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. See the
[study](2026-12-01-ViCAR-MathlibStudy.md) for interpretation and primary sources.
They are research experiments, not installed public APIs or new project modules.

To reproduce, save each Lean block as its own file outside the repository source tree,
then run from the repository root with its pinned toolchain and built dependencies:

```sh
lake env lean /absolute/path/to/ProbeFile.lean
```

Each block was compiled separately and exited zero. The first uses `#guard_msgs` to
check an expected failure before installing a local corrective instance. The last emits
an unused-variable warning. Repeated imports/universe declarations and local instances
are intentional: do not concatenate these into one module. Fingerprints identify the
exact UTF-8 snippets checked by the coordinator.

## Setoid kernels, fibers and executable coercion

SHA-256: `4ec492860b79509cb3bfabea94ebd74561854d1b8d2d6a86ac6d26966eb71782`.

```lean
import ForMathlib.Order.Setoid.Map

namespace Learning
variable {α β : Type*} {r : Setoid α} {s : Setoid β}

-- Exposing the actual kernel gives access to Mathlib's first isomorphism theorem.
theorem homSetoid_eq_ker (r : Setoid α) (s : Setoid β) :
    Setoid.Hom.setoid r s = Setoid.ker (Setoid.Hom.quotientMap (r := r) (s := s)) := by
  ext f g
  exact (Setoid.Hom.quotientMap_eq_iff f g).symm

-- The existing section supplies a computable right inverse only if representatives can be chosen.
noncomputable def homEquivViaKernel (r : Setoid α) (s : Setoid β) :
    Quotient (Setoid.Hom.setoid r s) ≃ (Quotient r → Quotient s) :=
  (Quotient.congrRight (Setoid.ext_iff.1 (homSetoid_eq_ker r s))).trans
    (Setoid.quotientKerEquivOfRightInverse Setoid.Hom.quotientMap
      Setoid.Hom.ofQuotient Setoid.Hom.quotientMap_ofQuotient)

example (f : Setoid.Hom r s) : homEquivViaKernel r s (Quotient.mk _ f) = f.quotientMap := rfl

variable {ι : Type*} {A : ι → Type*}
theorem sigmaStep_equiv (r : ∀ i, Setoid (A i)) : Equivalence (Setoid.SigmaStep r) where
  refl := by
    rintro ⟨i, a⟩
    exact .same i a a ((r i).refl a)
  symm := by
    rintro _ _ h
    cases h with
    | same i a b h => exact .same i b a ((r i).symm h)
  trans := by
    rintro _ _ _ h k
    cases h with
    | same i a b h =>
      cases k with
      | same _ _ c k => exact .same i a c ((r i).trans h k)

theorem sigma_eq_step (r : ∀ i, Setoid (A i)) :
    Setoid.sigma r = ⟨Setoid.SigmaStep r, sigmaStep_equiv r⟩ := by
  change Relation.EqvGen.setoid (Setoid.SigmaStep r) = _
  exact Setoid.eqvGen_of_setoid ⟨_, sigmaStep_equiv r⟩

theorem sigma_rel_iff_step (r : ∀ i, Setoid (A i)) (x y : Σ i, A i) :
    Setoid.sigma r x y ↔ Setoid.SigmaStep r x y :=
  (sigmaStep_equiv r).eqvGen_iff

theorem sigma_mk_rel_iff (r : ∀ i, Setoid (A i)) (i : ι) (a b : A i) :
    Setoid.sigma r ⟨i, a⟩ ⟨i, b⟩ ↔ r i a b := by
  rw [sigma_eq_step]
  exact ⟨fun h => by cases h; assumption, fun h => .same i a b h⟩

-- Coercion use when the setoids themselves are noncomputable.
noncomputable def chosenSetoid : Setoid Nat := Classical.choice (show Nonempty (Setoid Nat) from ⟨⊥⟩)
/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'chosenSetoid', which is 'noncomputable' -/
#guard_msgs in
def runChosen (f : Setoid.Hom chosenSetoid chosenSetoid) (n : Nat) : Nat := f n

@[macro_inline]
local instance fixedFunLike : FunLike (Setoid.Hom r s) α β where
  coe := Setoid.Hom.toFun
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    cases h
    rfl
def runChosenFixed (f : Setoid.Hom chosenSetoid chosenSetoid) (n : Nat) : Nat := f n
end Learning
```

## Projection instance synthesis

SHA-256: `9be2ebb0b88b55eda5ce90737b25ae419ae53bba121e5e4d59f287760889cdd5`.

```lean
import ViCAR.Models.Cat

open CategoryTheory

example : (Cat.natIsoProjection.{0, 0}).Full := by
  fail_if_success infer_instance
  exact inferInstanceAs (Quotient.functor Cat.natIsoRel).Full

example : (Cat.natIsoProjection.{0, 0}).EssSurj := by
  fail_if_success infer_instance
  exact inferInstanceAs (Quotient.functor Cat.natIsoRel).EssSurj
```

## Raw functor categories and quotient consumers

SHA-256: `cc1a0ee9d678ebe70fc0fb59aa25f17507f849bc394e2c396378ece1b9fca67a`.

```lean
import ViCAR.Models.Cat
import Mathlib.CategoryTheory.CodiscreteCategory

open CategoryTheory ViCAR
universe vC vD uC uD w

namespace CatStudyAgent
variable {C : Type uC} {D : Type uD}
  (cC : CategoryData.{uC,vC} C) (cD : CategoryData.{uD,vD} D)
  [CategoryLaws cD]

def compose {F G H : RawFunctor cC cD} (α : RawNatTrans F G)
    (β : RawNatTrans G H) : RawNatTrans F H where
  app X := cD.comp (α.app X) (β.app X)
  naturality {A B} f := by
    have E := CategoryLaws.equiv (D := cD)
    exact (E _ _).trans
      ((E _ _).symm (CategoryLaws.assoc _ _ _))
      ((E _ _).trans
        (CategoryLaws.comp_congr (α.naturality f) ((E _ _).refl _))
        ((E _ _).trans
          (CategoryLaws.assoc _ _ _)
          ((E _ _).trans
            (CategoryLaws.comp_congr ((E _ _).refl _) (β.naturality f))
            ((E _ _).symm (CategoryLaws.assoc _ _ _)))))

def rawCategory : CategoryData (RawFunctor cC cD) where
  Hom F G := RawNatTrans F G
  Rel α β := ∀ X, cD.Rel (α.app X) (β.app X)
  id F := Models.rawNatIdentity cC cD F
  comp α β := compose cC cD α β

instance rawCategory_laws : CategoryLaws (rawCategory cC cD) where
  equiv _ _ := {
    refl := fun α X => (CategoryLaws.equiv _ _).refl (α.app X)
    symm := fun h X => (CategoryLaws.equiv _ _).symm (h X)
    trans := fun h h' X => (CategoryLaws.equiv _ _).trans (h X) (h' X) }
  comp_congr h h' X := CategoryLaws.comp_congr (h X) (h' X)
  id_comp α X := CategoryLaws.id_comp (α.app X)
  comp_id α X := CategoryLaws.comp_id (α.app X)
  assoc α β γ X := CategoryLaws.assoc (α.app X) (β.app X) (γ.app X)

-- All fields are provided by the input functors, even when target laws are unavailable.
def assemble {I : Type w} {C : I → Type uC}
    (cC : ∀ i, CategoryData.{uC,vC} (C i))
    {A : Type uD} (cA : CategoryData.{uD,vD} A) (F : ∀ i, RawFunctor cA (cC i)) :
    RawFunctor cA (Models.rawProductCategory cC) where
  obj X i := (F i).obj X
  map f i := (F i).map f
  map_rel h i := (F i).map_rel h
  map_id X i := (F i).map_id X
  map_comp f g i := (F i).map_comp f g

-- Candidate exported instances, using existing underlying instances.
example : (Cat.natIsoProjection.{vC,uC}).Full :=
  inferInstanceAs (Quotient.functor Cat.natIsoRel).Full
example : (Cat.natIsoProjection.{vC,uC}).EssSurj :=
  inferInstanceAs (Quotient.functor Cat.natIsoRel).EssSurj
example : (Models.catProjection.{vC,uC}).Full :=
  inferInstanceAs (Quotient.functor Cat.natIsoRel).Full

-- Equivalence, not strict isomorphism of categories, becomes object-isomorphism.
def equivToIso {C D : Cat.{vC,uC}} (e : C ≌ D) :
    Cat.natIsoProjection.obj C ≅ Cat.natIsoProjection.obj D where
  hom := Cat.natIsoProjection.map e.functor.toCatHom
  inv := Cat.natIsoProjection.map e.inverse.toCatHom
  hom_inv_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    apply (Cat.natIsoProjection_map_eq_iff _ _).2
    exact ⟨e.unitIso.symm⟩
  inv_hom_id := by
    rw [← Functor.map_comp, ← Functor.map_id]
    apply (Cat.natIsoProjection_map_eq_iff _ _).2
    exact ⟨e.counitIso⟩

-- Concrete use of the quotient universal property.
def isoClassesDescend : Cat.ModuloNatIso.{vC,uC} ⥤ Type uC :=
  CategoryTheory.Quotient.lift Cat.natIsoRel isomorphismClasses (by
    intro C D F G h
    ext X
    refine _root_.Quotient.inductionOn X (fun X => ?_)
    obtain ⟨e⟩ := h
    exact _root_.Quotient.sound ⟨e.app X⟩)

example : Cat.natIsoProjection ⋙ isoClassesDescend.{vC,uC} ≅ isomorphismClasses :=
  CategoryTheory.Quotient.lift.isLift _ _ _

end CatStudyAgent
```

## Cat quotient object isomorphisms versus equivalences

SHA-256: `53d14d5576f38417d8b6233f31f7381432eef8dc94f970595fc82c41fa78afa9`.

```lean
import ViCAR.Models.Cat

open CategoryTheory
universe v u

example (C D : Cat.{v,u}) :
    Nonempty (Cat.natIsoProjection.obj C ≅ Cat.natIsoProjection.obj D) ↔
      Nonempty (C ≌ D) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨F, hF⟩ := (Quotient.full_functor Cat.natIsoRel).map_surjective e.hom
    obtain ⟨G, hG⟩ := (Quotient.full_functor Cat.natIsoRel).map_surjective e.inv
    have hFG : Cat.natIsoProjection.map (F ≫ G) = Cat.natIsoProjection.map (𝟙 C) := by
      simpa only [Cat.natIsoProjection, Functor.map_comp, Functor.map_id, hF, hG]
        using e.hom_inv_id
    have hGF : Cat.natIsoProjection.map (G ≫ F) = Cat.natIsoProjection.map (𝟙 D) := by
      simpa only [Cat.natIsoProjection, Functor.map_comp, Functor.map_id, hF, hG]
        using e.inv_hom_id
    obtain ⟨η⟩ := (Cat.natIsoProjection_map_eq_iff _ _).1 hFG
    obtain ⟨ε⟩ := (Cat.natIsoProjection_map_eq_iff _ _).1 hGF
    exact ⟨CategoryTheory.Equivalence.mk F.toFunctor G.toFunctor η.symm ε⟩
  · rintro ⟨e⟩
    refine ⟨{
      hom := Cat.natIsoProjection.map e.functor.toCatHom
      inv := Cat.natIsoProjection.map e.inverse.toCatHom
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩
    · rw [← Functor.map_comp, ← Functor.map_id]
      exact (Cat.natIsoProjection_map_eq_iff _ _).2 ⟨e.unitIso.symm⟩
    · rw [← Functor.map_comp, ← Functor.map_id]
      exact (Cat.natIsoProjection_map_eq_iff _ _).2 ⟨e.counitIso⟩
```

## Representability and the setoid exponential

SHA-256: `ba3c46cdaaa0d1e4057fd83b4b43e8cd5d004a76292e10090b302a3426ce0f28`.

```lean
import ForMathlib.CategoryTheory.Limits.Shapes.Exponential
import Mathlib.CategoryTheory.RepresentedBy
import ViCAR.Models.Setoids

open CategoryTheory CategoryTheory.Limits

universe u v
namespace ExponentialStudy
variable {C : Type u} [Category.{v} C] {A B E E' : C}

theorem universal_element (W : ExponentialWitness A B E) :
    W.toRepresentableBy.homEquiv (𝟙 E) = W.evaluation := by
  change W.productMap (𝟙 E) ≫ W.evaluation = W.evaluation
  simp

theorem isRepresentedBy_evaluation (W : ExponentialWitness A B E) :
    W.evaluationPresheaf.IsRepresentedBy W.evaluation := by
  rw [← universal_element W]
  exact W.toRepresentableBy.isRepresentedBy

/-- Reconstruct the evaluation/transpose presentation from any representation,
    keeping the selected products exactly unchanged. -/
def fromRepresentation (W : ExponentialWitness A B E)
    (R : W.evaluationPresheaf.RepresentableBy E') : ExponentialWitness A B E' where
  product := W.product
  productIsLimit := W.productIsLimit
  evaluation := R.homEquiv (𝟙 E')
  transpose := R.homEquiv.symm
  beta f := by
    exact (R.homEquiv_comp (R.homEquiv.symm f) (𝟙 E')).symm.trans
      ((congrArg (fun g => R.homEquiv g) (Category.comp_id _)).trans
        (R.homEquiv.apply_symm_apply f))
  transpose_unique f g h := by
    apply R.homEquiv.injective
    exact ((congrArg (fun g => R.homEquiv g) (Category.comp_id g)).symm.trans
      ((R.homEquiv_comp g (𝟙 E')).trans h)).trans
        (R.homEquiv.apply_symm_apply f).symm

/-- An arbitrary witness can be compared with another choice of product cones. -/
def productComparison (W : ExponentialWitness A B E) (V : ExponentialWitness A B E')
    (X : C) : (V.product X).pt ⟶ (W.product X).pt :=
  BinaryFan.IsLimit.lift (W.productIsLimit X) (V.product X).fst (V.product X).snd

@[reassoc (attr := simp)] theorem comparison_fst
    (W : ExponentialWitness A B E) (V : ExponentialWitness A B E') (X : C) :
    productComparison W V X ≫ (W.product X).fst = (V.product X).fst :=
  BinaryFan.IsLimit.lift_fst _ _ _

@[reassoc (attr := simp)] theorem comparison_snd
    (W : ExponentialWitness A B E) (V : ExponentialWitness A B E') (X : C) :
    productComparison W V X ≫ (W.product X).snd = (V.product X).snd :=
  BinaryFan.IsLimit.lift_snd _ _ _

@[simp] theorem comparison_comp (W : ExponentialWitness A B E)
    (V : ExponentialWitness A B E') (X : C) :
    productComparison W V X ≫ productComparison V W X = 𝟙 _ := by
  apply BinaryFan.IsLimit.hom_ext (V.productIsLimit X) <;> simp

theorem comparison_naturality (W : ExponentialWitness A B E)
    (V : ExponentialWitness A B E') {X Y : C} (f : X ⟶ Y) :
    V.productMap f ≫ productComparison W V Y =
      productComparison W V X ≫ W.productMap f := by
  apply BinaryFan.IsLimit.hom_ext (W.productIsLimit Y) <;> simp [Category.assoc]

def presheafIso (W : ExponentialWitness A B E) (V : ExponentialWitness A B E') :
    W.evaluationPresheaf ≅ V.evaluationPresheaf :=
  NatIso.ofComponents
    (fun X => {
      hom := ↾fun f => productComparison W V X.unop ≫ f
      inv := ↾fun f => productComparison V W X.unop ≫ f
      hom_inv_id := by
        ext f
        change ((W.product X.unop).pt ⟶ B) at f
        change productComparison V W X.unop ≫ (productComparison W V X.unop ≫ f) = f
        rw [← Category.assoc, comparison_comp, Category.id_comp]
      inv_hom_id := by
        ext f
        change ((V.product X.unop).pt ⟶ B) at f
        change productComparison W V X.unop ≫ (productComparison V W X.unop ≫ f) = f
        rw [← Category.assoc, comparison_comp, Category.id_comp] })
    (by
      intro X Y f
      ext g
      change ((W.product X.unop).pt ⟶ B) at g
      change productComparison W V Y.unop ≫ (W.productMap f.unop ≫ g) =
        V.productMap f.unop ≫ (productComparison W V X.unop ≫ g)
      simpa only [Category.assoc] using
        congrArg (· ≫ g) (comparison_naturality W V f.unop).symm)

def exponentialUniqueUpToIso (W : ExponentialWitness A B E)
    (V : ExponentialWitness A B E') : E ≅ E' :=
  (W.toRepresentableBy.ofIso (presheafIso W V)).uniqueUpToIso V.toRepresentableBy

end ExponentialStudy

namespace SetoidStudy
open ViCAR.Setoids

def curryHom {X A B : ViCAR.Setoids.Cat.{u}} (f : object (prod X.obj A.obj) ⟶ B) :
    X ⟶ object (exponential A.obj B.obj) :=
  Quotient.liftOn f (fun f => map (curry f))
    (by intro f g h; apply Quotient.sound; exact fun x a => h (x, a))

def exponentialWitness (A B : ViCAR.Setoids.Cat.{u}) :
    ExponentialWitness A B (object (exponential A.obj B.obj)) where
  product X := productFan X A
  productIsLimit X := productIsLimit X A
  evaluation := map (eval A.obj B.obj)
  transpose := curryHom
  beta f := by
    refine Quotient.inductionOn f (fun f => ?_)
    apply Quotient.sound
    exact fun x => B.obj.setoid.refl _
  transpose_unique f g h := by
    revert h
    refine Quotient.inductionOn₂ f g (fun f g h => ?_)
    apply Quotient.sound
    exact fun x a => Quotient.exact h (x, a)

end SetoidStudy

#print axioms ExponentialStudy.isRepresentedBy_evaluation
#print axioms ExponentialStudy.fromRepresentation
#print axioms ExponentialStudy.exponentialUniqueUpToIso
#print axioms SetoidStudy.exponentialWitness
```

## Exact quotient universal property

SHA-256: `008c57aa73579fb0b7734b05344625441eceb9a4a97d7f2926565ca3044f713b`.

```lean
import ViCAR.Classes.Category

namespace Study
open CategoryTheory ViCAR
universe u v u' v'

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  {C : Type u'} [Category.{v'} C]

/-- Directly interpret the exact quotient in an ordinary mathematical category. -/
def quotientLift (F : RawFunctor D (CategoryData.ofCategory C)) : D.QuotientCat ⥤ C where
  obj A := F.obj A.obj
  map f := Quotient.liftOn f (fun f => F.map f) (fun _ _ h => F.map_rel h)
  map_id A := F.map_id A.obj
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    exact F.map_comp f g

def quotientRestrict (G : D.QuotientCat ⥤ C) : RawFunctor D (CategoryData.ofCategory C) where
  obj A := G.obj ⟨A⟩
  map f := G.map (D.quotientMap f)
  map_rel h := congrArg G.map ((D.quotientMap_eq_iff _ _).2 h)
  map_id A := G.map_id ⟨A⟩
  map_comp f g := G.map_comp (D.quotientMap f) (D.quotientMap g)

theorem quotientLift_restrict (G : D.QuotientCat ⥤ C) :
    quotientLift (quotientRestrict G) = G := by
  fapply Functor.hext
  · rintro ⟨A⟩
    rfl
  · rintro ⟨A⟩ ⟨B⟩ f
    refine Quotient.inductionOn f (fun f => ?_)
    rfl

theorem quotientRestrict_lift (F : RawFunctor D (CategoryData.ofCategory C)) :
    quotientRestrict (quotientLift F) = F := by
  cases F
  rfl

/-- The exact hom quotient has the expected universal property. -/
def quotientUniversalEquiv : RawFunctor D (CategoryData.ofCategory C) ≃ (D.QuotientCat ⥤ C) where
  toFun := quotientLift
  invFun := quotientRestrict
  left_inv := quotientRestrict_lift
  right_inv := quotientLift_restrict

end Study
```

## Lawless raw diagrams through Paths

SHA-256: `5e26eebe012a03bb81f860c21a53d1119737b8a8dc5220da9a816196f7b737aa`.

```lean
import ViCAR.Classes.Category
import Mathlib.CategoryTheory.PathCategory.Basic

namespace Study
open CategoryTheory ViCAR
universe u v u' v'

/-- Tag raw operations so separate choices on the same Obj do not collide. -/
structure RawCarrier {Obj : Type u} (D : CategoryData.{u,v} Obj) where
  obj : Obj

instance {Obj : Type u} (D : CategoryData.{u,v} Obj) : CategoryStruct.{v} (RawCarrier D) where
  Hom A B := D.Hom A.obj B.obj
  id A := D.id A.obj
  comp f g := D.comp f g

/-- The source is not required to satisfy CategoryLaws. -/
def rawPrefunctor {Obj : Type u} {Obj' : Type u'}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u',v'} Obj'} [CategoryLaws E]
    (F : RawFunctor D E) : RawCarrier D ⥤q E.QuotientCat where
  obj A := ⟨F.obj A.obj⟩
  map f := E.quotientMap (F.map f)

/-- An arbitrary raw source has an ordinary free categorical diagram. -/
def pathFunctor {Obj : Type u} {Obj' : Type u'}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u',v'} Obj'} [CategoryLaws E]
    (F : RawFunctor D E) : Paths (RawCarrier D) ⥤ E.QuotientCat :=
  Paths.lift (rawPrefunctor F)

theorem pathFunctor_generator {Obj : Type u} {Obj' : Type u'}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u',v'} Obj'} [CategoryLaws E]
    (F : RawFunctor D E) {A B : RawCarrier D} (f : A ⟶ B) :
    (pathFunctor F).map f.toPath = E.quotientMap (F.map f) :=
  Paths.lift_toPath (rawPrefunctor F) f

/-- CategoryLaws can hold while raw equality fails to be categorical. -/
def coarseData : CategoryData Unit where
  Hom _ _ := Nat
  Rel _ _ := True
  id _ := 0
  comp f g := f + g + 1

instance : CategoryLaws coarseData where
  equiv _ _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  comp_congr _ _ := trivial
  id_comp _ := trivial
  comp_id _ := trivial
  assoc _ _ _ := trivial

example : @coarseData.comp () () () (coarseData.id ()) (0 : Nat) ≠ (0 : Nat) := by
  change (0 + 0 + 1 : Nat) ≠ 0
  decide

end Study
```

## Relational graph and associator boundaries

SHA-256: `b1800cff7453d84c99de2110e3089b945e647f5a4108fdc58117918f20d737c0`.

```lean
import ViCAR.Models.Relations

open CategoryTheory MonoidalCategory

universe u

namespace ViCAR.Relations

-- Proposed representation boundary theorem: no implementation expansion downstream.
@[simp] theorem toRelCat_map_isoOfEquiv_hom_probe {t : RelationTensor}
    {X Y : Relations.{u} t} (e : X.carrier ≃ Y.carrier) :
    (toRelCat (t := t)).map (isoOfEquiv e).hom = (RelCat.isoOfEquiv e).hom := rfl

section
local instance : MonoidalCategory RelCat.{u} := RelCat.productMonoidal
local instance : MonoidalCategoryStruct (Relations.{u} .product) := productStruct

-- Same associator compatibility obligation as productInducingData.
example (X Y Z : Relations.{u} .product) :
    (toRelCat (t := .product)).map (α_ X Y Z).hom =
      (((Iso.refl _).symm ≪≫ ((Iso.refl _).symm ⊗ᵢ Iso.refl _))
        ≪≫ α_ (toRelCat.obj X) (toRelCat.obj Y) (toRelCat.obj Z)
        ≪≫ ((Iso.refl _ ⊗ᵢ Iso.refl _) ≪≫ Iso.refl _)).hom := by
  change (toRelCat (t := .product)).map
    (isoOfEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)).hom = _
  rw [toRelCat_map_isoOfEquiv_hom_probe]
  simp only [Iso.refl_symm, Iso.trans_hom, Iso.refl_hom, tensorIso_hom,
    id_tensorHom_id, Category.id_comp, Category.comp_id]
  rfl

end
end ViCAR.Relations

namespace CategoryTheory.RelCat

set_option backward.isDefEq.respectTransparency.types false

section
local instance : MonoidalCategory RelCat.{u} := productMonoidal
local instance : SymmetricCategory RelCat.{u} := productSymmetric

-- Structural coherence is a graph equality, unlike naturality for arbitrary relations.
example (X Y : RelCat.{u}) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  change graphFunctor.map (↾(Equiv.prodComm X Y)) ≫
    graphFunctor.map (↾(Equiv.prodComm Y X)) = graphFunctor.map (𝟙 (X × Y))
  rw [← Functor.map_comp]
  congr 1

-- A graph before an arbitrary relation evaluates the function, eliminating one witness.
theorem graph_comp_mem_probe {X Y Z : RelCat.{u}} (f : X → Y) (r : Y ⟶ Z)
    (x : X) (z : Z) :
    (x, z) ∈ (graphFunctor.map (↾f) ≫ r).rel ↔ (f x, z) ∈ r.rel := by
  change (∃ y, f x = y ∧ (y, z) ∈ r.rel) ↔ _
  simp

end
end CategoryTheory.RelCat
```

## Binary biproducts of relations

SHA-256: `dd2ee5c1be9bd4f97f04a5a2775acecbcb1c3119ac437deff6c0c5af367bcbce`.

```lean
import ForMathlib.CategoryTheory.Category.RelCat.Products
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

open CategoryTheory CategoryTheory.Limits

universe u

set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.RelCat

local instance : HasZeroMorphisms RelCat.{u} where
  zero _ _ := ⟨Hom.ofRel ∅⟩
  comp_zero f _ := by
    apply Hom.ext
    change f.rel.comp ∅ = ∅
    exact SetRel.comp_empty _
  zero_comp _ {_ _} f := by
    apply Hom.ext
    change SetRel.comp ∅ f.rel = ∅
    exact SetRel.empty_comp _

def sumBiconeProbe (X Y : RelCat.{u}) : BinaryBicone X Y where
  pt := sumObj X Y
  fst := sumFst X Y
  snd := sumSnd X Y
  inl := sumInl X Y
  inr := sumInr X Y
  inl_fst := by apply Hom.ext; ext ⟨x, y⟩; change (∃ p : X ⊕ Y, p = .inl x ∧ p = .inl y) ↔ x = y; simp
  inl_snd := by apply Hom.ext; ext ⟨x, y⟩; change (∃ p : X ⊕ Y, p = .inl x ∧ p = .inr y) ↔ False; simp
  inr_fst := by apply Hom.ext; ext ⟨x, y⟩; change (∃ p : X ⊕ Y, p = .inr x ∧ p = .inl y) ↔ False; simp
  inr_snd := by apply Hom.ext; ext ⟨x, y⟩; change (∃ p : X ⊕ Y, p = .inr x ∧ p = .inr y) ↔ x = y; simp

def sumBiconeIsBilimitProbe (X Y : RelCat.{u}) : (sumBiconeProbe X Y).IsBilimit where
  isLimit := sumProductIsLimit X Y
  isColimit := sumCoproductIsColimit X Y

example (X Y : RelCat.{u}) : HasBinaryBiproduct X Y :=
  HasBinaryBiproduct.mk ⟨sumBiconeProbe X Y, sumBiconeIsBilimitProbe X Y⟩

end CategoryTheory.RelCat
```

## Tagged-sum Cartesian consumers

SHA-256: `66a49c0df1997ba16dd3cca21bd528a262f38f2341fc710e42c4e93cd7e02c26`.

```lean
import ViCAR.Models.RelationsSum
open CategoryTheory MonoidalCategory
open ViCAR ViCAR.Relations
open CartesianMonoidalCategory
universe u
attribute [local instance] ViCAR.Relations.sumCartesian
#synth CartesianMonoidalCategory (Relations.{u} .sum)
example : (inferInstance : MonoidalCategory (Relations.{u} .sum)) = ViCAR.Relations.sumMonoidal := rfl
example (X Y : Relations.{u} .sum) : fst X Y = sumFst X Y := rfl
example (X Y : Relations.{u} .sum) : snd X Y = sumSnd X Y := rfl
example {X Y Z : Relations.{u} .sum} (f : X ⟶ Y) (g : X ⟶ Z) : lift f g = sumPair f g := rfl
example {V X Y Z : Relations.{u} .sum} (h : V ⟶ X) (f : X ⟶ Y) (g : X ⟶ Z) :
  h ≫ sumPair f g = sumPair (h ≫ f) (h ≫ g) := by
  change h ≫ lift f g = lift (h ≫ f) (h ≫ g)
  exact CartesianMonoidalCategory.comp_lift h f g
example (X : Relations.{u} .sum) : toUnit X = ofRel (fun _ _ => False) := rfl
example {X Y : Relations.{u} .sum} (f : X ⟶ Y) : f ≫ toUnit Y = toUnit X := by simp
example {X Y : Relations.{u} .sum} (f : X ⟶ Y) : (β_ X Y).hom ≫ sumFst Y X = sumSnd X Y := by
  change (β_ X Y).hom ≫ fst Y X = snd X Y
  exact CartesianMonoidalCategory.braiding_hom_fst X Y
```
