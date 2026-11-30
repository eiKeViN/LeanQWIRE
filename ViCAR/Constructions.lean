/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-! # Universal constructions and their source relation

Products, coproducts, exponentials and general (co)limits use Mathlib's actual
universal properties. These constructors take a proved limiting cone or
colimiting cocone, rather than silently assuming that every category has limits.
The final section exposes their factorization maps on original representatives
when the category is a `CategoryData.QuotientCat`; its equations retain the
original morphism relation.

Mathlib's native exponential adjunction curries `A ⊗ X ⟶ B`. The source
curries `X ⊗ A ⟶ B` instead. `sourceExponentialHomEquiv` explicitly braids
those inputs; the native `exponentialHomEquiv` keeps Mathlib's convention.
Both are convenience interfaces for a closed cartesian monoidal category.
`ExponentialWitness` expresses the source's weaker, pair-specific specification:
only the selected products with `A` and the exponential of this `A,B` are needed.
It assumes neither a terminal object nor exponentials for other target objects.
-/

@[expose] public section

namespace ViCAR.Constructions

open CategoryTheory CategoryTheory.Limits
open MonoidalCategory

universe u v uJ vJ w

section Universal

variable {C : Type u} [Category.{v} C]

/-- The source product map, using the chosen fan's proved universal property. -/
def binaryPair {A B X : C} {p : BinaryFan A B} (h : IsLimit p)
    (f : X ⟶ A) (g : X ⟶ B) : X ⟶ p.pt := BinaryFan.IsLimit.lift h f g

@[simp] theorem binaryPair_fst {A B X : C} {p : BinaryFan A B} (h : IsLimit p)
    (f : X ⟶ A) (g : X ⟶ B) : binaryPair h f g ≫ p.fst = f :=
  BinaryFan.IsLimit.lift_fst h f g

@[simp] theorem binaryPair_snd {A B X : C} {p : BinaryFan A B} (h : IsLimit p)
    (f : X ⟶ A) (g : X ⟶ B) : binaryPair h f g ≫ p.snd = g :=
  BinaryFan.IsLimit.lift_snd h f g

/-- Product factorization is unique for an arbitrary candidate product. -/
theorem binaryPair_unique {A B X : C} {p : BinaryFan A B} (h : IsLimit p)
    (f : X ⟶ A) (g : X ⟶ B) (k : X ⟶ p.pt)
    (hf : k ≫ p.fst = f) (hg : k ≫ p.snd = g) : k = binaryPair h f g :=
  BinaryFan.IsLimit.hom_ext h (hf.trans (binaryPair_fst h f g).symm)
    (hg.trans (binaryPair_snd h f g).symm)

/-- Dually, the universal map out of a candidate coproduct. -/
def binaryCopair {A B X : C} {p : BinaryCofan A B} (h : IsColimit p)
    (f : A ⟶ X) (g : B ⟶ X) : p.pt ⟶ X := BinaryCofan.IsColimit.desc h f g

@[simp] theorem binaryCopair_inl {A B X : C} {p : BinaryCofan A B} (h : IsColimit p)
    (f : A ⟶ X) (g : B ⟶ X) : p.inl ≫ binaryCopair h f g = f :=
  BinaryCofan.IsColimit.inl_desc h f g

@[simp] theorem binaryCopair_inr {A B X : C} {p : BinaryCofan A B} (h : IsColimit p)
    (f : A ⟶ X) (g : B ⟶ X) : p.inr ≫ binaryCopair h f g = g :=
  BinaryCofan.IsColimit.inr_desc h f g

theorem binaryCopair_unique {A B X : C} {p : BinaryCofan A B} (h : IsColimit p)
    (f : A ⟶ X) (g : B ⟶ X) (k : p.pt ⟶ X)
    (hf : p.inl ≫ k = f) (hg : p.inr ≫ k = g) : k = binaryCopair h f g :=
  BinaryCofan.IsColimit.hom_ext h (hf.trans (binaryCopair_inl h f g).symm)
    (hg.trans (binaryCopair_inr h f g).symm)

/-- Arbitrary indexed pairing: no finite-index restriction is introduced. -/
def indexedPair {I : Type w} {F : I → C} {p : Fan F} (h : IsLimit p)
    {X : C} (f : ∀ i, X ⟶ F i) : X ⟶ p.pt := Fan.IsLimit.lift h f

@[simp] theorem indexedPair_proj {I : Type w} {F : I → C} {p : Fan F} (h : IsLimit p)
    {X : C} (f : ∀ i, X ⟶ F i) (i : I) : indexedPair h f ≫ p.proj i = f i :=
  Fan.IsLimit.fac h f i

theorem indexedPair_unique {I : Type w} {F : I → C} {p : Fan F} (h : IsLimit p)
    {X : C} (f : ∀ i, X ⟶ F i) (k : X ⟶ p.pt)
    (hk : ∀ i, k ≫ p.proj i = f i) : k = indexedPair h f :=
  Fan.IsLimit.hom_ext h _ _ (fun i => (hk i).trans (indexedPair_proj h f i).symm)

/-- Arbitrary indexed copairing, including empty and infinite index types. -/
def indexedCopair {I : Type w} {F : I → C} {p : Cofan F} (h : IsColimit p)
    {X : C} (f : ∀ i, F i ⟶ X) : p.pt ⟶ X := Cofan.IsColimit.desc h f

@[simp] theorem indexedCopair_inj {I : Type w} {F : I → C} {p : Cofan F}
    (h : IsColimit p) {X : C} (f : ∀ i, F i ⟶ X) (i : I) :
    p.inj i ≫ indexedCopair h f = f i := Cofan.IsColimit.fac h f i

theorem indexedCopair_unique {I : Type w} {F : I → C} {p : Cofan F}
    (h : IsColimit p) {X : C} (f : ∀ i, F i ⟶ X) (k : p.pt ⟶ X)
    (hk : ∀ i, p.inj i ≫ k = f i) : k = indexedCopair h f :=
  Cofan.IsColimit.hom_ext h _ _ (fun i => (hk i).trans (indexedCopair_inj h f i).symm)

variable {J : Type uJ} [Category.{vJ} J] {F : J ⥤ C}

/-- General cone factorization, with all diagram naturality already in the cone. -/
def limitFactor {c : Cone F} (h : IsLimit c) (s : Cone F) : s.pt ⟶ c.pt := h.lift s

@[simp] theorem limitFactor_proj {c : Cone F} (h : IsLimit c) (s : Cone F) (j : J) :
    limitFactor h s ≫ c.π.app j = s.π.app j := h.fac s j

theorem limitFactor_unique {c : Cone F} (h : IsLimit c) (s : Cone F) (f : s.pt ⟶ c.pt)
    (hf : ∀ j, f ≫ c.π.app j = s.π.app j) : f = limitFactor h s := h.uniq s f hf

/-- Universal cone points are unique up to a specified isomorphism. -/
def limitIso {c d : Cone F} (hc : IsLimit c) (hd : IsLimit d) : c.pt ≅ d.pt :=
  hc.conePointUniqueUpToIso hd

/-- General cocone factorization. -/
def colimitFactor {c : Cocone F} (h : IsColimit c) (s : Cocone F) : c.pt ⟶ s.pt := h.desc s

@[simp] theorem colimitFactor_inj {c : Cocone F} (h : IsColimit c) (s : Cocone F) (j : J) :
    c.ι.app j ≫ colimitFactor h s = s.ι.app j := h.fac s j

theorem colimitFactor_unique {c : Cocone F} (h : IsColimit c) (s : Cocone F)
    (f : c.pt ⟶ s.pt) (hf : ∀ j, c.ι.app j ≫ f = s.ι.app j) :
    f = colimitFactor h s := h.uniq s f hf

/-- Dually, universal cocone points are unique up to isomorphism. -/
def colimitIso {c d : Cocone F} (hc : IsColimit c) (hd : IsColimit d) : c.pt ≅ d.pt :=
  hc.coconePointUniqueUpToIso hd

end Universal

section PairSpecificExponential

variable {C : Type u} [Category.{v} C]

/-- A pair-specific exponential with the source's parameter-first convention.
The product with the fixed input `A` is selected for each parameter object.
There is no terminal-object, monoidal, or globally-closed-category premise. -/
structure ExponentialWitness (A B E : C) where
  /-- The selected product of the parameter object with the fixed input. -/
  product (X : C) : BinaryFan X A
  /-- These selected fans are actual categorical products. -/
  productIsLimit (X : C) : IsLimit (product X)
  /-- Evaluate a function represented by `E` at an input in `A`. -/
  evaluation : (product E).pt ⟶ B
  /-- Transpose a map on the selected product with parameter-first input order. -/
  transpose {X : C} (f : (product X).pt ⟶ B) : X ⟶ E
  /-- Evaluation of the transpose recovers the original map. -/
  beta {X : C} (f : (product X).pt ⟶ B) :
    binaryPair (productIsLimit E) ((product X).fst ≫ transpose f) (product X).snd ≫
        evaluation = f
  /-- Every factor through evaluation equals the selected transpose. -/
  transpose_unique {X : C} (f : (product X).pt ⟶ B) (g : X ⟶ E)
    (h : binaryPair (productIsLimit E) ((product X).fst ≫ g) (product X).snd ≫
      evaluation = f) : g = transpose f

namespace ExponentialWitness

variable {A B E : C} (W : ExponentialWitness A B E)

/-- Uncurrying uses the witness's selected product and its evaluation map. -/
def uncurry {X : C} (g : X ⟶ E) : (W.product X).pt ⟶ B :=
  binaryPair (W.productIsLimit E) ((W.product X).fst ≫ g) (W.product X).snd ≫ W.evaluation

/-- The source universal property yields a hom equivalence for this one pair. -/
def homEquiv {X : C} : ((W.product X).pt ⟶ B) ≃ (X ⟶ E) where
  toFun := W.transpose
  invFun := W.uncurry
  left_inv := W.beta
  right_inv g := (W.transpose_unique (W.uncurry g) g rfl).symm

/-- Pair-specific exponential beta, with no stronger categorical assumptions. -/
theorem uncurry_transpose {X : C} (f : (W.product X).pt ⟶ B) :
    W.uncurry (W.transpose f) = f := W.beta f

/-- Pair-specific exponential eta follows from uniqueness of the transpose. -/
theorem transpose_uncurry {X : C} (g : X ⟶ E) :
    W.transpose (W.uncurry g) = g := W.homEquiv.apply_symm_apply g

end ExponentialWitness

end PairSpecificExponential

section Exponential

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {A X B : C} [Closed A]

/-- The exponential universal property as an equivalence of hom types.
The tensor is the selected categorical product, not an unrelated tensor. -/
def exponentialHomEquiv : (A ⊗ X ⟶ B) ≃ (X ⟶ (ihom A).obj B) :=
  (ihom.adjunction A).homEquiv X B

/-- Exponential beta law, using the actual chosen closed structure. -/
theorem exponential_beta (f : A ⊗ X ⟶ B) :
    MonoidalClosed.uncurry (exponentialHomEquiv f) = f :=
  MonoidalClosed.uncurry_curry f

/-- Exponential eta law proves uniqueness of the transpose. -/
theorem exponential_eta (f : X ⟶ (ihom A).obj B) :
    exponentialHomEquiv (MonoidalClosed.uncurry f) = f :=
  MonoidalClosed.curry_uncurry f

variable [SymmetricCategory C]

/-- The source exponential convention: the parameter `X` precedes the input
`A`, so a map `X ⊗ A ⟶ B` transposes to `X ⟶ (A ⟶ B)`. The supplied symmetric
braiding belongs to the selected cartesian monoidal structure. -/
def sourceExponentialHomEquiv : (X ⊗ A ⟶ B) ≃ (X ⟶ (ihom A).obj B) where
  toFun f := MonoidalClosed.curry ((β_ A X).hom ≫ f)
  invFun g := (β_ X A).hom ≫ MonoidalClosed.uncurry g
  left_inv f := by
    dsimp only
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]
  right_inv g := by
    dsimp only
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
      MonoidalClosed.curry_uncurry]

/-- Source currying is native currying after the explicit input swap. -/
theorem sourceExponentialHomEquiv_apply (f : X ⊗ A ⟶ B) :
    sourceExponentialHomEquiv f = exponentialHomEquiv ((β_ A X).hom ≫ f) := rfl

/-- Source exponential beta law, including restoration of source argument order. -/
theorem sourceExponential_beta (f : X ⊗ A ⟶ B) :
    (β_ X A).hom ≫ MonoidalClosed.uncurry (sourceExponentialHomEquiv f) = f :=
  sourceExponentialHomEquiv.symm_apply_apply f

/-- Source exponential eta law establishes uniqueness of the source transpose. -/
theorem sourceExponential_eta (f : X ⟶ (ihom A).obj B) :
    sourceExponentialHomEquiv ((β_ X A).hom ≫ MonoidalClosed.uncurry f) = f :=
  sourceExponentialHomEquiv.apply_symm_apply f

end Exponential

section RawFactorization

variable {Obj : Type u} (D : CategoryData.{u,v} Obj) [CategoryLaws D]
  {J : Type uJ} [Category.{vJ} J] {F : J ⥤ D.QuotientCat}

/-- Choosing a representative does not change the quotient arrow. -/
@[simp] theorem representative_class {A B : D.QuotientCat} (f : A ⟶ B) :
    D.quotientMap (Quotient.out f) = f := Quotient.out_eq f

/-- A raw representative of the universal cone factorization. This is a
mathematical choice, not an executable representative-selection algorithm. -/
noncomputable def rawLimitFactor {c : Cone F} (h : IsLimit c) (s : Cone F) :
    D.Hom s.pt.obj c.pt.obj := Quotient.out (h.lift s)

@[simp] theorem rawLimitFactor_class {c : Cone F} (h : IsLimit c) (s : Cone F) :
    D.quotientMap (rawLimitFactor D h s) = h.lift s := Quotient.out_eq _

/-- Cone factorization holds in the original raw relation after choosing
representatives of the cone legs. -/
theorem rawLimitFactor_proj {c : Cone F} (h : IsLimit c) (s : Cone F) (j : J) :
    D.Rel (D.comp (rawLimitFactor D h s) (Quotient.out (c.π.app j)))
      (Quotient.out (s.π.app j)) := by
  apply (D.quotientMap_eq_iff _ _).1
  simpa only [D.quotientMap_comp, rawLimitFactor_class, representative_class] using h.fac s j

/-- Raw cone factors are unique modulo the consumer's relation, not raw equality. -/
theorem rawLimitFactor_unique {c : Cone F} (h : IsLimit c) (s : Cone F)
    (f : D.Hom s.pt.obj c.pt.obj)
    (hf : ∀ j, D.Rel (D.comp f (Quotient.out (c.π.app j)))
      (Quotient.out (s.π.app j))) : D.Rel f (rawLimitFactor D h s) := by
  apply (D.quotientMap_eq_iff _ _).1
  rw [rawLimitFactor_class]
  apply h.uniq s
  intro j
  simpa only [D.quotientMap_comp, representative_class] using (D.quotientMap_eq_iff _ _).2 (hf j)

/-- Raw representative of the universal cocone factorization. -/
noncomputable def rawColimitFactor {c : Cocone F} (h : IsColimit c) (s : Cocone F) :
    D.Hom c.pt.obj s.pt.obj := Quotient.out (h.desc s)

@[simp] theorem rawColimitFactor_class {c : Cocone F} (h : IsColimit c) (s : Cocone F) :
    D.quotientMap (rawColimitFactor D h s) = h.desc s := Quotient.out_eq _

theorem rawColimitFactor_inj {c : Cocone F} (h : IsColimit c) (s : Cocone F) (j : J) :
    D.Rel (D.comp (Quotient.out (c.ι.app j)) (rawColimitFactor D h s))
      (Quotient.out (s.ι.app j)) := by
  apply (D.quotientMap_eq_iff _ _).1
  simpa only [D.quotientMap_comp, rawColimitFactor_class, representative_class] using h.fac s j

theorem rawColimitFactor_unique {c : Cocone F} (h : IsColimit c) (s : Cocone F)
    (f : D.Hom c.pt.obj s.pt.obj)
    (hf : ∀ j, D.Rel (D.comp (Quotient.out (c.ι.app j)) f)
      (Quotient.out (s.ι.app j))) : D.Rel f (rawColimitFactor D h s) := by
  apply (D.quotientMap_eq_iff _ _).1
  rw [rawColimitFactor_class]
  apply h.uniq s
  intro j
  simpa only [D.quotientMap_comp, representative_class] using (D.quotientMap_eq_iff _ _).2 (hf j)

end RawFactorization

end ViCAR.Constructions
