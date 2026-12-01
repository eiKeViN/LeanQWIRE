/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.RepresentedBy

/-!
# An exponential for one pair of objects

An `ExponentialWitness A B E` chooses products `X × A` and represents the
presheaf of maps from these products to `B`. It does not require a terminal
object, a monoidal structure or exponentials for other pairs. Its universal
property connects in both directions to Mathlib's `Functor.RepresentableBy`.

`ChosenProductsWith A` exposes the product presheaf before a representation is
chosen. Native uniqueness compares witnesses even when their selected products
and exponential carriers differ, preserving evaluation and transposition.
-/

@[expose] public section

namespace CategoryTheory.Limits

universe u v
variable {C : Type u} [Category.{v} C]

/-- Selected products with a fixed right factor. This is data, independent of any
exponential or global choice of finite products. -/
structure ChosenProductsWith (A : C) where
  /-- The selected product of each parameter object with `A`. -/
  product (X : C) : BinaryFan X A
  /-- Each selected cone satisfies the product universal property. -/
  productIsLimit (X : C) : IsLimit (product X)

namespace ChosenProductsWith

variable {A : C} (P : ChosenProductsWith A)

/-- The selected product's action on a map of parameter objects. -/
def productMap {X Y : C} (f : X ⟶ Y) : (P.product X).pt ⟶ (P.product Y).pt :=
  BinaryFan.IsLimit.lift (P.productIsLimit Y)
    ((P.product X).fst ≫ f) (P.product X).snd

@[reassoc (attr := simp)] theorem productMap_fst {X Y : C} (f : X ⟶ Y) :
    P.productMap f ≫ (P.product Y).fst = (P.product X).fst ≫ f :=
  BinaryFan.IsLimit.lift_fst _ _ _

@[reassoc (attr := simp)] theorem productMap_snd {X Y : C} (f : X ⟶ Y) :
    P.productMap f ≫ (P.product Y).snd = (P.product X).snd :=
  BinaryFan.IsLimit.lift_snd _ _ _

@[simp] theorem productMap_id (X : C) : P.productMap (𝟙 X) = 𝟙 (P.product X).pt := by
  apply BinaryFan.IsLimit.hom_ext (P.productIsLimit X) <;> simp

@[simp] theorem productMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.productMap (f ≫ g) = P.productMap f ≫ P.productMap g := by
  apply BinaryFan.IsLimit.hom_ext (P.productIsLimit Z) <;> simp [Category.assoc]

/-- The presheaf of maps from the selected products to a fixed output object. -/
def evaluationPresheaf (B : C) : Cᵒᵖ ⥤ Type v where
  obj X := (P.product X.unop).pt ⟶ B
  map f := ↾fun h => P.productMap f.unop ≫ h
  map_id X := by ext h; simp
  map_comp f g := by ext h; simp [Category.assoc]

/-- Compare two choices of the same product, from `Q` to `P`. -/
def comparison (Q : ChosenProductsWith A) (X : C) :
    (Q.product X).pt ⟶ (P.product X).pt :=
  BinaryFan.IsLimit.lift (P.productIsLimit X) (Q.product X).fst (Q.product X).snd

@[reassoc (attr := simp)] theorem comparison_fst (Q : ChosenProductsWith A) (X : C) :
    P.comparison Q X ≫ (P.product X).fst = (Q.product X).fst :=
  BinaryFan.IsLimit.lift_fst _ _ _

@[reassoc (attr := simp)] theorem comparison_snd (Q : ChosenProductsWith A) (X : C) :
    P.comparison Q X ≫ (P.product X).snd = (Q.product X).snd :=
  BinaryFan.IsLimit.lift_snd _ _ _

@[simp] theorem comparison_comp (Q R : ChosenProductsWith A) (X : C) :
    P.comparison Q X ≫ R.comparison P X = R.comparison Q X := by
  apply BinaryFan.IsLimit.hom_ext (R.productIsLimit X) <;> simp

@[simp] theorem comparison_self (X : C) : P.comparison P X = 𝟙 _ := by
  apply BinaryFan.IsLimit.hom_ext (P.productIsLimit X) <;> simp

/-- Canonical isomorphism between selected product objects. -/
def productIso (Q : ChosenProductsWith A) (X : C) :
    (P.product X).pt ≅ (Q.product X).pt where
  hom := Q.comparison P X
  inv := P.comparison Q X
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- Product comparison commutes with parameter maps. -/
@[reassoc] theorem comparison_naturality (Q : ChosenProductsWith A)
    {X Y : C} (f : X ⟶ Y) :
    Q.productMap f ≫ P.comparison Q Y = P.comparison Q X ≫ P.productMap f := by
  apply BinaryFan.IsLimit.hom_ext (P.productIsLimit Y) <;> simp [Category.assoc]

/-- The exponential presheaf is independent, up to natural isomorphism, of product choices. -/
def evaluationPresheafIso (Q : ChosenProductsWith A) (B : C) :
    P.evaluationPresheaf B ≅ Q.evaluationPresheaf B :=
  NatIso.ofComponents
    (fun X => {
      hom := ↾fun f => P.comparison Q X.unop ≫ f
      inv := ↾fun f => Q.comparison P X.unop ≫ f
      hom_inv_id := by
        ext f
        change ((P.product X.unop).pt ⟶ B) at f
        change Q.comparison P X.unop ≫ (P.comparison Q X.unop ≫ f) = f
        simp [← Category.assoc]
      inv_hom_id := by
        ext f
        change ((Q.product X.unop).pt ⟶ B) at f
        change P.comparison Q X.unop ≫ (Q.comparison P X.unop ≫ f) = f
        simp [← Category.assoc] })
    (by
      intro X Y f
      ext g
      change ((P.product X.unop).pt ⟶ B) at g
      change P.comparison Q Y.unop ≫ (P.productMap f.unop ≫ g) =
        Q.productMap f.unop ≫ (P.comparison Q X.unop ≫ g)
      simpa only [Category.assoc] using
        congrArg (· ≫ g) (P.comparison_naturality Q f.unop).symm)

end ChosenProductsWith

/-- A chosen exponential for a single input/output pair, in parameter-first order. -/
structure ExponentialWitness (A B E : C) where
  /-- The selected product of each parameter object with `A`. -/
  product (X : C) : BinaryFan X A
  /-- The product cones satisfy their universal property. -/
  productIsLimit (X : C) : IsLimit (product X)
  /-- Evaluate the function represented by `E` on an argument in `A`. -/
  evaluation : (product E).pt ⟶ B
  /-- Transpose a map from a parameter/argument product. -/
  transpose {X : C} (f : (product X).pt ⟶ B) : X ⟶ E
  /-- Evaluating a transposed map recovers the original map. -/
  beta {X : C} (f : (product X).pt ⟶ B) :
    BinaryFan.IsLimit.lift (productIsLimit E)
      ((product X).fst ≫ transpose f) (product X).snd ≫ evaluation = f
  /-- Evaluation uniquely determines the transpose. -/
  transpose_unique {X : C} (f : (product X).pt ⟶ B) (g : X ⟶ E)
    (h : BinaryFan.IsLimit.lift (productIsLimit E)
      ((product X).fst ≫ g) (product X).snd ≫ evaluation = f) : g = transpose f

namespace ExponentialWitness

variable {A B E : C} (W : ExponentialWitness A B E)

/-- The chosen products carried by a witness, without its representation data. -/
def products : ChosenProductsWith A := ⟨W.product, W.productIsLimit⟩

/-- Construct the evaluation/transpose presentation directly from native representability.
The selected product cones and their vertices are retained definitionally. -/
def ofRepresentableBy (P : ChosenProductsWith A)
    (R : (P.evaluationPresheaf B).RepresentableBy E) : ExponentialWitness A B E where
  product := P.product
  productIsLimit := P.productIsLimit
  evaluation := R.homEquiv (𝟙 E)
  transpose := R.homEquiv.symm
  beta f := by
    exact (R.homEquiv_comp (R.homEquiv.symm f) (𝟙 E)).symm.trans
      ((congrArg (fun g => R.homEquiv g) (Category.comp_id _)).trans
        (R.homEquiv.apply_symm_apply f))
  transpose_unique f g h := by
    apply R.homEquiv.injective
    exact ((congrArg (fun g => R.homEquiv g) (Category.comp_id g)).symm.trans
      ((R.homEquiv_comp g (𝟙 E)).trans h)).trans
        (R.homEquiv.apply_symm_apply f).symm


@[simp] theorem ofRepresentableBy_product (P : ChosenProductsWith A)
    (R : (P.evaluationPresheaf B).RepresentableBy E) (X : C) :
    (ofRepresentableBy P R).product X = P.product X := rfl

@[simp] theorem ofRepresentableBy_evaluation (P : ChosenProductsWith A)
    (R : (P.evaluationPresheaf B).RepresentableBy E) :
    (ofRepresentableBy P R).evaluation = R.homEquiv (𝟙 E) := rfl

@[simp] theorem ofRepresentableBy_transpose (P : ChosenProductsWith A)
    (R : (P.evaluationPresheaf B).RepresentableBy E) {X : C}
    (f : (P.product X).pt ⟶ B) :
    (ofRepresentableBy P R).transpose f = R.homEquiv.symm f := rfl

/-- Uncurrying through the chosen product and evaluation map. -/
def uncurry {X : C} (g : X ⟶ E) : (W.product X).pt ⟶ B :=
  BinaryFan.IsLimit.lift (W.productIsLimit E)
    ((W.product X).fst ≫ g) (W.product X).snd ≫ W.evaluation

/-- Transposition is a bijection for this pair. -/
def homEquiv {X : C} : ((W.product X).pt ⟶ B) ≃ (X ⟶ E) where
  toFun := W.transpose
  invFun := W.uncurry
  left_inv := W.beta
  right_inv g := (W.transpose_unique (W.uncurry g) g rfl).symm

@[simp] theorem uncurry_transpose {X : C} (f : (W.product X).pt ⟶ B) :
    W.uncurry (W.transpose f) = f := W.beta f

@[simp] theorem transpose_uncurry {X : C} (g : X ⟶ E) :
    W.transpose (W.uncurry g) = g := W.homEquiv.apply_symm_apply g

/-- The map on products induced by a map of parameter objects. -/
def productMap {X Y : C} (f : X ⟶ Y) : (W.product X).pt ⟶ (W.product Y).pt :=
  W.products.productMap f

@[reassoc (attr := simp)] theorem productMap_fst {X Y : C} (f : X ⟶ Y) :
    W.productMap f ≫ (W.product Y).fst = (W.product X).fst ≫ f :=
  BinaryFan.IsLimit.lift_fst _ _ _

@[reassoc (attr := simp)] theorem productMap_snd {X Y : C} (f : X ⟶ Y) :
    W.productMap f ≫ (W.product Y).snd = (W.product X).snd :=
  BinaryFan.IsLimit.lift_snd _ _ _

@[simp] theorem productMap_id (X : C) : W.productMap (𝟙 X) = 𝟙 (W.product X).pt := by
  apply BinaryFan.IsLimit.hom_ext (W.productIsLimit X) <;> simp

@[simp] theorem productMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    W.productMap (f ≫ g) = W.productMap f ≫ W.productMap g := by
  apply BinaryFan.IsLimit.hom_ext (W.productIsLimit Z) <;> simp [Category.assoc]

/-- The presheaf represented by this exponential. -/
def evaluationPresheaf : Cᵒᵖ ⥤ Type v := W.products.evaluationPresheaf B

/-- Uncurrying is natural in the parameter object. -/
theorem uncurry_naturality {X Y : C} (f : X ⟶ Y) (g : Y ⟶ E) :
    W.productMap f ≫ W.uncurry g = W.uncurry (f ≫ g) := by
  dsimp only [uncurry]
  rw [← Category.assoc]
  congr 1
  apply BinaryFan.IsLimit.hom_ext (W.productIsLimit E) <;>
    simp [Category.assoc]

/-- The pair-specific specification supplies an ordinary Mathlib representation. -/
def toRepresentableBy : W.evaluationPresheaf.RepresentableBy E where
  homEquiv := W.homEquiv.symm
  homEquiv_comp f g := (W.uncurry_naturality f g).symm

/-- Currying is natural by the representable-functor API. -/
theorem transpose_naturality {X Y : C} (f : X ⟶ Y) (g : (W.product Y).pt ⟶ B) :
    W.transpose (W.productMap f ≫ g) = f ≫ W.transpose g :=
  (W.toRepresentableBy.comp_homEquiv_symm g f).symm

/-- Evaluation is the universal element of the represented presheaf. -/
@[simp] theorem toRepresentableBy_homEquiv_id :
    W.toRepresentableBy.homEquiv (𝟙 E) = W.evaluation := by
  change W.productMap (𝟙 E) ≫ W.evaluation = W.evaluation
  simp

/-- Evaluation satisfies Mathlib's native universal-element predicate. -/
theorem isRepresentedBy_evaluation : W.evaluationPresheaf.IsRepresentedBy W.evaluation := by
  rw [← W.toRepresentableBy_homEquiv_id]
  exact W.toRepresentableBy.isRepresentedBy

variable {E' : C} (V : ExponentialWitness A B E')

/-- Comparison from the second witness's selected products to the first's. -/
def productComparison (X : C) : (V.product X).pt ⟶ (W.product X).pt :=
  W.products.comparison V.products X

@[reassoc (attr := simp)] theorem productComparison_fst (X : C) :
    W.productComparison V X ≫ (W.product X).fst = (V.product X).fst :=
  W.products.comparison_fst V.products X

@[reassoc (attr := simp)] theorem productComparison_snd (X : C) :
    W.productComparison V X ≫ (W.product X).snd = (V.product X).snd :=
  W.products.comparison_snd V.products X

@[simp] theorem productComparison_comp (X : C) :
    W.productComparison V X ≫ V.productComparison W X = 𝟙 _ := by
  exact (W.products.comparison_comp V.products V.products X).trans
    (V.products.comparison_self X)

/-- Canonical comparison of the selected product vertices. -/
def productIso (X : C) : (W.product X).pt ≅ (V.product X).pt :=
  W.products.productIso V.products X

@[reassoc] theorem productComparison_naturality {X Y : C} (f : X ⟶ Y) :
    V.productMap f ≫ W.productComparison V Y =
      W.productComparison V X ≫ W.productMap f :=
  W.products.comparison_naturality V.products f

/-- Product comparison induces an isomorphism of the represented presheaves. -/
def evaluationPresheafIso : W.evaluationPresheaf ≅ V.evaluationPresheaf :=
  W.products.evaluationPresheafIso V.products B

/-- Exponentials for the same pair are canonically isomorphic, even with different
selected products. The construction reuses uniqueness of native representations. -/
def uniqueUpToIso : E ≅ E' :=
  (W.toRepresentableBy.ofIso (W.evaluationPresheafIso V)).uniqueUpToIso V.toRepresentableBy

/-- The comparison arrow transposes the first evaluation after changing products. -/
theorem uniqueUpToIso_hom :
    (W.uniqueUpToIso V).hom =
      V.transpose (W.productComparison V E ≫ W.evaluation) := by
  change V.transpose (W.productComparison V E ≫ W.uncurry (𝟙 E)) = _
  congr 2
  exact W.toRepresentableBy_homEquiv_id

/-- The inverse comparison changes products in the opposite direction. -/
theorem uniqueUpToIso_inv :
    (W.uniqueUpToIso V).inv =
      W.transpose (V.productComparison W E' ≫ V.evaluation) := by
  change W.transpose (V.productComparison W E' ≫ V.uncurry (𝟙 E')) = _
  congr 2
  exact V.toRepresentableBy_homEquiv_id

/-- Evaluation is preserved by the forward exponential comparison. -/
@[simp] theorem uncurry_uniqueUpToIso_hom :
    V.uncurry (W.uniqueUpToIso V).hom =
      W.productComparison V E ≫ W.evaluation := by
  rw [W.uniqueUpToIso_hom V, V.uncurry_transpose]

/-- Evaluation is preserved by the inverse exponential comparison. -/
@[simp] theorem uncurry_uniqueUpToIso_inv :
    W.uncurry (W.uniqueUpToIso V).inv =
      V.productComparison W E' ≫ V.evaluation := by
  rw [W.uniqueUpToIso_inv V, W.uncurry_transpose]

/-- Uncurrying commutes with the forward comparison, including the change of products. -/
theorem uncurry_comp_uniqueUpToIso_hom {X : C} (g : X ⟶ E) :
    V.uncurry (g ≫ (W.uniqueUpToIso V).hom) =
      W.productComparison V X ≫ W.uncurry g := by
  rw [← V.uncurry_naturality, W.uncurry_uniqueUpToIso_hom V,
    ← Category.assoc, W.productComparison_naturality V, Category.assoc]
  rfl

/-- Uncurrying commutes with the inverse comparison. -/
theorem uncurry_comp_uniqueUpToIso_inv {X : C} (g : X ⟶ E') :
    W.uncurry (g ≫ (W.uniqueUpToIso V).inv) =
      V.productComparison W X ≫ V.uncurry g := by
  rw [← W.uncurry_naturality, W.uncurry_uniqueUpToIso_inv V,
    ← Category.assoc, V.productComparison_naturality W, Category.assoc]
  rfl

/-- Transposition commutes with the forward exponential comparison. -/
theorem transpose_comp_uniqueUpToIso_hom {X : C} (f : (W.product X).pt ⟶ B) :
    W.transpose f ≫ (W.uniqueUpToIso V).hom =
      V.transpose (W.productComparison V X ≫ f) := by
  apply V.homEquiv.symm.injective
  change V.uncurry (W.transpose f ≫ (W.uniqueUpToIso V).hom) =
    V.uncurry (V.transpose (W.productComparison V X ≫ f))
  rw [W.uncurry_comp_uniqueUpToIso_hom V, W.uncurry_transpose, V.uncurry_transpose]

/-- Transposition commutes with the inverse exponential comparison. -/
theorem transpose_comp_uniqueUpToIso_inv {X : C} (f : (V.product X).pt ⟶ B) :
    V.transpose f ≫ (W.uniqueUpToIso V).inv =
      W.transpose (V.productComparison W X ≫ f) := by
  apply W.homEquiv.symm.injective
  change W.uncurry (V.transpose f ≫ (W.uniqueUpToIso V).inv) =
    W.uncurry (W.transpose (V.productComparison W X ≫ f))
  rw [W.uncurry_comp_uniqueUpToIso_inv V, V.uncurry_transpose, W.uncurry_transpose]

end ExponentialWitness
end CategoryTheory.Limits
