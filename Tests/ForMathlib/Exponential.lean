/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Limits.Shapes.Exponential
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Data.Fintype.EquivFin

/-!
# Exponentials in the category of infinite types

All maps between infinite types are allowed. The category has no terminal
object, but has the chosen products and pair-specific exponentials used here.
This exercises the interface below global cartesian closed structure.
-/

@[expose] public section
noncomputable section

namespace Tests.ForMathlib.Exponentials

open CategoryTheory CategoryTheory.Limits

abbrev InfiniteTypes := ObjectProperty.FullSubcategory (fun X : Type => Infinite X)

abbrev naturals : InfiniteTypes := ⟨Nat, inferInstance⟩

def product (X Y : InfiniteTypes) : InfiniteTypes :=
  ⟨X.obj × Y.obj, by let _ := X.property; let _ := Y.property; infer_instance⟩

def productFan (X Y : InfiniteTypes) : BinaryFan X Y :=
  BinaryFan.mk (P := product X Y)
    (ObjectProperty.homMk (↾Prod.fst)) (ObjectProperty.homMk (↾Prod.snd))

def productIsLimit (X Y : InfiniteTypes) : IsLimit (productFan X Y) :=
  BinaryFan.isLimitMk
    (fun s => ObjectProperty.homMk (↾fun x => (s.fst.hom x, s.snd.hom x)))
    (by intros; ext x; rfl) (by intros; ext x; rfl)
    (by
      intro s m h₁ h₂
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact Prod.ext
        (congrArg (fun f : s.pt ⟶ X => f.hom x) h₁)
        (congrArg (fun f : s.pt ⟶ Y => f.hom x) h₂))

def functionObject (A B : InfiniteTypes) : InfiniteTypes :=
  ⟨A.obj → B.obj, by
    let _ := A.property
    let _ := B.property
    apply Infinite.of_injective (fun b : B.obj => fun _ : A.obj => b)
    intro b c h
    exact congrFun h (Classical.choice (inferInstance : Nonempty A.obj))⟩

def exponential (A B : InfiniteTypes) : ExponentialWitness A B (functionObject A B) where
  product X := productFan X A
  productIsLimit X := productIsLimit X A
  evaluation := ObjectProperty.homMk (↾fun p => p.1 p.2)
  transpose f := ObjectProperty.homMk (↾fun x a => f.hom (x, a))
  beta f := by ext x; rfl
  transpose_unique := by
    intro X f g h
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    funext a
    exact congrArg (fun k : (product X A) ⟶ B => k.hom (x, a)) h

/-- The category genuinely has no terminal object, rather than merely omitting an instance. -/
theorem no_terminal (T : InfiniteTypes) : ¬ Nonempty (IsTerminal T) := by
  rintro ⟨h⟩
  let _ := T.property
  obtain ⟨a, b, hab⟩ := exists_pair_ne T.obj
  have heq : (ObjectProperty.homMk (↾fun _ : Nat => a) : naturals ⟶ T) =
      ObjectProperty.homMk (↾fun _ : Nat => b) := h.hom_ext _ _
  exact hab (congrArg (fun f : naturals ⟶ T => f.hom 0) heq)

example (A B : InfiniteTypes) :
    (exponential A B).evaluationPresheaf.RepresentableBy (functionObject A B) :=
  (exponential A B).toRepresentableBy

example : ((exponential naturals naturals).transpose (X := naturals)
    (ObjectProperty.homMk (↾fun p : Nat × Nat => 10 * p.1 + p.2))).hom 3 4 = 34 := rfl

example {X Y A B : InfiniteTypes} (f : X ⟶ Y) (g : (product Y A) ⟶ B) :
    (exponential A B).transpose ((exponential A B).productMap f ≫ g) =
      f ≫ (exponential A B).transpose g :=
  (exponential A B).transpose_naturality f g

/-- Uncurrying detects equality using public cancellation simp lemmas. -/
example {X A B : InfiniteTypes} (g h : X ⟶ functionObject A B)
    (heq : (exponential A B).uncurry g = (exponential A B).uncurry h) : g = h := by
  simpa using congrArg (exponential A B).transpose heq

/-- The opposite cancellation direction supports equality of product-domain maps. -/
example {X A B E : InfiniteTypes} (W : ExponentialWitness A B E)
    (g h : (W.product X).pt ⟶ B) (heq : W.transpose g = W.transpose h) : g = h := by
  simpa using congrArg W.uncurry heq

/-- A second product choice stores the argument before the parameter. -/
def reversedProductFan (X A : InfiniteTypes) : BinaryFan X A :=
  BinaryFan.mk (P := product A X)
    (ObjectProperty.homMk (↾Prod.snd)) (ObjectProperty.homMk (↾Prod.fst))

def reversedProductIsLimit (X A : InfiniteTypes) : IsLimit (reversedProductFan X A) :=
  BinaryFan.isLimitMk
    (fun s => ObjectProperty.homMk (↾fun x => (s.snd.hom x, s.fst.hom x)))
    (by intros; ext x; rfl) (by intros; ext x; rfl)
    (by
      intro s m h₁ h₂
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact Prod.ext
        (congrArg (fun f : s.pt ⟶ A => f.hom x) h₂)
        (congrArg (fun f : s.pt ⟶ X => f.hom x) h₁))

/-- Products and their presheaf are available before an exponential witness is supplied. -/
def reversedProducts (A : InfiniteTypes) : ChosenProductsWith A :=
  ⟨fun X => reversedProductFan X A, fun X => reversedProductIsLimit X A⟩

/-- A different representing object also changes the carrier, by an explicit wrapper. -/
def repackedFunctionObject (A B : InfiniteTypes) : InfiniteTypes :=
  ⟨ULift (A.obj → B.obj), by
    have : Infinite (A.obj → B.obj) := (functionObject A B).property
    infer_instance⟩

/-- This native representation is constructed without any complete exponential witness. -/
def reversedRepresentation (A B : InfiniteTypes) :
    ((reversedProducts A).evaluationPresheaf B).RepresentableBy
      (repackedFunctionObject A B) where
  homEquiv {X} := {
    toFun := fun g => ObjectProperty.homMk (↾fun p => (g.hom p.2).down p.1)
    invFun := fun f => ObjectProperty.homMk (↾fun x => ULift.up (fun a => f.hom (a, x)))
    left_inv := by intro g; ext x; rfl
    right_inv := by
      intro f
      change (ObjectProperty.homMk (↾fun p => f.hom (p.1, p.2)) : product A X ⟶ B) = f
      ext x
      rfl }
  homEquiv_comp {X X'} f g := by
    change (ObjectProperty.homMk (↾fun p => (g.hom (f.hom p.2)).down p.1) :
      product A X ⟶ B) = _
    ext x
    rfl

def repackedExponential (A B : InfiniteTypes) :
    ExponentialWitness A B (repackedFunctionObject A B) :=
  ExponentialWitness.ofRepresentableBy (reversedProducts A) (reversedRepresentation A B)

/-- The reverse constructor preserves the supplied product carrier definitionally. -/
example (X A B : InfiniteTypes) :
    ((repackedExponential A B).product X).pt = product A X := rfl

example (A B : InfiniteTypes) :
    (repackedExponential A B).evaluationPresheaf.IsRepresentedBy
      (repackedExponential A B).evaluation :=
  (repackedExponential A B).isRepresentedBy_evaluation

/-- The universal element is evaluation, through the ordinary native interface. -/
example (A B : InfiniteTypes) :
    (exponential A B).toRepresentableBy.homEquiv (𝟙 _) =
      (exponential A B).evaluation :=
  (exponential A B).toRepresentableBy_homEquiv_id

example (X A B : InfiniteTypes) (a : A.obj) (x : X.obj) :
    ((exponential A B).productComparison (repackedExponential A B) X).hom (a, x) =
      (x, a) := rfl

/-- Native uniqueness gives the expected carrier map across both choices. -/
example (A B : InfiniteTypes) (f : A.obj → B.obj) :
    ((exponential A B).uniqueUpToIso (repackedExponential A B)).hom.hom f =
      ULift.up f := by
  rw [(exponential A B).uniqueUpToIso_hom]
  rfl

example (A B : InfiniteTypes) (f : A.obj → B.obj) :
    ((exponential A B).uniqueUpToIso (repackedExponential A B)).inv.hom (ULift.up f) =
      f := by
  rw [(exponential A B).uniqueUpToIso_inv]
  rfl

/-- Consumers compare transposes without unfolding the changed product implementation. -/
example {X A B : InfiniteTypes} (f : product X A ⟶ B) :
    (exponential A B).transpose f ≫
        ((exponential A B).uniqueUpToIso (repackedExponential A B)).hom =
      (repackedExponential A B).transpose
        ((exponential A B).productComparison (repackedExponential A B) X ≫ f) :=
  (exponential A B).transpose_comp_uniqueUpToIso_hom (repackedExponential A B) f

example {X A B : InfiniteTypes} (f : product A X ⟶ B) :
    (repackedExponential A B).transpose f ≫
        ((exponential A B).uniqueUpToIso (repackedExponential A B)).inv =
      (exponential A B).transpose
        ((repackedExponential A B).productComparison (exponential A B) X ≫ f) :=
  (exponential A B).transpose_comp_uniqueUpToIso_inv (repackedExponential A B) f

example {X A B : InfiniteTypes} (g : X ⟶ functionObject A B) :
    (repackedExponential A B).uncurry
        (g ≫ ((exponential A B).uniqueUpToIso (repackedExponential A B)).hom) =
      (exponential A B).productComparison (repackedExponential A B) X ≫
        (exponential A B).uncurry g :=
  (exponential A B).uncurry_comp_uniqueUpToIso_hom (repackedExponential A B) g

example {X A B : InfiniteTypes} (g : X ⟶ repackedFunctionObject A B) :
    (exponential A B).uncurry
        (g ≫ ((exponential A B).uniqueUpToIso (repackedExponential A B)).inv) =
      (repackedExponential A B).productComparison (exponential A B) X ≫
        (repackedExponential A B).uncurry g :=
  (exponential A B).uncurry_comp_uniqueUpToIso_inv (repackedExponential A B) g

end Tests.ForMathlib.Exponentials
