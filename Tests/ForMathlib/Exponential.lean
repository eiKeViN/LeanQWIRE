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

end Tests.ForMathlib.Exponentials
