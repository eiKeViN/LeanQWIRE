/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Limits.Shapes.Exponential
public import ViCAR.Models.Setoids.Quotient

/-!
# Native exponentials on the chosen setoid function objects

Currying descends through semantic equality of maps. The resulting pair-specific
`ExponentialWitness` retains the raw exponential carrier and the selected product
cones. Its evaluation, transpose and uncurry operations agree with ordinary
functions under the existing quotient comparison equivalences.
-/

@[expose] public section

universe u

namespace ViCAR.Setoids

open CategoryTheory CategoryTheory.Limits

/-- Currying a quotient arrow is independent of its representative map. -/
def curryHom {X A B : Cat.{u}} (f : object (prod X.obj A.obj) ⟶ B) :
    X ⟶ object (exponential A.obj B.obj) :=
  Quotient.liftOn f (fun f => map (curry f))
    (by intro f g h; apply Quotient.sound; exact fun x a => h (x, a))

@[simp] theorem curryHom_map {X A B : Obj.{u}} (f : Map (prod X A) B) :
    curryHom (map f) = map (curry f) := rfl

/-- The representative function object satisfies the native exponential universal property. -/
def exponentialWitness (A B : Cat.{u}) :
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

@[simp] theorem exponentialWitness_product (A B X : Cat.{u}) :
    (exponentialWitness A B).product X = productFan X A := rfl

@[simp] theorem exponentialWitness_evaluation (A B : Cat.{u}) :
    (exponentialWitness A B).evaluation = map (eval A.obj B.obj) := rfl

@[simp] theorem exponentialWitness_transpose {X A B : Cat.{u}}
    (f : object (prod X.obj A.obj) ⟶ B) :
    (exponentialWitness A B).transpose f = curryHom f := rfl

/-- The descended curry operation satisfies beta for maps out of the explicit product. -/
@[simp] theorem uncurry_curryHom {X A B : Cat.{u}}
    (f : object (prod X.obj A.obj) ⟶ B) :
    (exponentialWitness A B).uncurry (curryHom f) = f :=
  (exponentialWitness A B).uncurry_transpose f

/-- The descended curry operation satisfies eta on the retained function object. -/
@[simp] theorem curryHom_uncurry {X A B : Cat.{u}}
    (g : X ⟶ object (exponential A.obj B.obj)) :
    curryHom ((exponentialWitness A B).uncurry g) = g :=
  (exponentialWitness A B).transpose_uncurry g

/-- Raw evaluation becomes evaluation of quotient functions after the product comparison. -/
@[simp] theorem quotient_eval (A B : Obj.{u})
    (p : quotientType (prod (exponential A B) A)) :
    (eval A B).quotientMap p =
      quotientExponentialEquiv A B
        ((quotientProdEquiv (exponential A B) A p).1)
        ((quotientProdEquiv (exponential A B) A p).2) := by
  induction p using Quotient.inductionOn
  rfl

/-- The native witness's evaluation has the same quotient interpretation. -/
theorem quotient_evaluation (A B : Cat.{u})
    (p : quotientType (prod (exponential A.obj B.obj) A.obj)) :
    quotientFunctor.map (exponentialWitness A B).evaluation p =
      quotientExponentialEquiv A.obj B.obj
        ((quotientProdEquiv (exponential A.obj B.obj) A.obj p).1)
        ((quotientProdEquiv (exponential A.obj B.obj) A.obj p).2) :=
  quotient_eval A.obj B.obj p

/-- Currying is ordinary currying after both existing quotient comparisons. -/
@[simp] theorem quotient_curryHom_apply {X A B : Cat.{u}}
    (f : object (prod X.obj A.obj) ⟶ B)
    (x : quotientType X.obj) (a : quotientType A.obj) :
    quotientExponentialEquiv A.obj B.obj (quotientFunctor.map (curryHom f) x) a =
      quotientFunctor.map f ((quotientProdEquiv X.obj A.obj).symm (x, a)) := by
  induction f using Quotient.inductionOn
  induction x using Quotient.inductionOn
  induction a using Quotient.inductionOn
  rfl

/-- The same compatibility is exposed directly at the general witness interface. -/
theorem quotient_transpose_apply {X A B : Cat.{u}}
    (f : object (prod X.obj A.obj) ⟶ B)
    (x : quotientType X.obj) (a : quotientType A.obj) :
    quotientExponentialEquiv A.obj B.obj
        (quotientFunctor.map ((exponentialWitness A B).transpose f) x) a =
      quotientFunctor.map f ((quotientProdEquiv X.obj A.obj).symm (x, a)) :=
  quotient_curryHom_apply f x a

/-- Uncurrying agrees with evaluation of the corresponding quotient functions. -/
@[simp] theorem quotient_uncurry_apply {X A B : Cat.{u}}
    (g : X ⟶ object (exponential A.obj B.obj))
    (p : quotientType (prod X.obj A.obj)) :
    quotientFunctor.map (X := (productFan X A).pt) (Y := B)
        ((exponentialWitness A B).uncurry g) p =
      quotientExponentialEquiv A.obj B.obj
        (quotientFunctor.map g ((quotientProdEquiv X.obj A.obj p).1))
        ((quotientProdEquiv X.obj A.obj p).2) := by
  induction g using Quotient.inductionOn
  induction p using Quotient.inductionOn
  rfl

/-- The witness's parameter action preserves the product comparison. -/
@[simp] theorem quotient_productMap {X Y A B : Cat.{u}} (f : X ⟶ Y)
    (p : quotientType (prod X.obj A.obj)) :
    quotientProdEquiv Y.obj A.obj
        (quotientFunctor.map (X := (productFan X A).pt)
          (Y := (productFan Y A).pt) ((exponentialWitness A B).productMap f) p) =
      (quotientFunctor.map f ((quotientProdEquiv X.obj A.obj p).1),
        (quotientProdEquiv X.obj A.obj p).2) := by
  induction f using Quotient.inductionOn
  induction p using Quotient.inductionOn
  rfl

end ViCAR.Setoids
