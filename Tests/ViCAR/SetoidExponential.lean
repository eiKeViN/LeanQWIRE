/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.ViCAR.Setoids
public import ViCAR.Models.Setoids.Exponential

/-!
# Setoid exponential semantics through the native universal property

Parity maps distinguish representative functions from their quotient semantics.
The tests use the general exponential interface and its public compatibility
lemmas to compute evaluation, currying and uncurrying on quotient types.
-/

@[expose] public section

namespace Tests.ViCAR.SetoidExponential

open CategoryTheory CategoryTheory.Limits _root_.ViCAR.Setoids _root_.ViCAR.Tests.Setoids

/-- Addition is compatible with parity in both product coordinates. -/
def parityAdd : Map (prod parity parity) parity where
  toFun p := p.1 + p.2
  respects := by
    intro p q h
    change (p.1 + p.2) % 2 = (q.1 + q.2) % 2
    simp only [Nat.add_mod, Nat.mod_mod]
    rw [h.1, h.2]

/-- A different representative of the same quotient function. -/
def parityAddTwo : Map (prod parity parity) parity := Map.comp parityAdd shiftTwo

theorem additions_agree : map parityAdd = map parityAddTwo := by
  apply (map_eq_iff _ _).2
  intro p
  change (p.1 + p.2) % 2 = (p.1 + p.2 + 2) % 2
  simp

/-- Descent identifies equivalent transposes, even though their representatives differ. -/
example : curryHom (map parityAdd) = curryHom (map parityAddTwo) :=
  congrArg curryHom additions_agree

example : curry parityAdd ≠ curry parityAddTwo := by
  intro h
  have bad : (0 : Nat) = 2 :=
    congrArg (fun f : Map parity (exponential parity parity) =>
      Setoid.Hom.toFun (Map.toFun f (0 : Nat)) (0 : Nat)) h
  contradiction

/-- The selected native witness has exactly the raw function carrier. -/
example : (object (exponential parity parity)).obj.Carrier = Map parity parity := rfl

example (A B : _root_.ViCAR.Setoids.Cat) :
    (exponentialWitness A B).evaluationPresheaf.IsRepresentedBy
      (exponentialWitness A B).evaluation :=
  (exponentialWitness A B).isRepresentedBy_evaluation

example {X A B : _root_.ViCAR.Setoids.Cat}
    (f : object (prod X.obj A.obj) ⟶ B) :
    (exponentialWitness A B).uncurry ((exponentialWitness A B).transpose f) = f :=
  (exponentialWitness A B).uncurry_transpose f

example {X A B : _root_.ViCAR.Setoids.Cat}
    (g : X ⟶ object (exponential A.obj B.obj)) :
    (exponentialWitness A B).transpose ((exponentialWitness A B).uncurry g) = g := by
  simp

/-- Ordinary rewriting exposes quotient currying through the general witness. -/
example {X A B : _root_.ViCAR.Setoids.Cat}
    (f : object (prod X.obj A.obj) ⟶ B)
    (x : quotientType X.obj) (a : quotientType A.obj) :
    quotientExponentialEquiv A.obj B.obj
        (quotientFunctor.map ((exponentialWitness A B).transpose f) x) a =
      quotientFunctor.map f ((quotientProdEquiv X.obj A.obj).symm (x, a)) := by
  simp only [exponentialWitness_transpose, quotient_curryHom_apply]
  rfl

/-- Parity addition computes after descending both the parameter and argument. -/
example :
    quotientExponentialEquiv parity parity
        (quotientFunctor.map
          ((exponentialWitness (object parity) (object parity)).transpose (map parityAdd))
          (Quotient.mk parity.setoid (2 : Nat)))
        (Quotient.mk parity.setoid (3 : Nat)) =
      Quotient.mk parity.setoid (1 : Nat) := by
  exact (quotient_transpose_apply (A := object parity) (B := object parity)
    (X := object parity) (map parityAdd)
    (Quotient.mk parity.setoid (2 : Nat)) (Quotient.mk parity.setoid (3 : Nat))).trans
      (Quotient.sound (show 5 % 2 = 1 % 2 from rfl))

/-- Evaluation and uncurrying use the same public product/function comparisons. -/
example {X A B : _root_.ViCAR.Setoids.Cat}
    (g : X ⟶ object (exponential A.obj B.obj))
    (x : quotientType X.obj) (a : quotientType A.obj) :
    quotientFunctor.map (X := (productFan X A).pt) (Y := B)
        ((exponentialWitness A B).uncurry g)
        ((quotientProdEquiv X.obj A.obj).symm (x, a)) =
      quotientExponentialEquiv A.obj B.obj (quotientFunctor.map g x) a := by
  simp only [quotient_uncurry_apply, Equiv.apply_symm_apply]
  rfl

example (A B : _root_.ViCAR.Setoids.Cat)
    (f : quotientType (exponential A.obj B.obj)) (a : quotientType A.obj) :
    quotientFunctor.map (exponentialWitness A B).evaluation
        ((quotientProdEquiv (exponential A.obj B.obj) A.obj).symm (f, a)) =
      quotientExponentialEquiv A.obj B.obj f a := by
  simp only [quotient_evaluation, Equiv.apply_symm_apply]
  rfl

/-- Normalized raw evaluation is itself a simplification rule. -/
example (A B : Obj)
    (f : quotientType (exponential A B)) (a : quotientType A) :
    (eval A B).quotientMap ((quotientProdEquiv (exponential A B) A).symm (f, a)) =
      quotientExponentialEquiv A B f a := by
  simp only [quotient_eval, Equiv.apply_symm_apply]

/-- Parameter-map simplification uses the normalized, explicit product endpoints. -/
example {X Y A B : _root_.ViCAR.Setoids.Cat} (f : X ⟶ Y)
    (x : quotientType X.obj) (a : quotientType A.obj) :
    quotientProdEquiv Y.obj A.obj
        (quotientFunctor.map (X := (productFan X A).pt) (Y := (productFan Y A).pt)
          ((exponentialWitness A B).productMap f)
          ((quotientProdEquiv X.obj A.obj).symm (x, a))) =
      (quotientFunctor.map f x, a) := by
  simp only [quotient_productMap, Equiv.apply_symm_apply]
  rfl

/-- Native parameter naturality remains compatible with quotient currying. -/
example {X Y A B : _root_.ViCAR.Setoids.Cat} (f : X ⟶ Y)
    (g : object (prod Y.obj A.obj) ⟶ B)
    (x : quotientType X.obj) (a : quotientType A.obj) :
    quotientExponentialEquiv A.obj B.obj
        (quotientFunctor.map ((exponentialWitness A B).transpose
          ((exponentialWitness A B).productMap f ≫ g)) x) a =
      quotientFunctor.map g
        ((quotientProdEquiv Y.obj A.obj).symm (quotientFunctor.map f x, a)) := by
  have h := (exponentialWitness A B).transpose_naturality f g
  calc
    _ = quotientExponentialEquiv A.obj B.obj
        (quotientFunctor.map (f ≫ (exponentialWitness A B).transpose g) x) a :=
      congrArg (fun k => quotientExponentialEquiv A.obj B.obj
        (quotientFunctor.map k x) a) h
    _ = _ := by
      rw [Functor.map_comp]
      change quotientExponentialEquiv A.obj B.obj
        (quotientFunctor.map ((exponentialWitness A B).transpose g)
          (quotientFunctor.map f x)) a = _
      exact quotient_transpose_apply g (quotientFunctor.map f x) a

end Tests.ViCAR.SetoidExponential
