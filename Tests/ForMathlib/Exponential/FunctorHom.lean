/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Functor internal hom is not the pointwise function space

On the walking arrow `0 → 1`, let `F = (∅ → 1)` and `G = (∅ → Bool)`.
The native internal hom `F.functorHom G` has two distinct values at `0`, although
the pointwise function space `F.obj 0 → G.obj 0` has exactly one value.
-/

@[expose] public section

namespace Tests.ForMathlib.Exponential.FunctorHom

open CategoryTheory CategoryTheory.Functor

/-- The empty-to-unit diagram on the native ordered walking arrow. -/
def F : Fin 2 ⥤ Type :=
  ComposableArrows.mk₁ (↾fun x : PEmpty => x.elim : PEmpty ⟶ PUnit)

/-- The empty-to-Boolean diagram on the same arrow. -/
def G : Fin 2 ⥤ Type :=
  ComposableArrows.mk₁ (↾fun x : PEmpty => x.elim : PEmpty ⟶ Bool)

/-- Each Boolean gives a natural transformation, determined at the target of the arrow. -/
def booleanTransformation (b : Bool) : F ⟶ G :=
  ComposableArrows.homMk₁
    (↾fun x : PEmpty => x.elim) (↾fun _ : PUnit => b)
    (by ext x; exact x.elim)

/-- The native `HomObj` constructor includes natural transformations in the actual internal hom. -/
def internalValue (b : Bool) : (F.functorHom G).obj (0 : Fin 2) :=
  HomObj.ofNatTrans (booleanTransformation b)

/-- Evaluation at the target of the walking arrow distinguishes all these values. -/
theorem internalValue_injective : Function.Injective internalValue := by
  intro b c h
  have h₁ := HomObj.congr_app h (1 : Fin 2)
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact congrArg (fun k : F.obj (1 : Fin 2) ⟶ G.obj (1 : Fin 2) => k PUnit.unit) h₁

theorem internalHom_zero_not_subsingleton : ¬ Subsingleton ((F.functorHom G).obj (0 : Fin 2)) := by
  intro h
  exact Bool.false_ne_true (internalValue_injective (h.elim _ _))

/-- The corresponding pointwise function space has exactly one value. -/
abbrev pointwiseZeroUnique : Unique (F.obj (0 : Fin 2) → G.obj (0 : Fin 2)) :=
  inferInstanceAs (Unique (PEmpty → PEmpty))

/-- In particular, even an arbitrary equivalence with the pointwise function space is impossible. -/
theorem no_pointwise_equiv :
    ¬ Nonempty ((F.functorHom G).obj (0 : Fin 2) ≃
      (F.obj (0 : Fin 2) → G.obj (0 : Fin 2))) := by
  rintro ⟨e⟩
  let := pointwiseZeroUnique
  exact internalHom_zero_not_subsingleton (e.injective.subsingleton)

end Tests.ForMathlib.Exponential.FunctorHom
