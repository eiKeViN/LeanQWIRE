/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR

/-!
# Live Infoview examples

Place the cursor on a `skip` inside `with_vicar_diagrams` to inspect the actual
goal. The first example has two cursor positions with different diagram shapes.
-/

public section

-- No-op tactics are intentional cursor positions for inspecting live goal states.
set_option linter.unusedTactic false

namespace Tests.ViCAR.DisplayExamples

open CategoryTheory
open scoped MonoidalCategory

section Native

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Cursor movement across a rewrite refreshes both equation sides. -/
example {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    (𝟙 A ≫ f) ≫ (g ≫ 𝟙 D) = f ≫ g := by
  with_vicar_diagrams =>
    skip -- display-native-before
    rw [Category.id_comp]
    skip -- display-native-after
    simp

end Native

/-- The native Types consumer has real product boundaries and a visible crossing. -/
example :
    (β_ ℕ Bool).hom ≫ (β_ Bool ℕ).hom = 𝟙 (ℕ ⊗ Bool) := by
  with_vicar_diagrams =>
    skip -- display-types
    simp

open ViCAR.ZXModel VyZX

/-- Unequal concrete blocks distinguish forward crossing from its inverse. -/
example : ZX.Exact ((ZX.wires 3).compose (ZX.blockSwap 1 2)) (ZX.blockSwap 1 2) := by
  with_vicar_diagrams using monoidal .exact =>
    skip -- display-zx
    exact ZX.wires_compose _

/-- A symbolic register is a labelled bundle; the zero register has no ports. -/
example (n : Nat) :
    ZX.Exact ((ZX.associator 0 n 2).compose (ZX.invassociator 0 n 2))
      (ZX.wires ((0 + n) + 2)) := by
  with_vicar_diagrams using monoidal .exact =>
    skip -- display-zx-symbolic
    vicar_monoidal using monoidal .exact

/-- Zero-wire scalars still have a visible box despite their empty boundaries. -/
example : ZX.Exact (ZX.zSpider 0 0 0) (ZX.zSpider 0 0 0) := by
  with_vicar_diagrams using monoidal .exact =>
    skip -- display-zx-zero
    exact ZX.Exact.refl _

/-- The display follows a raw Exact goal into its selected native quotient. -/
example (f : ZX 3 3) : ZX.Exact f.adjoint.adjoint f := by
  with_vicar_diagrams using monoidal .exact =>
    skip -- display-zx-before-normalize
    vicar_monoidal_nf using monoidal .exact
    skip -- display-zx-after-normalize
    simp

end Tests.ViCAR.DisplayExamples
