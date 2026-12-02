/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX.MonoidalInterpretation

/-!
# Native consumers of the strong braided matrix interpretation

These consumers use the ordinary Mathlib monoidal-functor interface on actual ZX
representatives. The nullary scalar check ensures the zero-wire tensor unit does
not erase amplitudes.
-/

@[expose] public section

noncomputable section

namespace Tests.ViCAR.ZXInterpretation

open _root_.ViCAR _root_.ViCAR.ZXModel CategoryTheory VyZX
open MonoidalCategory

local instance : MonoidalCategory ExactCategory := monoidalCategory .exact
local instance : MonoidalCategory (Mat ℂ) := Mat.kroneckerMonoidal
local instance : SymmetricCategory ExactCategory := symmetricCategory .exact
local instance : SymmetricCategory (Mat ℂ) := Mat.kroneckerSymmetric
local instance : toMat.Braided := toMatBraided

/-- The native tensorator naturality theorem accepts arbitrary rectangular diagrams. -/
theorem tensorator_naturality {n m p q : Nat} (d : ZX n m) (e : ZX p q) :
    (toMat.map ((data .exact).quotientMap d) ⊗ₘ
        toMat.map ((data .exact).quotientMap e)) ≫
      Functor.LaxMonoidal.μ toMat (⟨m⟩ : ExactCategory) ⟨q⟩ =
    Functor.LaxMonoidal.μ toMat (⟨n⟩ : ExactCategory) ⟨p⟩ ≫
      toMat.map ((data .exact).quotientMap (d.stack e)) := by
  exact Functor.LaxMonoidal.μ_natural toMat
      ((data .exact).quotientMap d) ((data .exact).quotientMap e)

/-- Braiding is interpreted using the same native tensorator and its inverse. -/
theorem braiding_interpreted (n m : Nat) :
    toMat.map ((data .exact).quotientMap (ZX.blockSwap n m)) =
      Functor.OplaxMonoidal.δ toMat (⟨n⟩ : ExactCategory) ⟨m⟩ ≫
        (β_ (toMat.obj (⟨n⟩ : ExactCategory)) (toMat.obj ⟨m⟩)).hom ≫
          Functor.LaxMonoidal.μ toMat (⟨m⟩ : ExactCategory) ⟨n⟩ := by
  exact Functor.map_braiding toMat (⟨n⟩ : ExactCategory) ⟨m⟩

/-- Native associativity compatibility preserves the explicit wire-boundary cast. -/
theorem associator_interpreted (n m k : Nat) :
    Functor.LaxMonoidal.μ toMat (⟨n⟩ : ExactCategory) ⟨m⟩ ▷ toMat.obj ⟨k⟩ ≫
        Functor.LaxMonoidal.μ toMat ((⟨n⟩ : ExactCategory) ⊗ ⟨m⟩) ⟨k⟩ ≫
          toMat.map ((data .exact).quotientMap (ZX.associator n m k)) =
      (α_ (toMat.obj (⟨n⟩ : ExactCategory)) (toMat.obj ⟨m⟩) (toMat.obj ⟨k⟩)).hom ≫
        toMat.obj (⟨n⟩ : ExactCategory) ◁ Functor.LaxMonoidal.μ toMat ⟨m⟩ ⟨k⟩ ≫
          Functor.LaxMonoidal.μ toMat ⟨n⟩ ((⟨m⟩ : ExactCategory) ⊗ ⟨k⟩) := by
  exact Functor.LaxMonoidal.associativity toMat (⟨n⟩ : ExactCategory) ⟨m⟩ ⟨k⟩

/-- Consumers can use an actual inverse tensorator, rather than only a lax comparison map. -/
example (n m : Nat) :
    IsIso (Functor.LaxMonoidal.μ toMat (⟨n⟩ : ExactCategory) ⟨m⟩) := inferInstance

/-- The left unitor keeps the actual zero-add boundary transport. -/
theorem left_unitor_interpreted (n : Nat) :
    toMat.map ((data .exact).quotientMap (wireTransport (Nat.zero_add n))) =
      Functor.OplaxMonoidal.δ toMat (𝟙_ ExactCategory) (⟨n⟩ : ExactCategory) ≫
        Functor.OplaxMonoidal.η toMat ▷ toMat.obj (⟨n⟩ : ExactCategory) ≫
          (λ_ (toMat.obj (⟨n⟩ : ExactCategory))).hom := by
  exact Functor.Monoidal.map_leftUnitor toMat (⟨n⟩ : ExactCategory)

/-- The right unitor keeps the actual add-zero boundary transport. -/
theorem right_unitor_interpreted (n : Nat) :
    toMat.map ((data .exact).quotientMap (wireTransport (Nat.add_zero n))) =
      Functor.OplaxMonoidal.δ toMat (⟨n⟩ : ExactCategory) (𝟙_ ExactCategory) ≫
        toMat.obj (⟨n⟩ : ExactCategory) ◁ Functor.OplaxMonoidal.η toMat ≫
          (ρ_ (toMat.obj (⟨n⟩ : ExactCategory))).hom := by
  exact Functor.Monoidal.map_rightUnitor toMat (⟨n⟩ : ExactCategory)

/-- Tensorator naturality includes a state/effect pair, with empty and unequal boundaries. -/
example := tensorator_naturality ZX.cup ZX.cap

/-- The unique zero-wire assignment still records the exact nullary amplitude two. -/
theorem zero_wire_scalar_two :
    (toMat.map ((data .exact).quotientMap (ZX.zSpider 0 0 0)))
      (fun _ => false) (fun _ => false) = 2 := by
  change matrixMap (ZX.zSpider 0 0 0) _ _ = 2
  norm_num [matrixMap_apply, ZX.denote_zSpider, zSpiderMatrix_zero_zero]

/-- The monoidal interpretation cannot identify amplitude two with the unit scalar. -/
theorem zero_wire_scalar_not_unit :
    toMat.map ((data .exact).quotientMap (ZX.zSpider 0 0 0)) ≠
      toMat.map ((data .exact).quotientMap ZX.empty) := by
  intro h
  have he := congrArg (fun A => A (fun _ => false) (fun _ => false)) h
  rw [zero_wire_scalar_two] at he
  change (2 : ℂ) = matrixMap ZX.empty _ _ at he
  norm_num [matrixMap_apply, ZX.denote_empty, Matrix.one_apply] at he

end Tests.ViCAR.ZXInterpretation
