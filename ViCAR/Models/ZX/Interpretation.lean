/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX.Basic
public import ViCAR.Classes.Functor.Native
public import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Interpreting exact ZX diagrams as native finite matrices

VyZX matrices have output rows and input columns. The native category `Mat ℂ`
uses source rows and target columns, so its interpretation is the transpose of
`ZX.denote`. This preserves left-first sequential composition without changing
either library's convention. Faithfulness reflects full amplitude equality.
-/

@[expose] public section

noncomputable section

-- The native `Mat` hom type unfolds through its finite-index type synonym.
set_option backward.isDefEq.respectTransparency.types false

namespace ViCAR.ZXModel

open CategoryTheory VyZX
open scoped Matrix Kronecker

/-- The native matrix object indexed by all Boolean assignments to `n` wires. -/
def matrixObj (n : Nat) : Mat ℂ := FintypeCat.of (SQIR.Register n)

/-- The source-by-target matrix of a diagram, retaining every complex amplitude. -/
def matrixMap {n m : Nat} (d : ZX n m) : Matrix (SQIR.Register n) (SQIR.Register m) ℂ :=
  d.denoteᵀ

@[simp] theorem matrixMap_apply {n m : Nat} (d : ZX n m)
    (x : SQIR.Register n) (y : SQIR.Register m) : matrixMap d x y = d.denote y x := rfl

@[simp] theorem matrixMap_wires (n : Nat) : matrixMap (ZX.wires n) = 1 := by
  simp [matrixMap]

/-- Left-first diagram composition becomes native source-by-target multiplication. -/
@[simp] theorem matrixMap_compose {n m k : Nat} (d : ZX n m) (e : ZX m k) :
    matrixMap (d.compose e) = matrixMap d * matrixMap e := by
  simp only [matrixMap, ZX.denote_compose, Matrix.transpose_mul]

/-- Transposition preserves and reflects the exact semantic relation. -/
@[simp] theorem matrixMap_eq_iff {n m : Nat} (d e : ZX n m) :
    matrixMap d = matrixMap e ↔ ZX.Exact d e := by
  exact Matrix.transpose_inj

/-- Raw exact ZX semantics is a lawful functor into Mathlib's matrix category. -/
def matrixInterpretation : RawFunctor (data .exact) (CategoryData.ofCategory (Mat ℂ)) where
  obj := matrixObj
  map := matrixMap
  map_rel h := congrArg Matrix.transpose h
  map_id n := by
    apply Matrix.ext
    intro x y
    simp only [CategoryData.ofCategory, data, matrixMap, Matrix.transpose_apply,
      ZX.denote_wires, Mat.id_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  map_comp d e := by
    apply Matrix.ext
    intro x y
    simp only [CategoryData.ofCategory, data, matrixMap, Matrix.transpose_apply,
      ZX.denote_compose, Mat.comp_apply, Matrix.mul_apply, mul_comm]
    apply Finset.sum_congr (by ext; simp [matrixObj])
    intro z hz
    rfl

/-- Exact ZX equivalence classes interpret directly as native matrices. -/
def toMat : ExactCategory ⥤ Mat ℂ := matrixInterpretation.quotientLift

@[simp] theorem toMat_map {n m : Nat} (d : ZX n m) :
    toMat.map ((data .exact).quotientMap d) = matrixMap d := rfl

/-- Matrix interpretation creates no additional identifications of exact diagrams. -/
instance : toMat.Faithful where
  map_injective {X Y} {f g} h := by
    revert h
    refine Quotient.inductionOn₂ f g (fun d e h => ?_)
    exact (data .exact).quotientMap_eq_iff d e |>.2 ((matrixMap_eq_iff d e).1 h)

/-- Matrix equality can be brought back to the original diagram proof goal. -/
theorem exact_of_toMat_eq {n m : Nat} {d e : ZX n m}
    (h : toMat.map ((data .exact).quotientMap d) =
      toMat.map ((data .exact).quotientMap e)) : ZX.Exact d e :=
  (matrixMap_eq_iff d e).1 h

/-- The tensor comparison retains both contiguous register blocks explicitly. -/
theorem matrixMap_stack {n m p q : Nat} (d : ZX n m) (e : ZX p q) :
    matrixMap (d.stack e) =
      (matrixMap d ⊗ₖ matrixMap e).submatrix
        (SQIR.Register.splitAdd n p) (SQIR.Register.splitAdd m q) := rfl

end ViCAR.ZXModel
