/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX.Interpretation
public import ViCAR.Models.MatrixProjective

/-!
# Interpreting projective ZX diagrams

The nonzero-scalar relation descends into the native matrix scalar-orbit quotient.
Zero matrices remain valid morphisms. Faithfulness reflects precisely projective
equality, while the separate exact interpretation retains the scalar itself.
-/

@[expose] public section

noncomputable section

namespace ViCAR.ZXModel

open CategoryTheory VyZX
open scoped Matrix

-- Interpret the native matrix hom type through its finite-index object synonym.
set_option backward.isDefEq.respectTransparency.types false

/-- Matrix scalar orbits preserve and reflect exactly the ZX projective relation. -/
theorem matrixMap_rel_iff {n m : Nat} (d e : ZX n m) :
    @MatrixProjective.rel ℂ _ (matrixObj n) (matrixObj m) (matrixMap d) (matrixMap e) ↔
      ZX.Proportional d e := by
  rw [MatrixProjective.rel_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, ?_, hc⟩
    ext y x
    exact congrArg (fun A => A x y) h
  · rintro ⟨c, h, hc⟩
    refine ⟨c, hc, ?_⟩
    exact congrArg Matrix.transpose h

/-- Projective diagram semantics with no choice of scalar representative. -/
def projectiveMatrixInterpretation :
    RawFunctor (data .projective) (MatrixProjective.data ℂ) where
  obj := matrixObj
  map := matrixMap
  map_rel h := (matrixMap_rel_iff _ _).2 h
  map_id n := by
    exact MatrixProjective.rel_of_eq (matrixInterpretation.map_id n)
  map_comp d e := by
    exact MatrixProjective.rel_of_eq (matrixInterpretation.map_comp d e)

/-- Interpret the projective ZX quotient in finite matrices modulo nonzero scalars. -/
def toProjectiveMat : ProjectiveCategory ⥤ MatrixProjective.Category ℂ :=
  projectiveMatrixInterpretation.toQuotient

@[simp] theorem toProjectiveMat_map {n m : Nat} (d : ZX n m) :
    toProjectiveMat.map ((data .projective).quotientMap d) =
      (MatrixProjective.data ℂ).quotientMap
        (A := matrixObj n) (B := matrixObj m) (matrixMap d) := rfl

/-- The projective matrix quotient creates no further diagram identifications. -/
instance : toProjectiveMat.Faithful where
  map_injective {X Y} {f g} h := by
    revert h
    refine Quotient.inductionOn₂ f g (fun d e h => ?_)
    apply (data .projective).quotientMap_eq_iff d e |>.2
    apply (matrixMap_rel_iff d e).1
    exact (MatrixProjective.data ℂ).quotientMap_eq_iff _ _ |>.1 h

/-- Native projective matrix equality returns the original ZX relation. -/
theorem proportional_of_toProjectiveMat_eq {n m : Nat} {d e : ZX n m}
    (h : toProjectiveMat.map ((data .projective).quotientMap d) =
      toProjectiveMat.map ((data .projective).quotientMap e)) : ZX.Proportional d e := by
  apply (matrixMap_rel_iff d e).1
  exact (MatrixProjective.data ℂ).quotientMap_eq_iff _ _ |>.1 h

end ViCAR.ZXModel
