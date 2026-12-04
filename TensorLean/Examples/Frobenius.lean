/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Algebra
import TensorLean.Tactic

/-!
# The source noncommutative Frobenius presentation

Seven equations present a monoid, a comonoid and the middle Frobenius equation. The
remaining source examples are consequences in the generated scalar theory, not extra
presentation equations. Multiplication and comultiplication are not assumed commutative.
-/

@[expose] public section

namespace TensorLean.Examples.Frobenius

open TensorLean

/-- The four source generator labels, with arity supplied at each occurrence. -/
inductive Generator where
  | multiply | unit | comultiply | counit
  deriving DecidableEq, Repr

def multiplication : AProp Generator 2 1 := Algebra.mul .multiply
def unit : AProp Generator 0 1 := Algebra.unit .unit
def comultiplication : AProp Generator 1 2 := Algebra.comul .comultiply
def counit : AProp Generator 1 0 := Algebra.counit .counit

/-- Delay the second pair of arities until the first tensor component is elaborated. -/
def parallel {n m : ℕ} (first : AProp Generator n m) {p q : ℕ}
    (second : AProp Generator p q) : AProp Generator (n + p) (m + q) :=
  .stack first second

local infixr:80 " ⊗ₐ " => parallel
local infixl:70 " ≫ₐ " => AProp.compose
local notation "μ" => multiplication
local notation "η" => unit
local notation "δ" => comultiplication
local notation "ε" => counit
local notation "ι" => (AProp.identity (G := Generator) 1)
local notation "ι₂" => (AProp.identity (G := Generator) 2)

/-- Exactly the seven equations of `Examples/FrobExample.v`. -/
def presentation : List (Theory.Rule Generator) :=
  [⟨3, 1, (μ ⊗ₐ ι) ≫ₐ μ, (ι ⊗ₐ μ) ≫ₐ μ⟩,
   ⟨1, 1, (η ⊗ₐ ι) ≫ₐ μ, ι⟩,
   ⟨1, 1, (ι ⊗ₐ η) ≫ₐ μ, ι⟩,
   ⟨1, 3, δ ≫ₐ (δ ⊗ₐ ι), δ ≫ₐ (ι ⊗ₐ δ)⟩,
   ⟨1, 1, δ ≫ₐ (ε ⊗ₐ ι), ι⟩,
   ⟨1, 1, δ ≫ₐ (ι ⊗ₐ ε), ι⟩,
   ⟨2, 2, (δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ), (ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)⟩]

/-- Generator equality and only the source presentation equations. -/
def signature : Theory.Signature Generator := .ofList (⊥ : Setoid Generator) presentation

variable {A : Type*} [DecidableEq A] (d : Domain A)

local notation:50 t " ≈ " s => Theory.Equivalent d signature t s

theorem assoc : ((μ ⊗ₐ ι) ≫ₐ μ) ≈ ((ι ⊗ₐ μ) ≫ₐ μ) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem unitL : ((η ⊗ₐ ι) ≫ₐ μ) ≈ ι := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem unitR : ((ι ⊗ₐ η) ≫ₐ μ) ≈ ι := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem coassoc : (δ ≫ₐ (δ ⊗ₐ ι)) ≈ (δ ≫ₐ (ι ⊗ₐ δ)) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem counitL : (δ ≫ₐ (ε ⊗ₐ ι)) ≈ ι := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem counitR : (δ ≫ₐ (ι ⊗ₐ ε)) ≈ ι := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem frob : ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)) ≈ ((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

variable (hd : d.WellFormed)
include hd

/-- The left Frobenius law follows from the seven-rule noncommutative presentation. -/
theorem frobL : ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)) ≈ (μ ≫ₐ δ) := by
  apply Theory.Equivalent.trans (s := ((η ⊗ₐ δ) ⊗ₐ ι) ≫ₐ (μ ⊗ₐ μ))
  · apply Theory.Equivalent.trans
      (s := (δ ⊗ₐ ι) ≫ₐ (((η ⊗ₐ ι) ≫ₐ μ) ⊗ₐ μ))
    · exact (Theory.Equivalent.refl (δ ⊗ₐ ι)).compose
        ((unitL d).symm.stack (Theory.Equivalent.refl μ))
    · tensor_smc
  apply Theory.Equivalent.trans
    (s := (η ⊗ₐ ι₂) ≫ₐ ((((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)) ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)))
  · tensor_smc
  tensor_subst ← (frob d) at lhs
  apply Theory.Equivalent.trans
    (s := ((η ⊗ₐ ι₂) ≫ₐ (δ ⊗ₐ ι₂)) ≫ₐ (ι ⊗ₐ ((μ ⊗ₐ ι) ≫ₐ μ)))
  · tensor_smc
  tensor_subst (assoc d) at lhs
  apply Theory.Equivalent.trans (s := (η ⊗ₐ μ) ≫ₐ ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)))
  · tensor_smc
  tensor_subst (frob d) at lhs
  apply Theory.Equivalent.trans (s := (μ ≫ₐ δ) ≫ₐ (((η ⊗ₐ ι) ≫ₐ μ) ⊗ₐ ι))
  · tensor_smc
  tensor_subst (unitL d) at lhs
  tensor_smc

/-- The source's explicit chyp-style chain proves the same left Frobenius equation. -/
theorem frobL_chyp : ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)) ≈ (μ ≫ₐ δ) := frobL d hd

theorem frobR : ((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)) ≈ (μ ≫ₐ δ) :=
  (frob d).symm.trans (frobL d hd)

/-- The algebra's derived cup is independent of the primitive compact cup. -/
def cup : AProp Generator 0 2 := η ≫ₐ δ

/-- The algebra's derived cap is independent of the primitive compact cap. -/
def cap : AProp Generator 2 0 := μ ≫ₐ ε

theorem cap_assoc : ((μ ⊗ₐ ι) ≫ₐ cap) ≈ ((ι ⊗ₐ μ) ≫ₐ cap) := by
  tensor_rw (assoc d) at lhs
  tensor_smc

omit hd in
theorem cup_assoc : (cup ≫ₐ (δ ⊗ₐ ι)) ≈ (cup ≫ₐ (ι ⊗ₐ δ)) := by
  apply Theory.Equivalent.trans (s := η ≫ₐ (δ ≫ₐ (δ ⊗ₐ ι)))
  · exact Algebra.comp_assoc d signature η δ (δ ⊗ₐ ι)
  tensor_subst (coassoc d) at lhs
  exact (Algebra.comp_assoc d signature η δ (ι ⊗ₐ δ)).symm

theorem yankL : ((cup ⊗ₐ ι) ≫ₐ (ι ⊗ₐ cap)) ≈ ι := by
  apply Theory.Equivalent.trans
    (s := (η ⊗ₐ ι) ≫ₐ (((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)) ≫ₐ (ι ⊗ₐ ε)))
  · tensor_smc
  tensor_subst (frobL d hd) at lhs
  apply Theory.Equivalent.trans (s := ((η ⊗ₐ ι) ≫ₐ μ) ≫ₐ (δ ≫ₐ (ι ⊗ₐ ε)))
  · tensor_smc
  tensor_subst (unitL d) at lhs
  tensor_subst (counitR d) at lhs
  tensor_smc

theorem yankR : ((ι ⊗ₐ cup) ≫ₐ (cap ⊗ₐ ι)) ≈ ι := by
  apply Theory.Equivalent.trans
    (s := (ι ⊗ₐ η) ≫ₐ (((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)) ≫ₐ (ε ⊗ₐ ι)))
  · tensor_smc
  tensor_subst (frobR d hd) at lhs
  apply Theory.Equivalent.trans (s := ((ι ⊗ₐ η) ≫ₐ μ) ≫ₐ (δ ≫ₐ (ε ⊗ₐ ι)))
  · tensor_smc
  tensor_subst (unitR d) at lhs
  tensor_subst (counitL d) at lhs
  tensor_smc

theorem m_cupL : ((cup ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)) ≈ δ := by
  apply Theory.Equivalent.trans (s := (η ⊗ₐ ι) ≫ₐ ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)))
  · tensor_smc
  tensor_subst (frobL d hd) at lhs
  apply Theory.Equivalent.trans (s := ((η ⊗ₐ ι) ≫ₐ μ) ≫ₐ δ)
  · tensor_smc
  tensor_subst (unitL d) at lhs
  exact Algebra.id_comp d hd signature δ

theorem m_cupR : ((ι ⊗ₐ cup) ≫ₐ (μ ⊗ₐ ι)) ≈ δ := by
  apply Theory.Equivalent.trans (s := (ι ⊗ₐ η) ≫ₐ ((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)))
  · tensor_smc
  tensor_subst (frobR d hd) at lhs
  apply Theory.Equivalent.trans (s := ((ι ⊗ₐ η) ≫ₐ μ) ≫ₐ δ)
  · tensor_smc
  tensor_subst (unitR d) at lhs
  exact Algebra.id_comp d hd signature δ

theorem n_capL : ((ι ⊗ₐ δ) ≫ₐ (cap ⊗ₐ ι)) ≈ μ := by
  apply Theory.Equivalent.trans (s := ((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)) ≫ₐ (ε ⊗ₐ ι))
  · tensor_smc
  tensor_subst (frobR d hd) at lhs
  apply Theory.Equivalent.trans (s := μ ≫ₐ (δ ≫ₐ (ε ⊗ₐ ι)))
  · exact Algebra.comp_assoc d signature μ δ (ε ⊗ₐ ι)
  tensor_subst (counitL d) at lhs
  exact Algebra.comp_id d hd signature μ

theorem n_capR : ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ cap)) ≈ μ := by
  apply Theory.Equivalent.trans (s := ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)) ≫ₐ (ι ⊗ₐ ε))
  · tensor_smc
  tensor_subst (frobL d hd) at lhs
  apply Theory.Equivalent.trans (s := μ ≫ₐ (δ ≫ₐ (ι ⊗ₐ ε)))
  · exact Algebra.comp_assoc d signature μ δ (ι ⊗ₐ ε)
  tensor_subst (counitR d) at lhs
  exact Algebra.comp_id d hd signature μ

def multiplication2 : AProp Generator 4 2 := Algebra.mul2 .multiply
def unit2 : AProp Generator 0 2 := Algebra.unit2 .unit
def comultiplication2 : AProp Generator 2 4 := Algebra.comul2 .comultiply
def counit2 : AProp Generator 2 0 := Algebra.counit2 .counit

theorem assoc2 : ((multiplication2 ⊗ₐ ι₂) ≫ₐ multiplication2) ≈
    ((ι₂ ⊗ₐ multiplication2) ≫ₐ multiplication2) :=
  Algebra.mul2_assoc d hd signature .multiply (assoc d)

theorem unitL2 : ((unit2 ⊗ₐ ι₂) ≫ₐ multiplication2) ≈ ι₂ :=
  Algebra.unit2_left d hd signature .multiply .unit (unitL d)

theorem unitR2 : ((ι₂ ⊗ₐ unit2) ≫ₐ multiplication2) ≈ ι₂ :=
  Algebra.unit2_right d hd signature .multiply .unit (unitR d)

theorem coassoc2 : (comultiplication2 ≫ₐ (comultiplication2 ⊗ₐ ι₂)) ≈
    (comultiplication2 ≫ₐ (ι₂ ⊗ₐ comultiplication2)) :=
  Algebra.comul2_assoc d hd signature .comultiply (coassoc d)

theorem counitL2 : (comultiplication2 ≫ₐ (counit2 ⊗ₐ ι₂)) ≈ ι₂ :=
  Algebra.counit2_left d hd signature .comultiply .counit (counitL d)

theorem counitR2 : (comultiplication2 ≫ₐ (ι₂ ⊗ₐ counit2)) ≈ ι₂ :=
  Algebra.counit2_right d hd signature .comultiply .counit (counitR d)

/-- The four-wire permutation grouping the two coordinates of each pair. -/
def pairShuffle : AProp Generator 4 4 := (ι ⊗ₐ (.swap 1 1)) ⊗ₐ ι

section Structural

variable {R : Type*} [CommSemiring R] (I : Generator → List A → List A → R)

/-- The left doubled Frobenius diagram is a pair of independent source diagrams. -/
theorem doubled_left_coherence : AProp.SemanticEq d I
    ((comultiplication2 ⊗ₐ ι₂) ≫ₐ (ι₂ ⊗ₐ multiplication2))
    ((pairShuffle ≫ₐ (((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)) ⊗ₐ
      ((δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)))) ≫ₐ pairShuffle) := by
  tensor_smc

/-- The right doubled Frobenius diagram is the same pairwise construction. -/
theorem doubled_right_coherence : AProp.SemanticEq d I
    ((ι₂ ⊗ₐ comultiplication2) ≫ₐ (multiplication2 ⊗ₐ ι₂))
    ((pairShuffle ≫ₐ (((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)) ⊗ₐ
      ((ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)))) ≫ₐ pairShuffle) := by
  tensor_smc

end Structural

theorem frob2 : ((comultiplication2 ⊗ₐ ι₂) ≫ₐ (ι₂ ⊗ₐ multiplication2)) ≈
    ((ι₂ ⊗ₐ comultiplication2) ≫ₐ (multiplication2 ⊗ₐ ι₂)) := by
  let first : AProp Generator 2 2 := (δ ⊗ₐ ι) ≫ₐ (ι ⊗ₐ μ)
  let second : AProp Generator 2 2 := (ι ⊗ₐ δ) ≫ₐ (μ ⊗ₐ ι)
  apply Theory.Equivalent.trans (s := (pairShuffle ≫ₐ (first ⊗ₐ first)) ≫ₐ pairShuffle)
  · exact (Theory.equivalent_iff_semanticEq d signature _ _).mpr
      (doubled_left_coherence d hd (Theory.interpretation d signature))
  apply Theory.Equivalent.trans (s := (pairShuffle ≫ₐ (second ⊗ₐ second)) ≫ₐ pairShuffle)
  · exact ((Theory.Equivalent.refl pairShuffle).compose ((frob d).stack (frob d))).compose
      (Theory.Equivalent.refl pairShuffle)
  · exact (Theory.equivalent_iff_semanticEq d signature _ _).mpr
      (doubled_right_coherence d hd (Theory.interpretation d signature)).symm

end TensorLean.Examples.Frobenius
