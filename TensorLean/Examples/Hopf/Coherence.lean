/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Hopf.Syntax
public import TensorLean.Examples.Hopf.DoubleCoherence
public import TensorLean.Examples.Hopf.TripleCoherence
public import TensorLean.Tensor.Symmetric
import TensorLean.Tactic

/-!
# Structural coherence of the Hopf diagrams

These equations hold for arbitrary commutative scalar semirings and arbitrary generator
interpretations. Keeping their checked graph certificates independent of the generated
scalar quotient makes the source-theory instantiations inexpensive.
-/

-- Elaborate independent graph certificates serially to bound peak build memory.
set_option Elab.async false

@[expose] public section

namespace TensorLean.Examples.Hopf

open TensorLean

local infixl:70 " ≫ₐ " => AProp.compose
local infixl:80 " ⊗ₐ " => stack

variable {A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)

local notation:50 f:51 " =ᵈ " g:51 => Tensor.EqOn d f g

local instance {R : Type*} {n m : ℕ} :
    Trans (Tensor.EqOn (R := R) (n := n) (m := m) d)
      (Tensor.EqOn (R := R) (n := n) (m := m) d)
      (Tensor.EqOn (R := R) (n := n) (m := m) d) where
  trans h₁ h₂ := h₁.trans h₂

section Structural

variable {R : Type*} [CommSemiring R] (I : Label → List A → List A → R)

include hd in
theorem ucp2_coherence : AProp.SemanticEq d I
    (((unit ⊗ₐ unit) ⊗ₐ (unit ⊗ₐ unit)) ≫ₐ middle) (unit2 ⊗ₐ unit2) := by
  tensor_smc

include hd in
theorem vcp2_coherence : AProp.SemanticEq d I
    (middle ≫ₐ ((counit ⊗ₐ counit) ⊗ₐ (counit ⊗ₐ counit)))
    (counit2 ⊗ₐ counit2) := by
  tensor_smc

include hd in
theorem antipode_middleL_coherence : AProp.SemanticEq d I
    (middle ≫ₐ (antipode2 ⊗ₐ wire 2) ≫ₐ middle)
    ((antipode ⊗ₐ wire 1) ⊗ₐ (antipode ⊗ₐ wire 1)) := by
  tensor_smc

include hd in
theorem antipode_middleR_coherence : AProp.SemanticEq d I
    (middle ≫ₐ (wire 2 ⊗ₐ antipode2) ≫ₐ middle)
    ((wire 1 ⊗ₐ antipode) ⊗ₐ (wire 1 ⊗ₐ antipode)) := by
  tensor_smc

include hd in
theorem antiR2_coherence : AProp.SemanticEq d I
    ((counit ≫ₐ unit) ⊗ₐ (counit ≫ₐ unit)) (counit2 ⊗ₐ unit2) := by
  tensor_smc

end Structural

section Structural

variable {R : Type*} [CommSemiring R] (I : Label → List A → List A → R)

include hd in
theorem crossing_square_coherence : AProp.SemanticEq d I
    (crossing 1 1 ≫ₐ crossing 1 1) (wire 2) := by
  tensor_smc

include hd in
theorem squared_coherence : AProp.SemanticEq d I
    (((antipode ⊗ₐ antipode) ≫ₐ crossing 1 1) ≫ₐ
      ((antipode ⊗ₐ antipode) ≫ₐ crossing 1 1 ≫ₐ mul))
    ((antipodeSquared ⊗ₐ antipodeSquared) ≫ₐ mul) := by
  let a : Tensor A R 1 1 := AProp.eval d I antipode
  let b : Tensor A R 2 1 := AProp.eval d I mul
  let t : Tensor A R 2 2 := Tensor.stack a a
  let p : Tensor A R 2 2 := Tensor.swap 1 1
  change Tensor.EqOn d
    (Tensor.compose d (Tensor.compose d t p)
      (Tensor.compose d (Tensor.compose d t p) b))
    (Tensor.compose d (Tensor.stack (Tensor.compose d a a) (Tensor.compose d a a)) b)
  have natural : Tensor.EqOn d (Tensor.compose d p t) (Tensor.compose d t p) :=
    (Tensor.swap_naturality d hd a a).symm
  have square : Tensor.EqOn d (Tensor.compose d p p) (Tensor.identity 2) :=
    crossing_square_coherence d hd I
  calc
    _ =ᵈ Tensor.compose d t (Tensor.compose d (Tensor.compose d
        (Tensor.compose d p t) p) b) := by
      simpa only [Tensor.compose_assoc] using (Tensor.EqOn.refl d
        (Tensor.compose d t (Tensor.compose d (Tensor.compose d
          (Tensor.compose d p t) p) b)))
    _ =ᵈ Tensor.compose d t (Tensor.compose d (Tensor.compose d
        (Tensor.compose d t p) p) b) :=
      Tensor.compose_congr (Tensor.EqOn.refl d t)
        (Tensor.compose_congr (Tensor.compose_congr natural (Tensor.EqOn.refl d p)) (Tensor.EqOn.refl d b))
    _ =ᵈ Tensor.compose d (Tensor.compose d t t)
        (Tensor.compose d (Tensor.compose d p p) b) := by
      simpa only [Tensor.compose_assoc] using (Tensor.EqOn.refl d
        (Tensor.compose d (Tensor.compose d t t) (Tensor.compose d
          (Tensor.compose d p p) b)))
    _ =ᵈ Tensor.compose d (Tensor.compose d t t) b :=
      Tensor.compose_congr (Tensor.EqOn.refl d (Tensor.compose d t t))
        ((Tensor.compose_congr square (Tensor.EqOn.refl d b)).trans (Tensor.identity_comp d hd b))
    _ =ᵈ _ := by
      simpa only [t, Tensor.compose_stack d hd] using
        (Tensor.EqOn.refl d
          (Tensor.compose d (Tensor.stack (Tensor.compose d a a) (Tensor.compose d a a)) b))

end Structural

end TensorLean.Examples.Hopf
