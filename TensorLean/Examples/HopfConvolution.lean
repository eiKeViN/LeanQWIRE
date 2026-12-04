/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Hopf.Syntax
import TensorLean.Tactic

/-!
# Convolution calculations for the Hopf examples

The two source uniqueness arguments use convolution on one-wire or two-wire inputs.
Structural coherence is proved with arbitrary scalar interpretations before the source
quotient is instantiated. The algebraic laws remain explicit premises.
-/

-- Check the independent small coherence certificates one at a time.
set_option Elab.async false

@[expose] public section

namespace TensorLean.Examples.HopfConvolution

open TensorLean

abbrev Label := Hopf.Label
abbrev m : AProp Label 2 1 := Hopf.mul
abbrev u : AProp Label 0 1 := Hopf.unit
abbrev n : AProp Label 1 2 := Hopf.comul
abbrev v : AProp Label 1 0 := Hopf.counit
abbrev s : AProp Label 1 1 := Hopf.antipode
abbrev sp : AProp Label 1 1 := Hopf.alternate
abbrev wire (k : ℕ) : AProp Label k k := Hopf.wire k
abbrev crossing (k l : ℕ) : AProp Label (k + l) (l + k) := Hopf.crossing k l

@[elab_without_expected_type]
abbrev stack {i j k l : ℕ} (f : AProp Label i j) (g : AProp Label k l) :=
  AProp.stack f g

local infixl:70 " ≫ₐ " => AProp.compose
local infixl:80 " ⊗ₐ " => stack

abbrev e : AProp Label 1 1 := v ≫ₐ u
abbrev n2 : AProp Label 2 4 := Hopf.comul2
abbrev v2 : AProp Label 2 0 := Hopf.counit2
abbrev e2 : AProp Label 2 1 := v2 ≫ₐ u
abbrev f2 : AProp Label 2 1 := Hopf.convolutionLeft
abbrev g2 : AProp Label 2 1 := Hopf.convolutionRight

abbrev conv1 (f g : AProp Label 1 1) : AProp Label 1 1 := n ≫ₐ (f ⊗ₐ g) ≫ₐ m
abbrev conv2 (f g : AProp Label 2 1) : AProp Label 2 1 := n2 ≫ₐ (f ⊗ₐ g) ≫ₐ m

variable {A R : Type*} [DecidableEq A] [CommSemiring R]
  (d : Domain A) (hd : d.WellFormed) (I : Label → List A → List A → R)

local notation:50 f:51 " ≃ₛ " g:51 => AProp.SemanticEq d I f g

include hd in
private theorem id_comp {i j : ℕ} (f : AProp Label i j) : wire i ≫ₐ f ≃ₛ f :=
  Tensor.identity_comp d hd (AProp.eval d I f)

include hd in
private theorem comp_id {i j : ℕ} (f : AProp Label i j) : f ≫ₐ wire j ≃ₛ f :=
  Tensor.comp_identity d hd (AProp.eval d I f)

private theorem conv1_congr {f f' g g' : AProp Label 1 1}
    (hf : f ≃ₛ f') (hg : g ≃ₛ g') : conv1 f g ≃ₛ conv1 f' g' :=
  ((AProp.SemanticEq.refl d I n).compose (hf.stack hg)).compose (AProp.SemanticEq.refl d I m)

private theorem conv2_congr {f f' g g' : AProp Label 2 1}
    (hf : f ≃ₛ f') (hg : g ≃ₛ g') : conv2 f g ≃ₛ conv2 f' g' :=
  ((AProp.SemanticEq.refl d I n2).compose (hf.stack hg)).compose (AProp.SemanticEq.refl d I m)

include hd in
private theorem right1_shape : conv1 sp e ≃ₛ
    ((n ≫ₐ (wire 1 ⊗ₐ v)) ≫ₐ sp) ≫ₐ ((wire 1 ⊗ₐ u) ≫ₐ m) := by
  tensor_smc

include hd in
private theorem left1_shape : conv1 e s ≃ₛ
    ((n ≫ₐ (v ⊗ₐ wire 1)) ≫ₐ s) ≫ₐ ((u ⊗ₐ wire 1) ≫ₐ m) := by
  tensor_smc

include hd in
private theorem assoc1_left_shape : conv1 (conv1 sp (wire 1)) s ≃ₛ
    ((n ≫ₐ (n ⊗ₐ wire 1)) ≫ₐ ((sp ⊗ₐ wire 1) ⊗ₐ s)) ≫ₐ
      ((m ⊗ₐ wire 1) ≫ₐ m) := by
  tensor_smc

include hd in
private theorem assoc1_right_shape : conv1 sp (conv1 (wire 1) s) ≃ₛ
    ((n ≫ₐ (wire 1 ⊗ₐ n)) ≫ₐ ((sp ⊗ₐ wire 1) ⊗ₐ s)) ≫ₐ
      ((wire 1 ⊗ₐ m) ≫ₐ m) := by
  tensor_smc

include hd in
/-- A semantic left antipode equals a semantic right antipode. -/
theorem unique1
    (coassoc : n ≫ₐ (n ⊗ₐ wire 1) ≃ₛ n ≫ₐ (wire 1 ⊗ₐ n))
    (assoc : (m ⊗ₐ wire 1) ≫ₐ m ≃ₛ (wire 1 ⊗ₐ m) ≫ₐ m)
    (counitL : n ≫ₐ (v ⊗ₐ wire 1) ≃ₛ wire 1)
    (counitR : n ≫ₐ (wire 1 ⊗ₐ v) ≃ₛ wire 1)
    (unitL : (u ⊗ₐ wire 1) ≫ₐ m ≃ₛ wire 1)
    (unitR : (wire 1 ⊗ₐ u) ≫ₐ m ≃ₛ wire 1)
    (inverseL : conv1 sp (wire 1) ≃ₛ e)
    (inverseR : conv1 (wire 1) s ≃ₛ e) : sp ≃ₛ s := by
  have hright : conv1 sp e ≃ₛ sp := (right1_shape d hd I).trans
    (((counitR.compose (AProp.SemanticEq.refl d I sp)).compose unitR).trans
      (((id_comp d hd I sp).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I sp)))
  have hleft : conv1 e s ≃ₛ s := (left1_shape d hd I).trans
    (((counitL.compose (AProp.SemanticEq.refl d I s)).compose unitL).trans
      (((id_comp d hd I s).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I s)))
  have hassoc : conv1 (conv1 sp (wire 1)) s ≃ₛ conv1 sp (conv1 (wire 1) s) :=
    (assoc1_left_shape d hd I).trans
      (((coassoc.compose (AProp.SemanticEq.refl d I ((sp ⊗ₐ wire 1) ⊗ₐ s))).compose assoc).trans
        (assoc1_right_shape d hd I).symm)
  exact hright.symm.trans ((conv1_congr d I (AProp.SemanticEq.refl d I sp) inverseR.symm).trans
    (hassoc.symm.trans ((conv1_congr d I inverseL (AProp.SemanticEq.refl d I s)).trans hleft)))

private theorem zero_right21 (f : AProp Label 2 1) : f ⊗ₐ wire 0 ≃ₛ f := by
  intro a b _ _
  change AProp.eval d I f (Tensor.left a) (Tensor.left b) *
    (if Tensor.right (n := 2) (m := 0) a = Tensor.right (n := 1) (m := 0) b
      then 1 else 0) = AProp.eval d I f a b
  rw [ite_eq_left (Subsingleton.elim _ _), mul_one]
  rfl

private theorem zero_left21 (f : AProp Label 2 1) : wire 0 ⊗ₐ f ≃ₛ f := by
  intro a b _ _
  change (if Tensor.left (n := 0) (m := 2) a = Tensor.left (n := 0) (m := 1) b
      then 1 else 0) * AProp.eval d I f (Tensor.right a) (Tensor.right b) =
    AProp.eval d I f a b
  rw [ite_eq_left (Subsingleton.elim _ _), one_mul]
  have ha : Tensor.right (n := 0) (m := 2) a = a := by
    funext i
    apply congrArg a
    apply Fin.ext
    exact Nat.zero_add i.val
  have hb : Tensor.right (n := 0) (m := 1) b = b := by
    funext i
    apply congrArg b
    apply Fin.ext
    exact Nat.zero_add i.val
  rw [ha, hb]

include hd in
private theorem right2_shape : conv2 f2 e2 ≃ₛ
    ((n2 ≫ₐ (wire 2 ⊗ₐ v2)) ≫ₐ f2) ≫ₐ ((wire 1 ⊗ₐ u) ≫ₐ m) := by
  have hinsert : ((n2 ≫ₐ (wire 2 ⊗ₐ v2)) ≫ₐ f2) ≫ₐ
      ((wire 1 ⊗ₐ u) ≫ₐ m) ≃ₛ
      ((n2 ≫ₐ (wire 2 ⊗ₐ v2)) ≫ₐ (f2 ⊗ₐ wire 0)) ≫ₐ
        ((wire 1 ⊗ₐ u) ≫ₐ m) :=
    ((AProp.SemanticEq.refl d I (n2 ≫ₐ (wire 2 ⊗ₐ v2))).compose (zero_right21 d I f2).symm).compose
      (AProp.SemanticEq.refl d I ((wire 1 ⊗ₐ u) ≫ₐ m))
  have hshape : ((n2 ≫ₐ (wire 2 ⊗ₐ v2)) ≫ₐ (f2 ⊗ₐ wire 0)) ≫ₐ
      ((wire 1 ⊗ₐ u) ≫ₐ m) ≃ₛ
      conv2 ((wire 2 ≫ₐ f2) ≫ₐ wire 1) ((v2 ≫ₐ wire 0) ≫ₐ u) := by
    let D := AProp.eval d I n2
    let F := AProp.eval d I f2
    let V := AProp.eval d I v2
    let U := AProp.eval d I u
    let M := AProp.eval d I m
    let C := AProp.eval d I (wire 2)
    let B := AProp.eval d I (wire 1)
    let Z := AProp.eval d I (wire 0)
    have ht : Tensor.compose d
        (Tensor.compose d (Tensor.compose d D (Tensor.stack C V)) (Tensor.stack F Z))
        (Tensor.compose d (Tensor.stack B U) M) =
        Tensor.compose d (Tensor.compose d D
          (Tensor.stack (Tensor.compose d (Tensor.compose d C F) B)
            (Tensor.compose d (Tensor.compose d V Z) U))) M := by
      calc
        _ = Tensor.compose d (Tensor.compose d D
            (Tensor.compose d
              (Tensor.compose d (Tensor.stack C V) (Tensor.stack F Z))
              (Tensor.stack B U))) M := by simp only [Tensor.compose_assoc]
        _ = _ := by rw [Tensor.compose_stack d hd, Tensor.compose_stack d hd]
    intro a b _ _
    exact congrFun (congrFun ht a) b
  have hf : (wire 2 ≫ₐ f2) ≫ₐ wire 1 ≃ₛ f2 :=
    ((id_comp d hd I f2).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I f2)
  have he : (v2 ≫ₐ wire 0) ≫ₐ u ≃ₛ e2 :=
    (comp_id d hd I v2).compose (AProp.SemanticEq.refl d I u)
  exact (hinsert.trans (hshape.trans (conv2_congr d I hf he))).symm

include hd in
private theorem left2_shape : conv2 e2 g2 ≃ₛ
    ((n2 ≫ₐ (v2 ⊗ₐ wire 2)) ≫ₐ g2) ≫ₐ ((u ⊗ₐ wire 1) ≫ₐ m) := by
  have hinsert : ((n2 ≫ₐ (v2 ⊗ₐ wire 2)) ≫ₐ g2) ≫ₐ
      ((u ⊗ₐ wire 1) ≫ₐ m) ≃ₛ
      ((n2 ≫ₐ (v2 ⊗ₐ wire 2)) ≫ₐ (wire 0 ⊗ₐ g2)) ≫ₐ
        ((u ⊗ₐ wire 1) ≫ₐ m) :=
    ((AProp.SemanticEq.refl d I (n2 ≫ₐ (v2 ⊗ₐ wire 2))).compose (zero_left21 d I g2).symm).compose
      (AProp.SemanticEq.refl d I ((u ⊗ₐ wire 1) ≫ₐ m))
  have hshape : ((n2 ≫ₐ (v2 ⊗ₐ wire 2)) ≫ₐ (wire 0 ⊗ₐ g2)) ≫ₐ
      ((u ⊗ₐ wire 1) ≫ₐ m) ≃ₛ
      conv2 ((v2 ≫ₐ wire 0) ≫ₐ u) ((wire 2 ≫ₐ g2) ≫ₐ wire 1) := by
    let D := AProp.eval d I n2
    let G := AProp.eval d I g2
    let V := AProp.eval d I v2
    let U := AProp.eval d I u
    let M := AProp.eval d I m
    let C := AProp.eval d I (wire 2)
    let B := AProp.eval d I (wire 1)
    let Z := AProp.eval d I (wire 0)
    have ht : Tensor.compose d
        (Tensor.compose d (Tensor.compose d D (Tensor.stack V C)) (Tensor.stack Z G))
        (Tensor.compose d (Tensor.stack U B) M) =
        Tensor.compose d (Tensor.compose d D
          (Tensor.stack (Tensor.compose d (Tensor.compose d V Z) U)
            (Tensor.compose d (Tensor.compose d C G) B))) M := by
      calc
        _ = Tensor.compose d (Tensor.compose d D
            (Tensor.compose d
              (Tensor.compose d (Tensor.stack V C) (Tensor.stack Z G))
              (Tensor.stack U B))) M := by simp only [Tensor.compose_assoc]
        _ = _ := by rw [Tensor.compose_stack d hd, Tensor.compose_stack d hd]
    intro a b _ _
    exact congrFun (congrFun ht a) b
  have hg : (wire 2 ≫ₐ g2) ≫ₐ wire 1 ≃ₛ g2 :=
    ((id_comp d hd I g2).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I g2)
  have he : (v2 ≫ₐ wire 0) ≫ₐ u ≃ₛ e2 :=
    (comp_id d hd I v2).compose (AProp.SemanticEq.refl d I u)
  exact (hinsert.trans (hshape.trans (conv2_congr d I he hg))).symm

private theorem stack_assoc21 (f g h : AProp Label 2 1) :
    (f ⊗ₐ g) ⊗ₐ h ≃ₛ f ⊗ₐ (g ⊗ₐ h) := by
  intro a b _ _
  have a1 : Tensor.left (n := 2) (m := 2) (Tensor.left (n := 4) (m := 2) a) =
      Tensor.left (n := 2) (m := 4) a := rfl
  have a2 : Tensor.right (n := 2) (m := 2) (Tensor.left (n := 4) (m := 2) a) =
      Tensor.left (n := 2) (m := 2) (Tensor.right (n := 2) (m := 4) a) := rfl
  have a3 : Tensor.right (n := 4) (m := 2) a =
      Tensor.right (n := 2) (m := 2) (Tensor.right (n := 2) (m := 4) a) := by
    funext i
    apply congrArg a
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega
  have b1 : Tensor.left (n := 1) (m := 1) (Tensor.left (n := 2) (m := 1) b) =
      Tensor.left (n := 1) (m := 2) b := rfl
  have b2 : Tensor.right (n := 1) (m := 1) (Tensor.left (n := 2) (m := 1) b) =
      Tensor.left (n := 1) (m := 1) (Tensor.right (n := 1) (m := 2) b) := rfl
  have b3 : Tensor.right (n := 2) (m := 1) b =
      Tensor.right (n := 1) (m := 1) (Tensor.right (n := 1) (m := 2) b) := by
    funext i
    apply congrArg b
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega
  simp only [AProp.eval_stack, stack, Tensor.stack, a1, a2, a3, b1, b2, b3, mul_assoc]

include hd in
private theorem assoc2_left_shape : conv2 (conv2 f2 m) g2 ≃ₛ
    ((n2 ≫ₐ (n2 ⊗ₐ wire 2)) ≫ₐ ((f2 ⊗ₐ m) ⊗ₐ g2)) ≫ₐ
      ((m ⊗ₐ wire 1) ≫ₐ m) := by
  have hshape : ((n2 ≫ₐ (n2 ⊗ₐ wire 2)) ≫ₐ ((f2 ⊗ₐ m) ⊗ₐ g2)) ≫ₐ
      ((m ⊗ₐ wire 1) ≫ₐ m) ≃ₛ
      conv2 (conv2 f2 m) ((wire 2 ≫ₐ g2) ≫ₐ wire 1) := by
    let D := AProp.eval d I n2
    let F := AProp.eval d I f2
    let X := AProp.eval d I m
    let G := AProp.eval d I g2
    let C := AProp.eval d I (wire 2)
    let B := AProp.eval d I (wire 1)
    have ht : Tensor.compose d
        (Tensor.compose d (Tensor.compose d D (Tensor.stack D C))
          (Tensor.stack (Tensor.stack F X) G))
        (Tensor.compose d (Tensor.stack X B) X) =
        Tensor.compose d (Tensor.compose d D
          (Tensor.stack (Tensor.compose d (Tensor.compose d D (Tensor.stack F X)) X)
            (Tensor.compose d (Tensor.compose d C G) B))) X := by
      calc
        _ = Tensor.compose d (Tensor.compose d D
            (Tensor.compose d
              (Tensor.compose d (Tensor.stack D C) (Tensor.stack (Tensor.stack F X) G))
              (Tensor.stack X B))) X := by simp only [Tensor.compose_assoc]
        _ = _ := by rw [Tensor.compose_stack d hd, Tensor.compose_stack d hd]
    intro a b _ _
    exact congrFun (congrFun ht a) b
  have hg : (wire 2 ≫ₐ g2) ≫ₐ wire 1 ≃ₛ g2 :=
    ((id_comp d hd I g2).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I g2)
  exact (hshape.trans (conv2_congr d I (AProp.SemanticEq.refl d I (conv2 f2 m)) hg)).symm

include hd in
private theorem assoc2_right_shape : conv2 f2 (conv2 m g2) ≃ₛ
    ((n2 ≫ₐ (wire 2 ⊗ₐ n2)) ≫ₐ ((f2 ⊗ₐ m) ⊗ₐ g2)) ≫ₐ
      ((wire 1 ⊗ₐ m) ≫ₐ m) := by
  have hstack := stack_assoc21 d I f2 m g2
  have hshape : ((n2 ≫ₐ (wire 2 ⊗ₐ n2)) ≫ₐ (f2 ⊗ₐ (m ⊗ₐ g2))) ≫ₐ
      ((wire 1 ⊗ₐ m) ≫ₐ m) ≃ₛ
      conv2 ((wire 2 ≫ₐ f2) ≫ₐ wire 1) (conv2 m g2) := by
    let D := AProp.eval d I n2
    let F := AProp.eval d I f2
    let X := AProp.eval d I m
    let G := AProp.eval d I g2
    let C := AProp.eval d I (wire 2)
    let B := AProp.eval d I (wire 1)
    have ht : Tensor.compose d
        (Tensor.compose d (Tensor.compose d D (Tensor.stack C D))
          (Tensor.stack F (Tensor.stack X G)))
        (Tensor.compose d (Tensor.stack B X) X) =
        Tensor.compose d (Tensor.compose d D
          (Tensor.stack (Tensor.compose d (Tensor.compose d C F) B)
            (Tensor.compose d (Tensor.compose d D (Tensor.stack X G)) X))) X := by
      calc
        _ = Tensor.compose d (Tensor.compose d D
            (Tensor.compose d
              (Tensor.compose d (Tensor.stack C D) (Tensor.stack F (Tensor.stack X G)))
              (Tensor.stack B X))) X := by simp only [Tensor.compose_assoc]
        _ = _ := by rw [Tensor.compose_stack d hd, Tensor.compose_stack d hd]
    intro a b _ _
    exact congrFun (congrFun ht a) b
  have hf : (wire 2 ≫ₐ f2) ≫ₐ wire 1 ≃ₛ f2 :=
    ((id_comp d hd I f2).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I f2)
  have hfirst : ((n2 ≫ₐ (wire 2 ⊗ₐ n2)) ≫ₐ ((f2 ⊗ₐ m) ⊗ₐ g2)) ≫ₐ
      ((wire 1 ⊗ₐ m) ≫ₐ m) ≃ₛ
      ((n2 ≫ₐ (wire 2 ⊗ₐ n2)) ≫ₐ (f2 ⊗ₐ (m ⊗ₐ g2))) ≫ₐ
      ((wire 1 ⊗ₐ m) ≫ₐ m) :=
    ((AProp.SemanticEq.refl d I (n2 ≫ₐ (wire 2 ⊗ₐ n2))).compose hstack).compose
      (AProp.SemanticEq.refl d I ((wire 1 ⊗ₐ m) ≫ₐ m))
  exact (hfirst.trans (hshape.trans
    (conv2_congr d I hf (AProp.SemanticEq.refl d I (conv2 m g2))))).symm

include hd in
/-- The two source convolution inverse equations imply the antimultiplication law. -/
theorem unique2
    (coassoc : n2 ≫ₐ (n2 ⊗ₐ wire 2) ≃ₛ n2 ≫ₐ (wire 2 ⊗ₐ n2))
    (assoc : (m ⊗ₐ wire 1) ≫ₐ m ≃ₛ (wire 1 ⊗ₐ m) ≫ₐ m)
    (counitL : n2 ≫ₐ (v2 ⊗ₐ wire 2) ≃ₛ wire 2)
    (counitR : n2 ≫ₐ (wire 2 ⊗ₐ v2) ≃ₛ wire 2)
    (unitL : (u ⊗ₐ wire 1) ≫ₐ m ≃ₛ wire 1)
    (unitR : (wire 1 ⊗ₐ u) ≫ₐ m ≃ₛ wire 1)
    (inverseL : conv2 f2 m ≃ₛ e2)
    (inverseR : conv2 m g2 ≃ₛ e2) : f2 ≃ₛ g2 := by
  have hright : conv2 f2 e2 ≃ₛ f2 := (right2_shape d hd I).trans
    (((counitR.compose (AProp.SemanticEq.refl d I f2)).compose unitR).trans
      (((id_comp d hd I f2).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I f2)))
  have hleft : conv2 e2 g2 ≃ₛ g2 := (left2_shape d hd I).trans
    (((counitL.compose (AProp.SemanticEq.refl d I g2)).compose unitL).trans
      (((id_comp d hd I g2).compose (AProp.SemanticEq.refl d I (wire 1))).trans (comp_id d hd I g2)))
  have hassoc : conv2 (conv2 f2 m) g2 ≃ₛ conv2 f2 (conv2 m g2) :=
    (assoc2_left_shape d hd I).trans
      (((coassoc.compose (AProp.SemanticEq.refl d I ((f2 ⊗ₐ m) ⊗ₐ g2))).compose assoc).trans
        (assoc2_right_shape d hd I).symm)
  exact hright.symm.trans ((conv2_congr d I (AProp.SemanticEq.refl d I f2) inverseR.symm).trans
    (hassoc.symm.trans ((conv2_congr d I inverseL (AProp.SemanticEq.refl d I g2)).trans hleft)))

include hd in
/-- The source's displayed convolution unit uses parallel nullary operations. -/
theorem source_unit : (u ⊗ₐ v) ⊗ₐ v ≃ₛ e2 := by
  tensor_smc

include hd in
/-- The antipode tensor commutes with the ordered swap by structural naturality. -/
theorem right_naturality : g2 ≃ₛ (s ⊗ₐ s) ≫ₐ crossing 1 1 ≫ₐ m := by
  tensor_smc

end TensorLean.Examples.HopfConvolution
