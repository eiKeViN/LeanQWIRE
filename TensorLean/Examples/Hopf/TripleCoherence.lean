/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Hopf.Syntax
public import TensorLean.Tensor.Permutation
import Mathlib.Tactic.FinCases

/-!
# Native coherence for the threefold Hopf multiplication

Wire equivalences act by boundary reindexing. After that action is eliminated, the
three components separate by native tensor interchange. No graph certificate contains
all six multiplication occurrences of an associativity diagram.
-/

@[expose] public section

namespace TensorLean.Examples.Hopf

open TensorLean

local infixl:70 " ≫ₐ " => AProp.compose
local infixl:80 " ⊗ₐ " => stack

private abbrev tripleMul : AProp Label 6 3 := (mul ⊗ₐ mul) ⊗ₐ mul
private abbrev leftAction : AProp Label 3 2 := mul ⊗ₐ wire 1
private abbrev rightAction : AProp Label 3 2 := wire 1 ⊗ₐ mul
private abbrev tripleLeft : AProp Label 9 6 := (leftAction ⊗ₐ leftAction) ⊗ₐ leftAction
private abbrev tripleRight : AProp Label 9 6 := (rightAction ⊗ₐ rightAction) ⊗ₐ rightAction
private abbrev shufflePorts : Fin 6 ≃ Fin 6 :=
  ((Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 3 4)).trans (Equiv.swap 1 2)
private abbrev groupPorts : Fin 9 ≃ Fin 9 :=
  ((Equiv.swap (1 : Fin 9) 3).trans (Equiv.swap 2 6)).trans (Equiv.swap 5 7)
private abbrev leftPorts : Fin 9 ≃ Fin 9 :=
  (((Equiv.swap (4 : Fin 9) 6).trans (Equiv.swap 3 4)).trans
    (Equiv.swap 2 3)).trans (Equiv.swap 5 7)
private abbrev rightPorts : Fin 9 ≃ Fin 9 :=
  (((Equiv.swap (5 : Fin 9) 4).trans (Equiv.swap 6 5)).trans
    (Equiv.swap 2 6)).trans (Equiv.swap 1 3)

private def three {A R : Type*} [Mul R] {i j : ℕ} (f : Tensor A R i j) :
    Tensor A R ((i + i) + i) ((j + j) + j) := Tensor.stack (Tensor.stack f f) f

private theorem block21_11_entry {A R : Type*} [Mul R]
    (f : Tensor A R 2 1) (g : Tensor A R 1 1)
    (a : Boundary A 9) (b : Boundary A 6) :
    Tensor.stack (three f) (three g) a b =
      ((f ![a 0, a 1] ![b 0] * f ![a 2, a 3] ![b 1]) * f ![a 4, a 5] ![b 2]) *
        ((g ![a 6] ![b 3] * g ![a 7] ![b 4]) * g ![a 8] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; fin_cases i <;> rfl

private theorem inter21_11_entry {A R : Type*} [Mul R]
    (f : Tensor A R 2 1) (g : Tensor A R 1 1)
    (a : Boundary A 9) (b : Boundary A 6) :
    three (Tensor.stack f g) a b =
      ((f ![a 0, a 1] ![b 0] * g ![a 2] ![b 1]) * (f ![a 3, a 4] ![b 2] * g ![a 5] ![b 3])) * (f ![a 6, a 7] ![b 4] * g ![a 8] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_))
    (congrArg₂ (· * ·) ?_ ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; fin_cases i <;> rfl

private theorem block11_21_entry {A R : Type*} [Mul R]
    (f : Tensor A R 1 1) (g : Tensor A R 2 1)
    (a : Boundary A 9) (b : Boundary A 6) :
    Tensor.stack (three f) (three g) a b =
      ((f ![a 0] ![b 0] * f ![a 1] ![b 1]) * f ![a 2] ![b 2]) *
        ((g ![a 3, a 4] ![b 3] * g ![a 5, a 6] ![b 4]) * g ![a 7, a 8] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; fin_cases i <;> rfl

private theorem inter11_21_entry {A R : Type*} [Mul R]
    (f : Tensor A R 1 1) (g : Tensor A R 2 1)
    (a : Boundary A 9) (b : Boundary A 6) :
    three (Tensor.stack f g) a b =
      ((f ![a 0] ![b 0] * g ![a 1, a 2] ![b 1]) * (f ![a 3] ![b 2] * g ![a 4, a 5] ![b 3])) * (f ![a 6] ![b 4] * g ![a 7, a 8] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_))
    (congrArg₂ (· * ·) ?_ ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; fin_cases i <;> rfl

private theorem block01_11_entry {A R : Type*} [Mul R]
    (f : Tensor A R 0 1) (g : Tensor A R 1 1)
    (a : Boundary A 3) (b : Boundary A 6) :
    Tensor.stack (three f) (three g) a b =
      ((f ![] ![b 0] * f ![] ![b 1]) * f ![] ![b 2]) *
        ((g ![a 0] ![b 3] * g ![a 1] ![b 4]) * g ![a 2] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; first | exact Fin.elim0 i | (fin_cases i; rfl)

private theorem inter01_11_entry {A R : Type*} [Mul R]
    (f : Tensor A R 0 1) (g : Tensor A R 1 1)
    (a : Boundary A 3) (b : Boundary A 6) :
    three (Tensor.stack f g) a b =
      ((f ![] ![b 0] * g ![a 0] ![b 1]) * (f ![] ![b 2] * g ![a 1] ![b 3])) * (f ![] ![b 4] * g ![a 2] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_))
    (congrArg₂ (· * ·) ?_ ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; first | exact Fin.elim0 i | (fin_cases i; rfl)

private theorem block11_01_entry {A R : Type*} [Mul R]
    (f : Tensor A R 1 1) (g : Tensor A R 0 1)
    (a : Boundary A 3) (b : Boundary A 6) :
    Tensor.stack (three f) (three g) a b =
      ((f ![a 0] ![b 0] * f ![a 1] ![b 1]) * f ![a 2] ![b 2]) *
        ((g ![] ![b 3] * g ![] ![b 4]) * g ![] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; first | exact Fin.elim0 i | (fin_cases i; rfl)

private theorem inter11_01_entry {A R : Type*} [Mul R]
    (f : Tensor A R 1 1) (g : Tensor A R 0 1)
    (a : Boundary A 3) (b : Boundary A 6) :
    three (Tensor.stack f g) a b =
      ((f ![a 0] ![b 0] * g ![] ![b 1]) * (f ![a 1] ![b 2] * g ![] ![b 3])) * (f ![a 2] ![b 4] * g ![] ![b 5]) := by
  simp only [three, Tensor.stack]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_))
    (congrArg₂ (· * ·) ?_ ?_)
  all_goals first | apply congrArg₂ f | apply congrArg₂ g
  all_goals funext i; first | exact Fin.elim0 i | (fin_cases i; rfl)

variable {A R : Type*} [DecidableEq A] [CommSemiring R]
  (d : Domain A) (hd : d.WellFormed) (I : Label → List A → List A → R)

local notation:50 f:51 " ≃ₛ " g:51 => AProp.SemanticEq d I f g

private theorem three_identity :
    three (Tensor.identity 1) = (Tensor.identity 3 : Tensor A R 3 3) := by
  change Tensor.stack (Tensor.stack (Tensor.identity 1) (Tensor.identity 1))
    (Tensor.identity 1) = _
  rw [Tensor.stack_identity, Tensor.stack_identity]

local instance semanticEqTrans {i j : ℕ} :
    Trans (AProp.SemanticEq (n := i) (m := j) d I)
      (AProp.SemanticEq (n := i) (m := j) d I)
      (AProp.SemanticEq (n := i) (m := j) d I) where
  trans h₁ h₂ := h₁.trans h₂

private theorem comp_assoc {i j k l : ℕ} (f : AProp Label i j)
    (g : AProp Label j k) (h : AProp Label k l) :
    (f ≫ₐ g) ≫ₐ h ≃ₛ f ≫ₐ (g ≫ₐ h) := by
  intro a b _ _
  exact congrFun (congrFun (Tensor.compose_assoc d (AProp.eval d I f)
    (AProp.eval d I g) (AProp.eval d I h)) a) b

include hd in
private theorem id_comp {i j : ℕ} (f : AProp Label i j) : wire i ≫ₐ f ≃ₛ f :=
  Tensor.identity_comp d hd (AProp.eval d I f)

include hd in
private theorem interchange {i j k l r t : ℕ} (f : AProp Label i j)
    (g : AProp Label k l) (f' : AProp Label j r) (g' : AProp Label l t) :
    (f ⊗ₐ g) ≫ₐ (f' ⊗ₐ g') ≃ₛ (f ≫ₐ f') ⊗ₐ (g ≫ₐ g') := by
  intro a b _ _
  exact congrFun (congrFun (Tensor.compose_stack d hd (AProp.eval d I f)
    (AProp.eval d I g) (AProp.eval d I f') (AProp.eval d I g')) a) b

include hd in
private theorem left_naturality : (tripleMul ⊗ₐ wire 3) ≫ₐ shuffle3 ≃ₛ
    (.permutation leftPorts) ≫ₐ tripleLeft := by
  intro a b ha hb
  change Tensor.compose d
    (Tensor.stack (AProp.eval d I tripleMul) (Tensor.identity 3))
    (Tensor.permutation shufflePorts) a b =
    Tensor.compose d (Tensor.permutation leftPorts) (AProp.eval d I tripleLeft) a b
  calc
    _ = Tensor.stack (AProp.eval d I tripleMul) (Tensor.identity 3)
        a (b ∘ shufflePorts) :=
      Tensor.compose_permutation d hd
        (Tensor.stack (AProp.eval d I tripleMul) (Tensor.identity 3)) shufflePorts a b ha hb
    _ = AProp.eval d I tripleLeft (a ∘ leftPorts.symm) b := by
      let f := AProp.eval d I mul
      let g : Tensor A R 1 1 := Tensor.identity 1
      change Tensor.stack (three f) (Tensor.identity 3) a (b ∘ shufflePorts) =
        three (Tensor.stack f g) (a ∘ leftPorts.symm) b
      rw [← three_identity, block21_11_entry, inter21_11_entry]
      change ((f ![a 0, a 1] ![b 0] * f ![a 2, a 3] ![b 2]) * f ![a 4, a 5] ![b 4]) *
        ((g ![a 6] ![b 1] * g ![a 7] ![b 3]) * g ![a 8] ![b 5]) =
        ((f ![a 0, a 1] ![b 0] * g ![a 6] ![b 1]) * (f ![a 2, a 3] ![b 2] * g ![a 7] ![b 3])) * (f ![a 4, a 5] ![b 4] * g ![a 8] ![b 5])
      ac_rfl
    _ = _ := (Tensor.permutation_compose d hd leftPorts
      (AProp.eval d I tripleLeft) a b ha hb).symm

include hd in
private theorem right_naturality : (wire 3 ⊗ₐ tripleMul) ≫ₐ shuffle3 ≃ₛ
    (.permutation rightPorts) ≫ₐ tripleRight := by
  intro a b ha hb
  change Tensor.compose d
    (Tensor.stack (Tensor.identity 3) (AProp.eval d I tripleMul))
    (Tensor.permutation shufflePorts) a b =
    Tensor.compose d (Tensor.permutation rightPorts) (AProp.eval d I tripleRight) a b
  calc
    _ = Tensor.stack (Tensor.identity 3) (AProp.eval d I tripleMul)
        a (b ∘ shufflePorts) :=
      Tensor.compose_permutation d hd
        (Tensor.stack (Tensor.identity 3) (AProp.eval d I tripleMul)) shufflePorts a b ha hb
    _ = AProp.eval d I tripleRight (a ∘ rightPorts.symm) b := by
      let f := AProp.eval d I mul
      let g : Tensor A R 1 1 := Tensor.identity 1
      change Tensor.stack (Tensor.identity 3) (three f) a (b ∘ shufflePorts) =
        three (Tensor.stack g f) (a ∘ rightPorts.symm) b
      rw [← three_identity, block11_21_entry, inter11_21_entry]
      change ((g ![a 0] ![b 0] * g ![a 1] ![b 2]) * g ![a 2] ![b 4]) *
        ((f ![a 3, a 4] ![b 1] * f ![a 5, a 6] ![b 3]) * f ![a 7, a 8] ![b 5]) =
        ((g ![a 0] ![b 0] * f ![a 3, a 4] ![b 1]) * (g ![a 1] ![b 2] * f ![a 5, a 6] ![b 3])) * (g ![a 2] ![b 4] * f ![a 7, a 8] ![b 5])
      ac_rfl
    _ = _ := (Tensor.permutation_compose d hd rightPorts
      (AProp.eval d I tripleRight) a b ha hb).symm

private theorem left_ports_comp :
    (Tensor.blockSumEquiv shufflePorts (Equiv.refl (Fin 3))).trans leftPorts =
      groupPorts := by
  ext i
  fin_cases i <;> decide

private theorem right_ports_comp :
    (Tensor.blockSumEquiv (Equiv.refl (Fin 3)) shufflePorts).trans rightPorts =
      groupPorts := by
  ext i
  fin_cases i <;> decide

include hd in
private theorem left_prefix : (shuffle3 ⊗ₐ wire 3) ≫ₐ (.permutation leftPorts) ≃ₛ
    groupTriples := by
  intro a b ha hb
  change Tensor.compose d (Tensor.stack (Tensor.permutation shufflePorts)
    (Tensor.identity 3)) (Tensor.permutation leftPorts) a b = _
  rw [Tensor.identity_eq_permutation, Tensor.stack_permutation]
  simpa only [left_ports_comp, groupTriples, AProp.eval_permutation, groupPorts] using Tensor.permutation_comp (R := R) d hd
    (Tensor.blockSumEquiv shufflePorts (Equiv.refl (Fin 3))) leftPorts a b ha hb

include hd in
private theorem right_prefix : (wire 3 ⊗ₐ shuffle3) ≫ₐ (.permutation rightPorts) ≃ₛ
    groupTriples := by
  intro a b ha hb
  change Tensor.compose d (Tensor.stack (Tensor.identity 3)
    (Tensor.permutation shufflePorts)) (Tensor.permutation rightPorts) a b = _
  rw [Tensor.identity_eq_permutation, Tensor.stack_permutation]
  simpa only [right_ports_comp, groupTriples, AProp.eval_permutation, groupPorts] using Tensor.permutation_comp (R := R) d hd
    (Tensor.blockSumEquiv (Equiv.refl (Fin 3)) shufflePorts) rightPorts a b ha hb

include hd in
private theorem triple_interchange {i : ℕ} (h : AProp Label i 2) :
    ((h ⊗ₐ h) ⊗ₐ h) ≫ₐ tripleMul ≃ₛ ((h ≫ₐ mul) ⊗ₐ (h ≫ₐ mul)) ⊗ₐ (h ≫ₐ mul) :=
  (interchange d hd I (h ⊗ₐ h) h (mul ⊗ₐ mul) mul).trans
    ((interchange d hd I h h mul mul).stack (AProp.SemanticEq.refl d I (h ≫ₐ mul)))

include hd in
/-- Threefold left multiplication separates into its three one-wire components. -/
theorem mul3_left_coherence : (mul3 ⊗ₐ wire 3) ≫ₐ mul3 ≃ₛ
    groupTriples ≫ₐ ((((mul ⊗ₐ wire 1) ≫ₐ mul) ⊗ₐ
      ((mul ⊗ₐ wire 1) ≫ₐ mul)) ⊗ₐ ((mul ⊗ₐ wire 1) ≫ₐ mul)) := by
  have hexpand : (shuffle3 ⊗ₐ wire 3) ≫ₐ (tripleMul ⊗ₐ wire 3) ≃ₛ
      mul3 ⊗ₐ wire 3 :=
    (interchange d hd I shuffle3 (wire 3) tripleMul (wire 3)).trans
      ((AProp.SemanticEq.refl d I mul3).stack (id_comp d hd I (wire 3)))
  calc
    _ ≃ₛ ((shuffle3 ⊗ₐ wire 3) ≫ₐ (tripleMul ⊗ₐ wire 3)) ≫ₐ
        (shuffle3 ≫ₐ tripleMul) := hexpand.symm.compose (AProp.SemanticEq.refl d I mul3)
    _ ≃ₛ (shuffle3 ⊗ₐ wire 3) ≫ₐ
        (((tripleMul ⊗ₐ wire 3) ≫ₐ shuffle3) ≫ₐ tripleMul) := by
      intro a b _ _
      simp only [AProp.eval_compose, Tensor.compose_assoc]
    _ ≃ₛ (shuffle3 ⊗ₐ wire 3) ≫ₐ
        (((.permutation leftPorts) ≫ₐ tripleLeft) ≫ₐ tripleMul) :=
      (AProp.SemanticEq.refl d I (shuffle3 ⊗ₐ wire 3)).compose
        ((left_naturality d hd I).compose (AProp.SemanticEq.refl d I tripleMul))
    _ ≃ₛ ((shuffle3 ⊗ₐ wire 3) ≫ₐ (.permutation leftPorts)) ≫ₐ
        (tripleLeft ≫ₐ tripleMul) := by
      intro a b _ _
      simp only [AProp.eval_compose, Tensor.compose_assoc]
    _ ≃ₛ groupTriples ≫ₐ (tripleLeft ≫ₐ tripleMul) :=
      (left_prefix d hd I).compose (AProp.SemanticEq.refl d I (tripleLeft ≫ₐ tripleMul))
    _ ≃ₛ _ := (AProp.SemanticEq.refl d I groupTriples).compose (triple_interchange d hd I leftAction)

include hd in
/-- Threefold right multiplication separates into its three one-wire components. -/
theorem mul3_right_coherence : (wire 3 ⊗ₐ mul3) ≫ₐ mul3 ≃ₛ
    groupTriples ≫ₐ ((((wire 1 ⊗ₐ mul) ≫ₐ mul) ⊗ₐ
      ((wire 1 ⊗ₐ mul) ≫ₐ mul)) ⊗ₐ ((wire 1 ⊗ₐ mul) ≫ₐ mul)) := by
  have hexpand : (wire 3 ⊗ₐ shuffle3) ≫ₐ (wire 3 ⊗ₐ tripleMul) ≃ₛ
      wire 3 ⊗ₐ mul3 :=
    (interchange d hd I (wire 3) shuffle3 (wire 3) tripleMul).trans
      ((id_comp d hd I (wire 3)).stack (AProp.SemanticEq.refl d I mul3))
  calc
    _ ≃ₛ ((wire 3 ⊗ₐ shuffle3) ≫ₐ (wire 3 ⊗ₐ tripleMul)) ≫ₐ
        (shuffle3 ≫ₐ tripleMul) := hexpand.symm.compose (AProp.SemanticEq.refl d I mul3)
    _ ≃ₛ (wire 3 ⊗ₐ shuffle3) ≫ₐ
        (((wire 3 ⊗ₐ tripleMul) ≫ₐ shuffle3) ≫ₐ tripleMul) := by
      intro a b _ _
      simp only [AProp.eval_compose, Tensor.compose_assoc]
    _ ≃ₛ (wire 3 ⊗ₐ shuffle3) ≫ₐ
        (((.permutation rightPorts) ≫ₐ tripleRight) ≫ₐ tripleMul) :=
      (AProp.SemanticEq.refl d I (wire 3 ⊗ₐ shuffle3)).compose
        ((right_naturality d hd I).compose (AProp.SemanticEq.refl d I tripleMul))
    _ ≃ₛ ((wire 3 ⊗ₐ shuffle3) ≫ₐ (.permutation rightPorts)) ≫ₐ
        (tripleRight ≫ₐ tripleMul) := by
      intro a b _ _
      simp only [AProp.eval_compose, Tensor.compose_assoc]
    _ ≃ₛ groupTriples ≫ₐ (tripleRight ≫ₐ tripleMul) :=
      (right_prefix d hd I).compose (AProp.SemanticEq.refl d I (tripleRight ≫ₐ tripleMul))
    _ ≃ₛ _ := (AProp.SemanticEq.refl d I groupTriples).compose (triple_interchange d hd I rightAction)

include hd in
private theorem unitL_shuffle : (unit3 ⊗ₐ wire 3) ≫ₐ shuffle3 ≃ₛ
    ((unit ⊗ₐ wire 1) ⊗ₐ (unit ⊗ₐ wire 1)) ⊗ₐ (unit ⊗ₐ wire 1) := by
  intro a b ha hb
  change Tensor.compose d (Tensor.stack (AProp.eval d I unit3) (Tensor.identity 3))
    (Tensor.permutation shufflePorts) a b =
    AProp.eval d I (((unit ⊗ₐ wire 1) ⊗ₐ (unit ⊗ₐ wire 1)) ⊗ₐ (unit ⊗ₐ wire 1)) a b
  calc
    _ = Tensor.stack (AProp.eval d I unit3) (Tensor.identity 3)
        a (b ∘ shufflePorts) :=
      Tensor.compose_permutation d hd
        (Tensor.stack (AProp.eval d I unit3) (Tensor.identity 3)) shufflePorts a b ha hb
    _ = _ := by
      let f := AProp.eval d I unit
      let g : Tensor A R 1 1 := Tensor.identity 1
      change Tensor.stack (three f) (Tensor.identity 3) a (b ∘ shufflePorts) =
        three (Tensor.stack f g) a b
      rw [← three_identity, block01_11_entry, inter01_11_entry]
      change ((f ![] ![b 0] * f ![] ![b 2]) * f ![] ![b 4]) *
        ((g ![a 0] ![b 1] * g ![a 1] ![b 3]) * g ![a 2] ![b 5]) =
        ((f ![] ![b 0] * g ![a 0] ![b 1]) * (f ![] ![b 2] * g ![a 1] ![b 3])) * (f ![] ![b 4] * g ![a 2] ![b 5])
      ac_rfl

include hd in
private theorem unitR_shuffle : (wire 3 ⊗ₐ unit3) ≫ₐ shuffle3 ≃ₛ
    ((wire 1 ⊗ₐ unit) ⊗ₐ (wire 1 ⊗ₐ unit)) ⊗ₐ (wire 1 ⊗ₐ unit) := by
  intro a b ha hb
  change Tensor.compose d (Tensor.stack (Tensor.identity 3) (AProp.eval d I unit3))
    (Tensor.permutation shufflePorts) a b =
    AProp.eval d I (((wire 1 ⊗ₐ unit) ⊗ₐ (wire 1 ⊗ₐ unit)) ⊗ₐ (wire 1 ⊗ₐ unit)) a b
  calc
    _ = Tensor.stack (Tensor.identity 3) (AProp.eval d I unit3)
        a (b ∘ shufflePorts) :=
      Tensor.compose_permutation d hd
        (Tensor.stack (Tensor.identity 3) (AProp.eval d I unit3)) shufflePorts a b ha hb
    _ = _ := by
      let f := AProp.eval d I unit
      let g : Tensor A R 1 1 := Tensor.identity 1
      change Tensor.stack (Tensor.identity 3) (three f) a (b ∘ shufflePorts) =
        three (Tensor.stack g f) a b
      rw [← three_identity, block11_01_entry, inter11_01_entry]
      change ((g ![a 0] ![b 0] * g ![a 1] ![b 2]) * g ![a 2] ![b 4]) *
        ((f ![] ![b 1] * f ![] ![b 3]) * f ![] ![b 5]) =
        ((g ![a 0] ![b 0] * f ![] ![b 1]) * (g ![a 1] ![b 2] * f ![] ![b 3])) * (g ![a 2] ![b 4] * f ![] ![b 5])
      ac_rfl

include hd in
/-- Threefold units reduce to three independent left unit diagrams. -/
theorem unitL3_coherence : (unit3 ⊗ₐ wire 3) ≫ₐ mul3 ≃ₛ
    ((((unit ⊗ₐ wire 1) ≫ₐ mul) ⊗ₐ ((unit ⊗ₐ wire 1) ≫ₐ mul)) ⊗ₐ
      ((unit ⊗ₐ wire 1) ≫ₐ mul)) := by
  exact (comp_assoc d I (unit3 ⊗ₐ wire 3) shuffle3 tripleMul).symm.trans
    (((unitL_shuffle d hd I).compose (AProp.SemanticEq.refl d I tripleMul)).trans
      (triple_interchange d hd I (unit ⊗ₐ wire 1)))

include hd in
/-- Threefold units reduce to three independent right unit diagrams. -/
theorem unitR3_coherence : (wire 3 ⊗ₐ unit3) ≫ₐ mul3 ≃ₛ
    ((((wire 1 ⊗ₐ unit) ≫ₐ mul) ⊗ₐ ((wire 1 ⊗ₐ unit) ≫ₐ mul)) ⊗ₐ
      ((wire 1 ⊗ₐ unit) ≫ₐ mul)) := by
  exact (comp_assoc d I (wire 3 ⊗ₐ unit3) shuffle3 tripleMul).symm.trans
    (((unitR_shuffle d hd I).compose (AProp.SemanticEq.refl d I tripleMul)).trans
      (triple_interchange d hd I (wire 1 ⊗ₐ unit)))

end TensorLean.Examples.Hopf
