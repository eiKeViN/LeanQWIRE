/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Algebra
import TensorLean.Tactic

/-!
# Source Hopf convolution inverse calculations

These calculations hold over an arbitrary commutative scalar semiring and interpretation.
All algebraic equations used below are explicit premises, before a generated quotient
interpretation is instantiated.
-/

-- Serialize certificate elaboration to keep the two source calculations independent.
set_option Elab.async false

@[expose] public section

namespace TensorLean.Examples.HopfAntipode

open TensorLean

abbrev Label := Fin 6
abbrev m : AProp Label 2 1 := Algebra.mul 0
abbrev u : AProp Label 0 1 := Algebra.unit 1
abbrev n : AProp Label 1 2 := Algebra.comul 2
abbrev v : AProp Label 1 0 := Algebra.counit 3
abbrev s : AProp Label 1 1 := .generator 4 1 1
abbrev wire (k : ℕ) : AProp Label k k := Algebra.wire k
abbrev crossing (k l : ℕ) : AProp Label (k + l) (l + k) := Algebra.crossing k l

@[elab_without_expected_type]
abbrev stack {i j k l : ℕ} (f : AProp Label i j) (g : AProp Label k l) :=
  AProp.stack f g

local infixl:70 " ≫ₐ " => AProp.compose
local infixl:80 " ⊗ₐ " => stack

abbrev middle : AProp Label 4 4 := (wire 1 ⊗ₐ crossing 1 1) ⊗ₐ wire 1
abbrev n2 : AProp Label 2 4 := Algebra.comul2 2
abbrev a1 : AProp Label 2 1 := m ≫ₐ s
abbrev a2 : AProp Label 2 1 := crossing 1 1 ≫ₐ (s ⊗ₐ s) ≫ₐ m

variable {A R : Type*} [DecidableEq A] [CommSemiring R]
  (d : Domain A) (hd : d.WellFormed) (I : Label → List A → List A → R)

local notation:50 f:51 " ≃ₛ " g:51 => AProp.SemanticEq d I f g

private theorem comp_assoc {i j k l : ℕ} (f : AProp Label i j)
    (g : AProp Label j k) (h : AProp Label k l) :
    (f ≫ₐ g) ≫ₐ h ≃ₛ f ≫ₐ (g ≫ₐ h) := by
  intro a b _ _
  exact congrFun (congrFun (Tensor.compose_assoc d
    (AProp.eval d I f) (AProp.eval d I g) (AProp.eval d I h)) a) b

include hd in
private theorem id_comp {i j : ℕ} (f : AProp Label i j) : wire i ≫ₐ f ≃ₛ f :=
  Tensor.identity_comp d hd (AProp.eval d I f)

include hd in
private theorem comp_id {i j : ℕ} (f : AProp Label i j) : f ≫ₐ wire j ≃ₛ f :=
  Tensor.comp_identity d hd (AProp.eval d I f)

include hd in
private theorem compose_stack {i j k l p q : ℕ}
    (f : AProp Label i j) (g : AProp Label k l)
    (f' : AProp Label j p) (g' : AProp Label l q) :
    (f ⊗ₐ g) ≫ₐ (f' ⊗ₐ g') ≃ₛ (f ≫ₐ f') ⊗ₐ (g ≫ₐ g') := by
  intro a b _ _
  exact congrFun (congrFun (Tensor.compose_stack d hd
    (AProp.eval d I f) (AProp.eval d I g)
    (AProp.eval d I f') (AProp.eval d I g')) a) b

include hd in
private theorem block_split {i j k l : ℕ} (f : AProp Label i j)
    (g : AProp Label k l) : f ⊗ₐ g ≃ₛ
    (f ⊗ₐ wire k) ≫ₐ (wire j ⊗ₐ g) := by
  exact ((compose_stack d hd I f (wire k) (wire j) g).trans
    ((comp_id d hd I f).stack (id_comp d hd I g))).symm

include hd in
private theorem scalar_output : (v ⊗ₐ v) ≫ₐ u ≃ₛ (u ⊗ₐ v) ⊗ₐ v := by
  tensor_smc

include hd in
/-- The source composite antipode is a left convolution inverse of multiplication. -/
theorem anti_mh_lem1
    (bialg : m ≫ₐ n ≃ₛ (n ⊗ₐ n) ≫ₐ middle ≫ₐ (m ⊗ₐ m))
    (antiL : n ≫ₐ (s ⊗ₐ wire 1) ≫ₐ m ≃ₛ v ≫ₐ u)
    (vcp : m ≫ₐ v ≃ₛ v ⊗ₐ v) :
    n2 ≫ₐ (a1 ⊗ₐ m) ≫ₐ m ≃ₛ (u ⊗ₐ v) ⊗ₐ v := by
  have split : a1 ⊗ₐ m ≃ₛ (m ⊗ₐ m) ≫ₐ (s ⊗ₐ wire 1) :=
    ((AProp.SemanticEq.refl d I a1).stack (comp_id d hd I m).symm).trans
      (compose_stack d hd I m m s (wire 1)).symm
  have first : n2 ≫ₐ (a1 ⊗ₐ m) ≫ₐ m ≃ₛ
      ((m ≫ₐ n) ≫ₐ (s ⊗ₐ wire 1)) ≫ₐ m :=
    (((AProp.SemanticEq.refl d I n2).compose split).compose (.refl d I m)).trans
      (((comp_assoc d I n2 (m ⊗ₐ m) (s ⊗ₐ wire 1)).symm.compose
        (.refl d I m)).trans
        ((bialg.symm.compose (.refl d I (s ⊗ₐ wire 1))).compose (.refl d I m)))
  exact first.trans
    ((((comp_assoc d I m n (s ⊗ₐ wire 1)).compose (.refl d I m)).trans
      (comp_assoc d I m (n ≫ₐ (s ⊗ₐ wire 1)) m)).trans
      (((AProp.SemanticEq.refl d I m).compose antiL).trans
        ((comp_assoc d I m v u).symm.trans
          ((vcp.compose (.refl d I u)).trans (scalar_output d hd I)))))

/-- The four outputs ordered as a₁, b₁, S(b₂), S(a₂). -/
abbrev prepared : AProp Label 2 4 :=
  ((n ⊗ₐ n) ≫ₐ middle ≫ₐ (wire 2 ⊗ₐ crossing 1 1)) ≫ₐ ((wire 2 ⊗ₐ s) ⊗ₐ s)

abbrev product4a : AProp Label 4 1 := (m ⊗ₐ m) ≫ₐ m
abbrev product4b : AProp Label 4 1 :=
  ((wire 1 ⊗ₐ m) ⊗ₐ wire 1) ≫ₐ (wire 1 ⊗ₐ m) ≫ₐ m

include hd in
private theorem product4_start : product4a ≃ₛ
    (wire 2 ⊗ₐ m) ≫ₐ ((m ⊗ₐ wire 1) ≫ₐ m) := by
  tensor_smc

include hd in
private theorem product4_middle :
    (wire 2 ⊗ₐ m) ≫ₐ ((wire 1 ⊗ₐ m) ≫ₐ m) ≃ₛ
    (wire 1 ⊗ₐ ((wire 1 ⊗ₐ m) ≫ₐ m)) ≫ₐ m := by
  tensor_smc

include hd in
private theorem product4_end :
    (wire 1 ⊗ₐ ((m ⊗ₐ wire 1) ≫ₐ m)) ≫ₐ m ≃ₛ product4b := by
  tensor_smc

include hd in
/-- Two ordinary associativity uses expose the middle product among four inputs. -/
private theorem product4_assoc
    (assoc : (m ⊗ₐ wire 1) ≫ₐ m ≃ₛ (wire 1 ⊗ₐ m) ≫ₐ m) :
    product4a ≃ₛ product4b := by
  exact (product4_start d hd I).trans
    (((AProp.SemanticEq.refl d I (wire 2 ⊗ₐ m)).compose assoc).trans
      ((product4_middle d hd I).trans
        ((((AProp.SemanticEq.refl d I (wire 1)).stack assoc.symm).compose
          (.refl d I m)).trans (product4_end d hd I))))

abbrev sandwich (t : AProp Label 1 1) : AProp Label 2 1 :=
  (n ⊗ₐ t) ≫ₐ (wire 1 ⊗ₐ crossing 1 1) ≫ₐ (wire 1 ⊗ₐ (wire 1 ⊗ₐ s)) ≫ₐ
    (wire 1 ⊗ₐ m) ≫ₐ m

abbrev cancelled (t : AProp Label 1 1) : AProp Label 2 1 :=
  (n ⊗ₐ v) ≫ₐ (wire 1 ⊗ₐ s) ≫ₐ (wire 1 ⊗ₐ t) ≫ₐ m

include hd in
private theorem s_layer : wire 2 ⊗ₐ (s ⊗ₐ s) ≃ₛ (wire 2 ⊗ₐ s) ⊗ₐ s := by
  tensor_smc

include hd in
private theorem right_layers :
    ((wire 2 ⊗ₐ crossing 1 1) ≫ₐ ((wire 2 ⊗ₐ s) ⊗ₐ s)) ≫ₐ (m ⊗ₐ m) ≃ₛ
    m ⊗ₐ a2 := by
  tensor_subst ← (s_layer d hd I) at lhs
  apply AProp.SemanticEq.trans
    ((compose_stack d hd I (wire 2) (crossing 1 1) (wire 2) (s ⊗ₐ s)).compose
      (.refl d I (m ⊗ₐ m)))
  tensor_subst (comp_id d hd I (wire 2)) at lhs
  exact (compose_stack d hd I (wire 2) ((crossing 1 1) ≫ₐ (s ⊗ₐ s)) m m).trans
    ((id_comp d hd I m).stack (.refl d I a2))

include hd in
private theorem right_start : n2 ≫ₐ (m ⊗ₐ a2) ≫ₐ m ≃ₛ
    prepared ≫ₐ product4a := by
  tensor_subst ← (right_layers d hd I) at lhs
  intro a b _ _
  simp only [prepared, product4a, n2, Algebra.comul2, middle, stack,
    AProp.eval_compose, Tensor.compose_assoc]

/-- Only the second comultiplication, its two antipodes and its inner product remain
inside this local structural certificate; the other three boxes are factored out. -/
abbrev inner_left : AProp Label 3 3 :=
  (wire 2 ⊗ₐ n) ≫ₐ middle ≫ₐ (wire 2 ⊗ₐ crossing 1 1) ≫ₐ
    ((wire 2 ⊗ₐ s) ⊗ₐ s) ≫ₐ ((wire 1 ⊗ₐ m) ⊗ₐ wire 1)

abbrev inner_right : AProp Label 3 3 :=
  (wire 2 ⊗ₐ (n ≫ₐ (wire 1 ⊗ₐ s) ≫ₐ m)) ≫ₐ
    (wire 1 ⊗ₐ crossing 1 1) ≫ₐ (wire 1 ⊗ₐ (wire 1 ⊗ₐ s))

include hd in
private theorem inner_local : inner_left ≃ₛ inner_right := by
  tensor_smc

include hd in
private theorem right_inner : prepared ≫ₐ product4b ≃ₛ
    sandwich (n ≫ₐ (wire 1 ⊗ₐ s) ≫ₐ m) := by
  tensor_subst (block_split d hd I n n) at lhs
  apply AProp.SemanticEq.trans
    (s := ((n ⊗ₐ wire 1) ≫ₐ inner_left) ≫ₐ (wire 1 ⊗ₐ m) ≫ₐ m)
  · intro a b _ _
    simp only [product4b, inner_left, AProp.eval_compose, Tensor.compose_assoc]
  tensor_subst (inner_local d hd I) at lhs
  tensor_subst (block_split d hd I n (n ≫ₐ (wire 1 ⊗ₐ s) ≫ₐ m)) at rhs
  intro a b _ _
  simp only [inner_right, AProp.eval_compose, Tensor.compose_assoc]

abbrev unit_inner_left : AProp Label 3 2 :=
  (wire 2 ⊗ₐ (v ≫ₐ u)) ≫ₐ (wire 1 ⊗ₐ crossing 1 1) ≫ₐ
    (wire 1 ⊗ₐ (wire 1 ⊗ₐ s)) ≫ₐ (wire 1 ⊗ₐ m)

abbrev unit_inner_right : AProp Label 3 2 :=
  (wire 2 ⊗ₐ v) ≫ₐ (wire 1 ⊗ₐ s) ≫ₐ (wire 1 ⊗ₐ ((u ⊗ₐ wire 1) ≫ₐ m))

include hd in
private theorem unit_local : unit_inner_left ≃ₛ unit_inner_right := by
  tensor_smc

include hd in
private theorem right_unit : sandwich (v ≫ₐ u) ≃ₛ
    cancelled ((u ⊗ₐ wire 1) ≫ₐ m) := by
  tensor_subst (block_split d hd I n (v ≫ₐ u)) at lhs
  apply AProp.SemanticEq.trans
    (s := ((n ⊗ₐ wire 1) ≫ₐ unit_inner_left) ≫ₐ m)
  · intro a b _ _
    simp only [unit_inner_left, AProp.eval_compose, Tensor.compose_assoc]
  tensor_subst (unit_local d hd I) at lhs
  tensor_subst (block_split d hd I n v) at rhs
  intro a b _ _
  simp only [unit_inner_right, AProp.eval_compose, Tensor.compose_assoc]

include hd in
private theorem right_cancelled : cancelled (wire 1) ≃ₛ
    (n ≫ₐ (wire 1 ⊗ₐ s) ≫ₐ m) ⊗ₐ v := by
  tensor_smc

include hd in
private theorem right_output : (v ≫ₐ u) ⊗ₐ v ≃ₛ (u ⊗ₐ v) ⊗ₐ v := by
  tensor_smc

include hd in
/-- Reversed tensor factors of antipodes form the right convolution inverse. -/
theorem anti_hm_lem2
    (assoc : (m ⊗ₐ wire 1) ≫ₐ m ≃ₛ (wire 1 ⊗ₐ m) ≫ₐ m)
    (antiR : n ≫ₐ (wire 1 ⊗ₐ s) ≫ₐ m ≃ₛ v ≫ₐ u)
    (unitL : (u ⊗ₐ wire 1) ≫ₐ m ≃ₛ wire 1) :
    n2 ≫ₐ (m ⊗ₐ a2) ≫ₐ m ≃ₛ (u ⊗ₐ v) ⊗ₐ v := by
  apply AProp.SemanticEq.trans (right_start d hd I)
  apply AProp.SemanticEq.trans
    ((AProp.SemanticEq.refl d I prepared).compose (product4_assoc d hd I assoc))
  apply AProp.SemanticEq.trans (right_inner d hd I)
  tensor_subst antiR at lhs
  apply AProp.SemanticEq.trans (right_unit d hd I)
  tensor_subst unitL at lhs
  apply AProp.SemanticEq.trans (right_cancelled d hd I)
  exact (antiR.stack (.refl d I v)).trans (right_output d hd I)

end TensorLean.Examples.HopfAntipode
