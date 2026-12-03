/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Domain
public import TensorLean.Expr.Syntax

/-!
# Tensor-expression semantics

The finite summation domain is explicit and may be a proper subset of an infinite carrier.
Raw duplicate entries contribute repeatedly. Abstract tensors receive ordered input/output
lists, so repeated indices and port order remain semantically relevant.
-/

@[expose] public section

universe u v w

namespace TensorLean.Expr

variable {G : Type u} {F : Type v} {F' : Type w} {A R : Type*}
variable [DecidableEq A] [CommSemiring R]

/-- Interpret an expression in a selected summation domain and variable valuation. -/
def eval {n : Nat} (d : Domain A) (I : G → List A → List A → R)
    (e : Expr G F n) (ρ : Var F n → A) : R :=
  match e with
  | .one => 1
  | .delta x y => if ρ x = ρ y then 1 else 0
  | .atom g xs ys => I g (xs.map ρ) (ys.map ρ)
  | .mul l r => eval d I l ρ * eval d I r ρ
  | .sum body => d.sum (fun a => eval d I body (Var.extend a ρ))

@[simp] theorem eval_one (d : Domain A) (I : G → List A → List A → R)
    {n} (ρ : Var F n → A) : eval d I .one ρ = 1 := rfl

@[simp] theorem eval_delta (d : Domain A) (I : G → List A → List A → R)
    {n} (ρ : Var F n → A) (x y : Var F n) :
    eval d I (.delta x y) ρ = if ρ x = ρ y then 1 else 0 := rfl

@[simp] theorem eval_mul (d : Domain A) (I : G → List A → List A → R)
    {n} (ρ : Var F n → A) (e f : Expr G F n) :
    eval d I (.mul e f) ρ = eval d I e ρ * eval d I f ρ := rfl

/-- Substitution transports the valuation, including under arbitrarily nested binders. -/
theorem eval_rename (d : Domain A) (I : G → List A → List A → R)
    {n m} (e : Expr G F n) (f : Var F n → Var F' m) (ρ : Var F' m → A) :
    eval d I (e.rename f) ρ = eval d I e (ρ ∘ f) := by
  induction e generalizing m with
  | one => rfl
  | delta x y => rfl
  | atom g xs ys => simp [rename, eval, List.map_map]
  | mul l r hl hr => simp only [rename, eval_mul, hl, hr]
  | sum body h =>
      simp only [rename, eval]
      apply d.sum_congr
      intro a _
      rw [h]
      congr 1
      exact Var.extend_lift a ρ f

@[simp] theorem eval_weaken (d : Domain A) (I : G → List A → List A → R)
    {n} (e : Expr G F n) (ρ : Var F n → A) (a : A) :
    eval d I e.weaken (Var.extend a ρ) = eval d I e ρ := by
  rw [weaken, eval_rename]
  congr 1
  funext v
  exact Var.extend_shift a ρ v

@[simp] theorem eval_instantiate (d : Domain A) (I : G → List A → List A → R)
    {n} (e : Expr G F (n + 1)) (ρ : Var F n → A) (x : Var F n) :
    eval d I (e.instantiate x) ρ = eval d I e (Var.extend (ρ x) ρ) := by
  rw [instantiate, eval_rename, Var.extend_instantiate]

/-- Scalar equality in a fixed interpretation, for every valuation of available variables. -/
def Equivalent (d : Domain A) (I : G → List A → List A → R)
    {n} (e f : Expr G F n) : Prop := ∀ ρ, eval d I e ρ = eval d I f ρ

/-- Moving a factor independent of a new variable outside a sum is sound even with duplicates. -/
theorem eval_sum_mul_weaken (d : Domain A) (I : G → List A → List A → R)
    {n} (e : Expr G F (n + 1)) (f : Expr G F n) (ρ : Var F n → A) :
    eval d I (.sum (.mul e f.weaken)) ρ = eval d I (.sum e) ρ * eval d I f ρ := by
  simp only [eval, eval_weaken]
  exact d.sum_mul _ _

/-- The symmetric form of `eval_sum_mul_weaken`. -/
theorem eval_sum_weaken_mul (d : Domain A) (I : G → List A → List A → R)
    {n} (e : Expr G F n) (f : Expr G F (n + 1)) (ρ : Var F n → A) :
    eval d I (.sum (.mul e.weaken f)) ρ = eval d I e ρ * eval d I (.sum f) ρ := by
  simp only [eval, eval_weaken]
  exact d.mul_sum _ _

end TensorLean.Expr
