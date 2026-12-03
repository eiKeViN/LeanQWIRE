/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

/-!
# Scoped tensor expressions

A tensor expression is a product of abstract tensors and Kronecker deltas, with
finite summation binders. `Var F n` distinguishes named free variables from the
`n` available bound variables. The newest binder has index zero. Scope is part
of the type, so an expression cannot refer to an unavailable bound variable.

Source: TensorRocq `Tensors/Syntax/Definitions.v`. Native finite indices replace
positive-integer encodings and separate well-formedness predicates.
-/

@[expose] public section

universe u v w

namespace TensorLean

/-- Variables available under `n` summation binders. -/
inductive Var (F : Type u) (n : Nat) : Type u where
  | free (name : F)
  | bound (index : Fin n)
  deriving DecidableEq

namespace Var

variable {F : Type u} {F' : Type v} {F'' : Type w} {n m k : Nat}

/-- Weaken a variable when a fresh summation binder is introduced. -/
def shift : Var F n → Var F (n + 1)
  | .free x => .free x
  | .bound i => .bound i.succ

/-- Lift a variable substitution under a binder, retaining the newly bound variable. -/
def lift (f : Var F n → Var F' m) : Var F (n + 1) → Var F' (m + 1)
  | .free x => shift (f (.free x))
  | .bound i => Fin.cases (.bound 0) (fun j => shift (f (.bound j))) i

@[simp] theorem lift_shift (f : Var F n → Var F' m) (x : Var F n) :
    lift f (shift x) = shift (f x) := by
  cases x <;> rfl

@[simp] theorem lift_zero (f : Var F n → Var F' m) :
    lift f (.bound 0) = .bound 0 := rfl

@[simp] theorem lift_id : lift (id : Var F n → Var F n) = id := by
  funext x
  cases x with
  | free x => rfl
  | bound i => exact Fin.cases rfl (fun _ => rfl) i

@[simp] theorem lift_comp (g : Var F' m → Var F'' k) (f : Var F n → Var F' m) :
    lift (g ∘ f) = lift g ∘ lift f := by
  funext x
  cases x with
  | free x => exact (lift_shift g (f (.free x))).symm
  | bound i =>
      refine Fin.cases rfl (fun j => ?_) i
      exact (lift_shift g (f (.bound j))).symm

/-- Substitute `x` for the newest bound variable and remove its binder. -/
def instantiate (x : Var F n) : Var F (n + 1) → Var F n
  | .free y => .free y
  | .bound i => Fin.cases x (fun j => .bound j) i

@[simp] theorem instantiate_shift (x y : Var F n) : instantiate x (shift y) = y := by
  cases y <;> rfl

@[simp] theorem instantiate_zero (x : Var F n) : instantiate x (.bound 0) = x := rfl

/-- Extend a valuation with the value of the newly bound variable. -/
def extend {A : Type v} (a : A) (ρ : Var F n → A) : Var F (n + 1) → A
  | .free x => ρ (.free x)
  | .bound i => Fin.cases a (fun j => ρ (.bound j)) i

@[simp] theorem extend_shift {A : Type v} (a : A) (ρ : Var F n → A) (x : Var F n) :
    extend a ρ (shift x) = ρ x := by
  cases x <;> rfl

@[simp] theorem extend_zero {A : Type v} (a : A) (ρ : Var F n → A) :
    extend a ρ (.bound 0) = a := rfl

@[simp] theorem extend_lift {A : Type w} (a : A) (ρ : Var F' m → A)
    (f : Var F n → Var F' m) : extend a ρ ∘ lift f = extend a (ρ ∘ f) := by
  funext x
  cases x with
  | free x => exact extend_shift a ρ (f (.free x))
  | bound i =>
      refine Fin.cases rfl (fun j => ?_) i
      exact extend_shift a ρ (f (.bound j))

@[simp] theorem extend_instantiate {A : Type v} (ρ : Var F n → A) (x : Var F n) :
    ρ ∘ instantiate x = extend (ρ x) ρ := by
  funext y
  cases y with
  | free y => rfl
  | bound i => exact Fin.cases rfl (fun _ => rfl) i

end Var

/-- A scoped tensor expression with abstract tensor labels `G` and free names `F`.
Ordered lower/upper port lists retain orientation and multiplicity. -/
inductive Expr (G : Type u) (F : Type v) : Nat → Type (max u v) where
  | one {n} : Expr G F n
  | delta {n} (left right : Var F n) : Expr G F n
  | atom {n} (label : G) (lower upper : List (Var F n)) : Expr G F n
  | mul {n} (left right : Expr G F n) : Expr G F n
  | sum {n} (body : Expr G F (n + 1)) : Expr G F n
  deriving DecidableEq

namespace Expr

variable {G : Type u} {F : Type v} {F' : Type w} {n m : Nat}

/-- Simultaneous variable substitution. Under a sum it is lifted to avoid capture. -/
def rename {n m : Nat} (f : Var F n → Var F' m) : Expr G F n → Expr G F' m
  | .one => .one
  | .delta x y => .delta (f x) (f y)
  | .atom g xs ys => .atom g (xs.map f) (ys.map f)
  | .mul l r => .mul (rename f l) (rename f r)
  | .sum body => .sum (rename (Var.lift f) body)

@[simp] theorem rename_id (e : Expr G F n) : e.rename id = e := by
  induction e with
  | one => rfl
  | delta => rfl
  | atom g xs ys => simp [rename]
  | mul l r hl hr => simp [rename, hl, hr]
  | sum body h => simpa [rename] using congrArg Expr.sum h

/-- Composition of simultaneous substitutions, including their lifted binder action. -/
@[simp] theorem rename_comp {F'' : Type*} {n m k : Nat} (e : Expr G F n)
    (f : Var F n → Var F' m) (g : Var F' m → Var F'' k) :
    (e.rename f).rename g = e.rename (g ∘ f) := by
  induction e generalizing m k with
  | one => rfl
  | delta => rfl
  | atom a xs ys => simp [rename, List.map_map]
  | mul l r hl hr => simp only [rename, hl, hr]
  | sum body h => simp only [rename, h, ← Var.lift_comp]

/-- Introduce a fresh binder without capturing any existing variable. -/
def weaken (e : Expr G F n) : Expr G F (n + 1) := e.rename Var.shift

/-- Remove the newest binder by substituting a variable from the surrounding scope. -/
def instantiate (e : Expr G F (n + 1)) (x : Var F n) : Expr G F n :=
  e.rename (Var.instantiate x)

/-- Rename free variables while retaining all bound indices. -/
def renameFree (f : F → F') (e : Expr G F n) : Expr G F' n :=
  e.rename (fun x => match x with | .free y => .free (f y) | .bound i => .bound i)

/-- Weakening followed by instantiation restores the original expression. -/
@[simp] theorem instantiate_weaken (e : Expr G F n) (x : Var F n) :
    e.weaken.instantiate x = e := by
  rw [instantiate, weaken, rename_comp]
  have h : Var.instantiate x ∘ Var.shift = id := by
    funext y
    exact Var.instantiate_shift x y
  rw [h, rename_id]

/-- Number of syntactic summation binders, including binders inside products. -/
def sumCount {n : Nat} : Expr G F n → Nat
  | .one | .delta _ _ | .atom _ _ _ => 0
  | .mul l r => l.sumCount + r.sumCount
  | .sum body => body.sumCount + 1

/-- Number of abstract tensor and delta factors, excluding scalar units. -/
def factorCount {n : Nat} : Expr G F n → Nat
  | .one => 0
  | .delta _ _ | .atom _ _ _ => 1
  | .mul l r => l.factorCount + r.factorCount
  | .sum body => body.factorCount

end Expr
end TensorLean
