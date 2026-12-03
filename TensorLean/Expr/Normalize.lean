/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Expr.Eval

/-!
# Prenex tensor lists

`Normal` consists of a spine of summation binders followed by a flat list of abstract
factors and deltas. Multiplication moves sums to the outside, shifting unrelated factors
under each fresh binder. This retains every contraction variable and closed-loop scalar.
All transformations have universal semantic preservation proofs, including for domains
with repeated values.
-/

@[expose] public section

universe u v w

namespace TensorLean.Expr

/-- A multiplicative tensor-list factor; it has no internal sums or products. -/
inductive Factor (G : Type u) (F : Type v) (n : Nat) : Type (max u v) where
  | delta (left right : Var F n)
  | atom (label : G) (lower upper : List (Var F n))
  deriving DecidableEq

namespace Factor

variable {G : Type u} {F : Type v} {F' : Type w} {n m : Nat}

/-- Rename all ports in one factor. -/
def rename (f : Var F n → Var F' m) : Factor G F n → Factor G F' m
  | .delta x y => .delta (f x) (f y)
  | .atom g xs ys => .atom g (xs.map f) (ys.map f)

/-- View a factor as a tensor expression. -/
def toExpr : Factor G F n → Expr G F n
  | .delta x y => .delta x y
  | .atom g xs ys => .atom g xs ys

/-- Interpret a factor using ordered lower and upper port valuations. -/
def eval {A R : Type*} [DecidableEq A] [CommSemiring R]
    (I : G → List A → List A → R) (ρ : Var F n → A) : Factor G F n → R
  | .delta x y => if ρ x = ρ y then 1 else 0
  | .atom g xs ys => I g (xs.map ρ) (ys.map ρ)

@[simp] theorem eval_rename {A R : Type*} [DecidableEq A] [CommSemiring R]
    (I : G → List A → List A → R) (f : Var F n → Var F' m)
    (ρ : Var F' m → A) (a : Factor G F n) :
    (a.rename f).eval I ρ = a.eval I (ρ ∘ f) := by
  cases a <;> simp [rename, eval, List.map_map]

@[simp] theorem eval_toExpr {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R) (ρ : Var F n → A)
    (a : Factor G F n) : Expr.eval d I a.toExpr ρ = a.eval I ρ := by
  cases a <;> rfl

end Factor

/-- A prenex tensor list: all sums precede a product of atomic factors. -/
inductive Normal (G : Type u) (F : Type v) : Nat → Type (max u v) where
  | factors {n} (entries : List (Factor G F n)) : Normal G F n
  | sum {n} (body : Normal G F (n + 1)) : Normal G F n
  deriving DecidableEq

namespace Normal

variable {G : Type u} {F : Type v} {F' : Type w} {n m : Nat}

/-- Capture-avoiding renaming of a prenex tensor list. -/
def rename {n m : Nat} (f : Var F n → Var F' m) : Normal G F n → Normal G F' m
  | .factors fs => .factors (fs.map (Factor.rename f))
  | .sum body => .sum (rename (Var.lift f) body)

/-- Prepend factors, shifting their variables when passing under existing sums. -/
def prepend {n : Nat} (fs : List (Factor G F n)) : Normal G F n → Normal G F n
  | .factors gs => .factors (fs ++ gs)
  | .sum body => .sum (prepend (fs.map (Factor.rename Var.shift)) body)

/-- Multiply prenex lists. All left binders precede all right binders; free port names
and old bound variables are shifted rather than captured. -/
def mul {n : Nat} : Normal G F n → Normal G F n → Normal G F n
  | .factors fs, r => prepend fs r
  | .sum l, r => .sum (mul l (r.rename Var.shift))

/-- Recover the expression represented by a prenex list. -/
def toExpr {n : Nat} : Normal G F n → Expr G F n
  | .factors fs => (fs.map Factor.toExpr).foldr Expr.mul Expr.one
  | .sum body => .sum body.toExpr

/-- Number of summation binders; normalization retains each binder exactly once. -/
def binders {n : Nat} : Normal G F n → Nat
  | .factors _ => 0
  | .sum body => body.binders + 1

/-- Number of atomic factors after flattening multiplication. -/
def factorsCount {n : Nat} : Normal G F n → Nat
  | .factors fs => fs.length
  | .sum body => body.factorsCount

@[simp] theorem binders_rename {n m : Nat} (f : Var F n → Var F' m)
    (e : Normal G F n) : (e.rename f).binders = e.binders := by
  induction e generalizing m with
  | factors fs => rfl
  | sum body h => simp [rename, binders, h]

@[simp] theorem factorsCount_rename {n m : Nat} (f : Var F n → Var F' m)
    (e : Normal G F n) : (e.rename f).factorsCount = e.factorsCount := by
  induction e generalizing m with
  | factors fs => simp [rename, factorsCount]
  | sum body h => simp [rename, factorsCount, h]

@[simp] theorem binders_prepend {n : Nat} (fs : List (Factor G F n))
    (e : Normal G F n) : (prepend fs e).binders = e.binders := by
  induction e with
  | factors gs => rfl
  | sum body h => simp [prepend, binders, h]

@[simp] theorem factorsCount_prepend {n : Nat} (fs : List (Factor G F n))
    (e : Normal G F n) : (prepend fs e).factorsCount = fs.length + e.factorsCount := by
  induction e with
  | factors gs => simp [prepend, factorsCount]
  | sum body h => simp [prepend, factorsCount, h]

@[simp] theorem binders_mul {n : Nat} (e f : Normal G F n) :
    (mul e f).binders = e.binders + f.binders := by
  induction e with
  | factors fs => simp [mul, binders]
  | sum body h => simp [mul, binders, h, Nat.add_right_comm]

@[simp] theorem factorsCount_mul {n : Nat} (e f : Normal G F n) :
    (mul e f).factorsCount = e.factorsCount + f.factorsCount := by
  induction e with
  | factors fs => simp [mul, factorsCount]
  | sum body h => simp [mul, factorsCount, h]

variable {A R : Type*} [DecidableEq A] [CommSemiring R]

/-- Evaluate all binders followed by the flat scalar product. -/
def eval {n : Nat} (d : Domain A) (I : G → List A → List A → R)
    (e : Normal G F n) (ρ : Var F n → A) : R :=
  match e with
  | .factors fs => (fs.map (Factor.eval I ρ)).prod
  | .sum body => d.sum (fun a => eval d I body (Var.extend a ρ))

/-- Renaming transports the valuation for a complete prenex list. -/
theorem eval_rename (d : Domain A) (I : G → List A → List A → R)
    {n m} (e : Normal G F n) (f : Var F n → Var F' m) (ρ : Var F' m → A) :
    eval d I (e.rename f) ρ = eval d I e (ρ ∘ f) := by
  induction e generalizing m with
  | factors fs => simp [rename, eval, List.map_map, Function.comp_def]
  | sum body h =>
      simp only [rename, eval]
      apply d.sum_congr
      intro a _
      rw [h, Var.extend_lift]

/-- Prepending factors multiplies their values by the previous list value. -/
theorem eval_prepend (d : Domain A) (I : G → List A → List A → R)
    {n} (e : Normal G F n) (fs : List (Factor G F n)) (ρ : Var F n → A) :
    eval d I (prepend fs e) ρ = (fs.map (Factor.eval I ρ)).prod * eval d I e ρ := by
  induction e with
  | factors gs => simp [prepend, eval, List.prod_append]
  | sum body h =>
      simp only [prepend, eval]
      calc
        d.sum (fun a => eval d I
            (prepend (fs.map (Factor.rename Var.shift)) body) (Var.extend a ρ)) =
            d.sum (fun a => (fs.map (Factor.eval I ρ)).prod *
              eval d I body (Var.extend a ρ)) := by
          apply d.sum_congr
          intro a _
          rw [h]
          congr 1
          simp only [List.map_map, Function.comp_def, Factor.eval_rename]
          congr 1
          apply List.map_congr_left
          intro f _
          congr 1
          funext v
          exact Var.extend_shift a ρ v
        _ = (fs.map (Factor.eval I ρ)).prod *
            d.sum (fun a => eval d I body (Var.extend a ρ)) := d.mul_sum _ _

/-- Multiplication of prenex lists preserves semantics universally. -/
theorem eval_mul (d : Domain A) (I : G → List A → List A → R)
    {n} (e f : Normal G F n) (ρ : Var F n → A) :
    eval d I (mul e f) ρ = eval d I e ρ * eval d I f ρ := by
  induction e with
  | factors fs => exact eval_prepend d I f fs ρ
  | sum body h =>
      simp only [mul, eval]
      calc
        d.sum (fun a => eval d I (mul body (f.rename Var.shift)) (Var.extend a ρ)) =
            d.sum (fun a => eval d I body (Var.extend a ρ) * eval d I f ρ) := by
          apply d.sum_congr
          intro a _
          rw [h, eval_rename]
          congr 1
          congr 1
          funext v
          exact Var.extend_shift a ρ v
        _ = d.sum (fun a => eval d I body (Var.extend a ρ)) * eval d I f ρ :=
          d.sum_mul _ _

/-- The expression reconstructed from a normal form has the same value. -/
@[simp] theorem eval_toExpr (d : Domain A) (I : G → List A → List A → R)
    {n} (e : Normal G F n) (ρ : Var F n → A) :
    Expr.eval d I e.toExpr ρ = e.eval d I ρ := by
  induction e with
  | factors fs =>
      induction fs with
      | nil => rfl
      | cons f fs h =>
          simpa [toExpr, eval, List.map_cons, List.foldr_cons, Expr.eval] using
            congrArg (fun r => f.eval I ρ * r) h
  | sum body h =>
      simp only [toExpr, Expr.eval, eval]
      exact d.sum_congr (fun a _ => h (Var.extend a ρ))

end Normal

variable {G : Type u} {F : Type v} {n : Nat}

/-- Flatten every product and move every sum to the binder spine. -/
def normalize {n : Nat} : Expr G F n → Normal G F n
  | .one => .factors []
  | .delta x y => .factors [.delta x y]
  | .atom g xs ys => .factors [.atom g xs ys]
  | .mul l r => (normalize l).mul (normalize r)
  | .sum body => .sum (normalize body)

/-- Flattening neither removes nor duplicates any summation binder. -/
@[simp] theorem normalize_binders {n : Nat} (e : Expr G F n) :
    e.normalize.binders = e.sumCount := by
  induction e with
  | one => rfl
  | delta => rfl
  | atom => rfl
  | mul l r hl hr => simp [normalize, sumCount, hl, hr]
  | sum body h => simp [normalize, Normal.binders, sumCount, h]

/-- Flattening retains each tensor/delta factor once. -/
@[simp] theorem normalize_factorsCount {n : Nat} (e : Expr G F n) :
    e.normalize.factorsCount = e.factorCount := by
  induction e with
  | one => rfl
  | delta => rfl
  | atom => rfl
  | mul l r hl hr => simp [normalize, factorCount, hl, hr]
  | sum body h => simp [normalize, Normal.factorsCount, factorCount, h]

/-- Complete prenex normalization preserves the interpretation for all valuations. -/
@[simp] theorem eval_normalize {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    {n} (e : Expr G F n) (ρ : Var F n → A) :
    e.normalize.eval d I ρ = e.eval d I ρ := by
  induction e with
  | one => rfl
  | delta x y => simp [normalize, Normal.eval, Factor.eval, eval]
  | atom g xs ys => simp [normalize, Normal.eval, Factor.eval, eval]
  | mul l r hl hr => simp [normalize, Normal.eval_mul, eval, hl, hr]
  | sum body h =>
      simp only [normalize, Normal.eval, eval]
      exact d.sum_congr (fun a _ => h (Var.extend a ρ))

/-- Normalization followed by reconstruction is a checked expression transformation. -/
theorem normalize_correct {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R) {n} (e : Expr G F n) :
    Equivalent d I e.normalize.toExpr e := by
  intro ρ
  rw [Normal.eval_toExpr, eval_normalize]

end TensorLean.Expr
