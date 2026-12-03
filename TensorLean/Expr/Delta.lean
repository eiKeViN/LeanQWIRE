/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Expr.Eval

/-!
# Checked delta simplification and contraction

Recursive simplification removes scalar units and reflexive deltas without removing sums.
`contractBoundLeft` and `contractBoundRight` remove a delta-constrained summation variable
by capture-free substitution. Their correctness requires a duplicate-free domain and a
supported replacement value; both conditions are essential.
-/

@[expose] public section

universe u v

namespace TensorLean.Expr

variable {G : Type u} {F : Type v} {n : Nat}

/-- Multiplication with explicit scalar units removed. -/
def smartMul (e f : Expr G F n) : Expr G F n :=
  match e, f with
  | .one, f => f
  | e, .one => e
  | e, f => .mul e f

/-- Simplify reflexive deltas and multiplicative units recursively, retaining all binders. -/
def simplify [DecidableEq F] {n : Nat} : Expr G F n → Expr G F n
  | .one => .one
  | .delta x y => if x = y then .one else .delta x y
  | .atom g xs ys => .atom g xs ys
  | .mul l r => smartMul (simplify l) (simplify r)
  | .sum body => .sum (simplify body)

/-- The result of contracting a newest-bound delta against the surrounding variable `x`.
The source shape is `sum (delta (bound 0) (shift x) * e)`. -/
def contractBoundLeft (e : Expr G F (n + 1)) (x : Var F n) : Expr G F n :=
  e.instantiate x

/-- The same substitution for a delta occurring on the right of the body. -/
def contractBoundRight (e : Expr G F (n + 1)) (x : Var F n) : Expr G F n :=
  e.instantiate x

/-- Invert weakening when a variable does not refer to the newest binder. -/
def unshift : Var F (n + 1) → Option (Var F n)
  | .free x => some (.free x)
  | .bound i => Fin.cases none (fun j => some (.bound j)) i

/-- The syntactic check for absence of the newest variable is exact. -/
theorem shift_of_unshift {y : Var F (n + 1)} {x : Var F n}
    (h : unshift y = some x) : Var.shift x = y := by
  cases y with
  | free f =>
      simp only [unshift, Option.some.injEq] at h
      subst x
      rfl
  | bound i =>
      cases i using Fin.cases with
      | zero => simp [unshift] at h
      | succ j =>
          simp only [unshift, Fin.cases_succ, Option.some.injEq] at h
          subst x
          rfl

/-- Automatically contract a leading delta constraining the newest summed variable.
A reflexive newest-bound delta is retained: removing that sum would lose a loop scalar. -/
def contractHead [DecidableEq F] (body : Expr G F (n + 1)) : Expr G F n :=
  match body with
  | .delta x y =>
      if x = .bound 0 then
        match unshift y with
        | some _ => .one
        | none => .sum body
      else .sum body
  | .mul (.delta x y) e =>
      if x = .bound 0 then
        match unshift y with
        | some v => e.instantiate v
        | none => .sum body
      else .sum body
  | _ => .sum body

/-- Recursive supported simplification, including automatic local binder contraction.
Normalization can first expose a delta as the leading factor of a prenex tensor list. -/
def simplifySupported [DecidableEq F] {n : Nat} : Expr G F n → Expr G F n
  | .one => .one
  | .delta x y => if x = y then .one else .delta x y
  | .atom g xs ys => .atom g xs ys
  | .mul l r => smartMul (simplifySupported l) (simplifySupported r)
  | .sum body => contractHead (simplifySupported body)

variable {A R : Type*} [DecidableEq A] [CommSemiring R]

@[simp] theorem eval_smartMul (d : Domain A) (I : G → List A → List A → R)
    (e f : Expr G F n) (ρ : Var F n → A) :
    eval d I (smartMul e f) ρ = eval d I e ρ * eval d I f ρ := by
  cases e <;> cases f <;> simp [smartMul, eval]

/-- Recursive simplification is sound for every raw domain, including duplicate entries. -/
@[simp] theorem eval_simplify [DecidableEq F] (d : Domain A)
    (I : G → List A → List A → R) {n} (e : Expr G F n) (ρ : Var F n → A) :
    eval d I e.simplify ρ = eval d I e ρ := by
  induction e with
  | one => rfl
  | delta x y =>
      by_cases h : x = y
      · simp [simplify, h, eval]
      · simp [simplify, h]
  | atom => rfl
  | mul l r hl hr => simp only [simplify, eval_smartMul, hl, hr, eval_mul]
  | sum body h =>
      simp only [simplify, eval]
      exact d.sum_congr (fun a _ => h (Var.extend a ρ))

/-- Removing a constrained binder preserves semantics when its replacement lies in the
selected domain and is counted exactly once. -/
theorem eval_contractBoundLeft (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (e : Expr G F (n + 1))
    (x : Var F n) (ρ : Var F n → A) (hx : d.Supported (ρ x)) :
    eval d I (.sum (.mul (.delta (.bound 0) (Var.shift x)) e)) ρ =
      eval d I (e.contractBoundLeft x) ρ := by
  rw [contractBoundLeft, eval_instantiate]
  change d.sum (fun a =>
    (if Var.extend a ρ (.bound 0) = Var.extend a ρ (Var.shift x) then 1 else 0) *
      eval d I e (Var.extend a ρ)) = _
  simp only [Var.extend_zero, Var.extend_shift]
  calc
    d.sum (fun a => (if a = ρ x then 1 else 0) * eval d I e (Var.extend a ρ)) =
        d.sum (fun a => if a = ρ x then eval d I e (Var.extend a ρ) else 0) := by
      apply d.sum_congr
      intro a _
      split <;> simp_all
    _ = eval d I e (Var.extend (ρ x) ρ) := d.sum_ite_eq hd (ρ x) hx _

/-- Right-sided delta contraction, with the same necessary domain assumptions. -/
theorem eval_contractBoundRight (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (e : Expr G F (n + 1))
    (x : Var F n) (ρ : Var F n → A) (hx : d.Supported (ρ x)) :
    eval d I (.sum (.mul e (.delta (.bound 0) (Var.shift x)))) ρ =
      eval d I (e.contractBoundRight x) ρ := by
  have h := eval_contractBoundLeft d hd I e x ρ hx
  simpa only [contractBoundLeft, contractBoundRight, eval, mul_comm] using h

/-- The automatically recognized local delta contraction has the advertised semantics. -/
theorem eval_contractHead [DecidableEq F] (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (body : Expr G F (n + 1))
    (ρ : Var F n → A) (hρ : ∀ x, d.Supported (ρ x)) :
    eval d I (contractHead body) ρ = eval d I (.sum body) ρ := by
  cases body with
  | one => rfl
  | delta x y =>
      by_cases hx : x = .bound 0
      · subst x
        cases hy : unshift y with
        | none => simp [contractHead, hy]
        | some v =>
            have heq := shift_of_unshift hy
            subst y
            simpa [contractHead, hy, contractBoundLeft, instantiate, rename, eval] using
              (eval_contractBoundLeft d hd I .one v ρ (hρ v)).symm
      · simp [contractHead, hx]
  | atom => rfl
  | sum => rfl
  | mul l r =>
      cases l with
      | one => rfl
      | atom => rfl
      | mul => rfl
      | sum => rfl
      | delta x y =>
          by_cases hx : x = .bound 0
          · subst x
            cases hy : unshift y with
            | none => simp [contractHead, hy]
            | some v =>
                have heq := shift_of_unshift hy
                subst y
                simpa [contractHead, hy, contractBoundLeft] using
                  (eval_contractBoundLeft d hd I r v ρ (hρ v)).symm
          · simp [contractHead, hx]

omit [DecidableEq A] in
/-- Extending a supported valuation by a selected summation value remains supported. -/
theorem extend_supported (d : Domain A) {n : Nat} (ρ : Var F n → A)
    (hρ : ∀ x, d.Supported (ρ x)) (a : A) (ha : d.Supported a) :
    ∀ x, d.Supported (Var.extend a ρ x) := by
  intro x
  cases x with
  | free f => exact hρ (.free f)
  | bound i => exact Fin.cases ha (fun j => hρ (.bound j)) i

/-- Recursive simplification may eliminate constrained binders when every surrounding
variable is supported. The theorem applies to every abstract-tensor interpretation. -/
theorem eval_simplifySupported [DecidableEq F] (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) {n : Nat} (e : Expr G F n)
    (ρ : Var F n → A) (hρ : ∀ x, d.Supported (ρ x)) :
    eval d I e.simplifySupported ρ = eval d I e ρ := by
  induction e with
  | one => rfl
  | delta x y =>
      by_cases h : x = y
      · simp [simplifySupported, h, eval]
      · simp [simplifySupported, h]
  | atom => rfl
  | mul l r hl hr =>
      simp only [simplifySupported, eval_smartMul, eval_mul]
      rw [hl ρ hρ, hr ρ hρ]
  | sum body h =>
      rw [simplifySupported, eval_contractHead d hd I _ ρ hρ]
      change d.sum _ = d.sum _
      exact d.sum_congr (fun a ha => h (Var.extend a ρ) (extend_supported d ρ hρ a ha))

/-- A summed reflexive delta is a closed loop. Its value retains domain cardinality,
including raw multiplicities, rather than simplifying to one. -/
theorem eval_loop (d : Domain A) (I : G → List A → List A → R)
    (ρ : Var F n → A) :
    eval d I (.sum (.delta (.bound 0) (.bound 0))) ρ = (d.elements.length : R) := by
  simp [eval, Domain.sum, List.map_const', List.sum_replicate]

end TensorLean.Expr
