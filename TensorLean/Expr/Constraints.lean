/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Expr.Normalize
public import TensorLean.Expr.Delta

/-!
# Finding delta constraints inside tensor lists

The list scan finds a newest-bound delta at any factor position and in either orientation.
Its semantic factorization theorem justifies commuting that factor to the front before
capture-free substitution removes the binder. Reflexive deltas do not constrain a binder
and therefore do not remove its closed-loop scalar.

The recursive normal-form pass starts at the innermost binder and revisits each enclosing
binder exposed by contraction. A retained inner binder can still obstruct contraction of an
outer one: this is a sound simplifier, not a complete constraint solver.
-/

@[expose] public section

universe u v

namespace TensorLean.Expr

variable {G : Type u} {F : Type v} {n : Nat}

namespace Factor

/-- The surrounding variable equated to the newest binder, in either delta orientation.
A reflexive delta has no such surrounding variable and is deliberately ignored. -/
def constraint? [DecidableEq F] : Factor G F (n + 1) → Option (Var F n)
  | .delta x y =>
      if x = .bound 0 then unshift y
      else if y = .bound 0 then unshift x
      else none
  | .atom _ _ _ => none

/-- A recognized factor really is the indicated equality constraint. -/
theorem eval_of_constraint? [DecidableEq F] {A R : Type*}
    [DecidableEq A] [CommSemiring R]
    (I : G → List A → List A → R) (ρ : Var F n → A)
    (a : A) {f : Factor G F (n + 1)} {x : Var F n}
    (h : f.constraint? = some x) :
    f.eval I (Var.extend a ρ) = if a = ρ x then 1 else 0 := by
  cases f with
  | atom => simp [constraint?] at h
  | delta l r =>
      by_cases hl : l = .bound 0
      · subst l
        simp only [constraint?, ↓reduceIte] at h
        have hr := shift_of_unshift h
        subst r
        simp [eval]
      · by_cases hr : r = .bound 0
        · subst r
          simp only [constraint?, hl, ↓reduceIte] at h
          have heq := shift_of_unshift h
          subst l
          simp [eval, eq_comm]
        · simp [constraint?, hl, hr] at h

end Factor

/-- Find and remove the first usable delta, preserving the relative order of all remaining
factors. No generator-label equality or concrete tensor evaluation is used. -/
def findConstraint [DecidableEq F] :
    List (Factor G F (n + 1)) → Option (Var F n × List (Factor G F (n + 1)))
  | [] => none
  | f :: fs =>
      match f.constraint? with
      | some x => some (x, fs)
      | none => (findConstraint fs).map fun (x, rest) => (x, f :: rest)

/-- Finding a constraint factors the original product into its delta and the unchanged
remaining product. Commutativity justifies moving a delta from any list position. -/
theorem eval_findConstraint [DecidableEq F] {A R : Type*}
    [DecidableEq A] [CommSemiring R]
    (I : G → List A → List A → R) (ρ : Var F n → A) (a : A)
    {fs : List (Factor G F (n + 1))} {x : Var F n}
    {rest : List (Factor G F (n + 1))}
    (h : findConstraint fs = some (x, rest)) :
    (fs.map (Factor.eval I (Var.extend a ρ))).prod =
      (if a = ρ x then 1 else 0) * (rest.map (Factor.eval I (Var.extend a ρ))).prod := by
  induction fs generalizing x rest with
  | nil => simp [findConstraint] at h
  | cons f fs ih =>
      cases hf : f.constraint? with
      | some v =>
          simp only [findConstraint, hf, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Factor.eval_of_constraint? I ρ a hf]
      | none =>
          cases hs : findConstraint fs with
          | none => simp [findConstraint, hf, hs] at h
          | some pair =>
              rcases pair with ⟨v, remaining⟩
              simp only [findConstraint, hf, hs, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [List.map_cons, List.prod_cons]
              rw [ih hs]
              exact mul_left_comm _ _ _

namespace Normal

/-- Contract a sum over a flat list after locating a usable delta anywhere in that list.
If no usable constraint is present, the original sum and all factors remain. -/
def contractFactors [DecidableEq F] (fs : List (Factor G F (n + 1))) : Normal G F n :=
  match findConstraint fs with
  | none => .sum (.factors fs)
  | some (x, rest) => .factors (rest.map (Factor.rename (Var.instantiate x)))

/-- Simplify innermost flat-list constraints and then each newly exposed enclosing binder. -/
def simplifyConstraints [DecidableEq F] {n : Nat} : Normal G F n → Normal G F n
  | .factors fs => .factors fs
  | .sum body =>
      match simplifyConstraints body with
      | .factors fs => contractFactors fs
      | .sum inner => .sum (.sum inner)

variable {A R : Type*} [DecidableEq A] [CommSemiring R]

/-- Arbitrary-position contraction is sound on supported valuations and duplicate-free
domains. These premises are the same as for explicit leading-delta contraction. -/
theorem eval_contractFactors [DecidableEq F] (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (fs : List (Factor G F (n + 1)))
    (ρ : Var F n → A) (hρ : ∀ x, d.Supported (ρ x)) :
    (contractFactors fs).eval d I ρ = (.sum (.factors fs) : Normal G F n).eval d I ρ := by
  cases h : findConstraint fs with
  | none => simp [contractFactors, h]
  | some pair =>
      rcases pair with ⟨x, rest⟩
      simp only [contractFactors, h, eval, List.map_map, Function.comp_def,
        Factor.eval_rename]
      calc
        (rest.map (fun f => f.eval I (ρ ∘ Var.instantiate x))).prod =
            (rest.map (Factor.eval I (Var.extend (ρ x) ρ))).prod := by
          rw [Var.extend_instantiate]
        _ = d.sum (fun a => if a = ρ x then
            (rest.map (Factor.eval I (Var.extend a ρ))).prod else 0) :=
          (d.sum_ite_eq hd (ρ x) (hρ x)
            (fun a => (rest.map (Factor.eval I (Var.extend a ρ))).prod)).symm
        _ = d.sum (fun a => (fs.map (Factor.eval I (Var.extend a ρ))).prod) := by
          apply d.sum_congr
          intro a _
          rw [eval_findConstraint I ρ a h]
          split <;> simp_all

/-- Recursive constraint discovery is justified for every interpretation, with no equality
test on labels or scalar values. A retained inner sum is preserved unchanged. -/
theorem eval_simplifyConstraints [DecidableEq F] (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) {n : Nat} (e : Normal G F n)
    (ρ : Var F n → A) (hρ : ∀ x, d.Supported (ρ x)) :
    e.simplifyConstraints.eval d I ρ = e.eval d I ρ := by
  induction e with
  | factors fs => rfl
  | sum body ih =>
      have hbody : (.sum body.simplifyConstraints : Normal G F _).eval d I ρ =
          (.sum body : Normal G F _).eval d I ρ := by
        exact d.sum_congr (fun a ha =>
          ih (Var.extend a ρ) (extend_supported d ρ hρ a ha))
      cases hb : body.simplifyConstraints with
      | factors fs =>
          simp only [simplifyConstraints, hb]
          exact (eval_contractFactors d hd I fs ρ hρ).trans (by simpa [hb] using hbody)
      | sum inner => simpa only [simplifyConstraints, hb] using hbody

end Normal

/-- Normalize products into tensor lists, discover their delta constraints, and remove
scalar units/reflexive deltas after contraction. Remaining loop sums are retained. -/
def simplifyConstraints [DecidableEq F] {n : Nat} (e : Expr G F n) : Expr G F n :=
  e.normalize.simplifyConstraints.toExpr.simplify

/-- Universal supported preservation of the complete expression cleanup pipeline. -/
theorem eval_simplifyConstraints [DecidableEq F] {A R : Type*}
    [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    {n : Nat} (e : Expr G F n) (ρ : Var F n → A) (hρ : ∀ x, d.Supported (ρ x)) :
    e.simplifyConstraints.eval d I ρ = e.eval d I ρ := by
  rw [simplifyConstraints, eval_simplify, Normal.eval_toExpr,
    Normal.eval_simplifyConstraints d hd I _ ρ hρ, eval_normalize]

/-- Equal cleaned expressions prove equality of the original evaluations. The equality
premise concerns symbolic syntax, not executable equality of concrete tensor values. -/
theorem eval_eq_of_simplifyConstraints_eq [DecidableEq F] {A R : Type*}
    [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    {n : Nat} (e f : Expr G F n) (ρ : Var F n → A) (hρ : ∀ x, d.Supported (ρ x))
    (same : e.simplifyConstraints = f.simplifyConstraints) :
    e.eval d I ρ = f.eval d I ρ := by
  rw [← eval_simplifyConstraints d hd I e ρ hρ,
    ← eval_simplifyConstraints d hd I f ρ hρ, same]

end TensorLean.Expr
