/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

/-! # Inverse cancellation through a certified commuting prefix

An executable gate-list pass, parameterized by a decidable syntactic gate equality and a Boolean
commutation test. A successful scan deletes exactly one inverse gate. The pass optimizes the
tail first, so removing inner pairs can expose further cancellations. Its soundness theorem
assumes exact inverses and a sound commutation test, then preserves the full monoid product.
-/

@[expose] public section

namespace VOQC.InverseCancellation

variable {G : Type*} [DecidableEq G]

/-- Scan until an inverse gate or the first gate that fails the commutation test. -/
def removeMatch (inverse : G → G) (commutes : G → G → Bool) (g : G) : List G → Option (List G)
  | [] => none
  | h :: tail =>
      if h = inverse g then some tail
      else if commutes g h then (removeMatch inverse commutes g tail).map (h :: ·)
      else none

/-- Optimize the tail before scanning, allowing cancellations exposed by inner rewrites. -/
def optimize (inverse : G → G) (commutes : G → G → Bool) : List G → List G
  | [] => []
  | g :: tail =>
      let tail' := optimize inverse commutes tail
      match removeMatch inverse commutes g tail' with
      | some rest => rest
      | none => g :: tail'

/-- Execution order is left-to-right: the head acts before the remaining program. -/
def product {M : Type*} [Monoid M] (eval : G → M) : List G → M
  | [] => 1
  | g :: tail => product eval tail * eval g

omit [DecidableEq G] in
@[simp] theorem product_nil {M : Type*} [Monoid M] (eval : G → M) :
    product eval [] = 1 := rfl

omit [DecidableEq G] in
@[simp] theorem product_cons {M : Type*} [Monoid M] (eval : G → M) (g : G) (tail : List G) :
    product eval (g :: tail) = product eval tail * eval g := rfl

/-- Successful scanning retains the original order and deletes one gate only. -/
theorem removeMatch_length (inverse : G → G) (commutes : G → G → Bool) (g : G) (l rest : List G)
    (h : removeMatch inverse commutes g l = some rest) : rest.length + 1 = l.length := by
  induction l generalizing rest with
  | nil => simp [removeMatch] at h
  | cons a tail ih =>
    simp only [removeMatch] at h
    split at h
    · cases h
      simp
    · split at h
      · cases hs : removeMatch inverse commutes g tail with
        | none => simp [hs] at h
        | some rest' =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst rest
          have := ih rest' hs
          simp only [List.length_cons]
          omega
      · simp at h

/-- Scanning only removes a gate; it neither inserts nor reorders instructions. -/
theorem removeMatch_sublist (inverse : G → G) (commutes : G → G → Bool) (g : G) (l rest : List G)
    (h : removeMatch inverse commutes g l = some rest) : rest.Sublist l := by
  induction l generalizing rest with
  | nil => simp [removeMatch] at h
  | cons a tail ih =>
    simp only [removeMatch] at h
    split at h
    · cases h
      exact List.Sublist.cons _ (List.Sublist.refl _)
    · split at h
      · cases hs : removeMatch inverse commutes g tail with
        | none => simp [hs] at h
        | some rest' =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst rest
          exact List.Sublist.cons_cons _ (ih rest' hs)
      · simp at h

/-- Every surviving instruction occurred in the same order in the input. -/
theorem optimize_sublist (inverse : G → G) (commutes : G → G → Bool) (l : List G) :
    (optimize inverse commutes l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons g tail ih =>
    simp only [optimize]
    split
    next rest h =>
      exact List.Sublist.cons _ ((removeMatch_sublist _ _ _ _ _ h).trans ih)
    next h => exact List.Sublist.cons_cons _ ih

/-- The pass never increases the number of gate applications. -/
theorem optimize_length_le (inverse : G → G) (commutes : G → G → Bool) (l : List G) :
    (optimize inverse commutes l).length ≤ l.length :=
  (optimize_sublist inverse commutes l).length_le

variable {M : Type*} [Monoid M] (eval : G → M) (inverse : G → G)
    (inverse_eval : ∀ g, eval (inverse g) * eval g = 1)
    (commutes : G → G → Bool)
    (sound : ∀ g h, commutes g h = true → Commute (eval g) (eval h))

include inverse_eval sound in
/-- Deleting an inverse gate is equivalent to executing the scanned prefix after the target. -/
theorem removeMatch_product (g : G) (l rest : List G)
    (h : removeMatch inverse commutes g l = some rest) :
    product eval rest = product eval l * eval g := by
  induction l generalizing rest with
  | nil => simp [removeMatch] at h
  | cons a tail ih =>
    simp only [removeMatch] at h
    split at h
    next heq =>
      subst a
      cases h
      simp [mul_assoc, inverse_eval]
    next heq =>
      split at h
      next hc =>
        cases hs : removeMatch inverse commutes g tail with
        | none => simp [hs] at h
        | some rest' =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          subst rest
          simp only [product_cons, ih rest' hs]
          rw [mul_assoc, (sound g a hc).eq, ← mul_assoc]
      next => simp at h

include inverse_eval sound in
/-- Exact product preservation for all inputs, using true inverse matching. -/
theorem optimize_product (l : List G) :
    product eval (optimize inverse commutes l) = product eval l := by
  induction l with
  | nil => rfl
  | cons g tail ih =>
    simp only [optimize]
    split
    next rest h =>
      rw [removeMatch_product eval inverse inverse_eval commutes sound g _ rest h, ih]
      rfl
    next => simp only [product_cons, ih]

end VOQC.InverseCancellation
