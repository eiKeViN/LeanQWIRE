/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Coordinate decompositions of finite Boolean registers -/

@[expose] public section
namespace SQIR

/-- Split a register at its first coordinate, retaining the remaining coordinate order. -/
def Register.splitSucc (n : Nat) : Register (n + 1) ≃ Bool × Register n where
  toFun x := (x 0, fun q => x q.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv x := by funext q; refine Fin.cases ?_ (fun i => ?_) q <;> rfl
  right_inv p := by cases p; rfl

/-- Split contiguous left and right subregisters. -/
def Register.splitAdd (m n : Nat) : Register (m + n) ≃ Register m × Register n :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool)

/-- The spectator coordinates outside an ordered pair of distinct register positions. -/
abbrev Register.PairRest {n : Nat} (c t : Fin n) := {q : Fin n // q ≠ c ∧ q ≠ t} → Bool

/-- Split an arbitrary ordered pair of positions from all remaining register coordinates. -/
def Register.splitPair {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    Register n ≃ (Bool × Bool) × Register.PairRest c t where
  toFun x := ((x c, x t), fun q => x q)
  invFun p q := if hc : q = c then p.1.1 else if ht : q = t then p.1.2 else p.2 ⟨q, hc, ht⟩
  left_inv x := by
    funext q
    by_cases hc : q = c
    · simp [hc]
    · by_cases ht : q = t <;> simp [hc, ht, hct.symm]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, r⟩
    apply Prod.ext
    · simp [hct.symm]
    · funext q
      simp [q.property.1, q.property.2]

end SQIR
