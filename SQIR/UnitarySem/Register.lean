/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Commute.Basic

/-! # CNOT as a permutation of the complete computational basis -/

@[expose] public section
namespace SQIR

/-- Forward wire renaming sends the old position `q` to the new position `e q`. -/
def Register.relabel {n : Nat} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Register n) where
  toFun x q := x (e.symm q)
  invFun x q := x (e q)
  left_inv x := by funext q; simp
  right_inv x := by funext q; simp

/-- CNOT toggles the target from the control and leaves all other register positions intact. -/
def Register.cnot {n} (c t : Fin n) (hct : c ≠ t) : Equiv.Perm (Register n) where
  toFun x := Function.update x t (x t ^^ x c)
  invFun x := Function.update x t (x t ^^ x c)
  left_inv x := by
    funext q
    by_cases hq : q = t
    · subst q; simp only [Function.update_self, Function.update_of_ne hct, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    · simp [Function.update_apply, hq]
  right_inv x := by
    funext q
    by_cases hq : q = t
    · subst q; simp only [Function.update_self, Function.update_of_ne hct, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    · simp [Function.update_apply, hq]

@[simp] theorem Register.cnot_target {n} (c t : Fin n) (hct : c ≠ t) (x : Register n) :
    cnot c t hct x t = (x t ^^ x c) := by
  change Function.update x t (x t ^^ x c) t = _
  exact Function.update_self _ _ _

@[simp] theorem Register.cnot_other {n} (c t q : Fin n) (hct : c ≠ t)
    (hqt : q ≠ t) (x : Register n) : cnot c t hct x q = x q := by
  simp [cnot, hqt]

@[simp] theorem Register.cnot_self {n} (c t : Fin n) (hct : c ≠ t) :
    cnot c t hct * cnot c t hct = 1 := by
  ext x q
  change Function.update (Function.update x t (x t ^^ x c)) t
    ((Function.update x t (x t ^^ x c)) t ^^
      (Function.update x t (x t ^^ x c)) c) q = x q
  by_cases hq : q = t
  · subst q; simp only [Function.update_self, Function.update_of_ne hct, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
  · simp [Function.update_apply, hq]

/-- Disjoint CNOTs commute on every basis assignment. -/
theorem Register.cnot_commute {n} (c t a b : Fin n) (hct : c ≠ t) (hab : a ≠ b)
    (_hca : c ≠ a) (hcb : c ≠ b) (hta : t ≠ a) (htb : t ≠ b) :
    Commute (cnot c t hct) (cnot a b hab) := by
  apply Equiv.ext
  intro x
  funext q
  change Function.update (Function.update x b (x b ^^ x a)) t
      ((Function.update x b (x b ^^ x a)) t ^^
        (Function.update x b (x b ^^ x a)) c) q =
    Function.update (Function.update x t (x t ^^ x c)) b
      ((Function.update x t (x t ^^ x c)) b ^^
        (Function.update x t (x t ^^ x c)) a) q
  by_cases hq : q = t
  · subst q; simp [Function.update_apply, htb, Ne.symm htb, hcb]
  · by_cases hqb : q = b
    · subst q; simp [Function.update_apply, htb, Ne.symm htb, Ne.symm hta]
    · simp [Function.update_apply, hq, hqb]

/-- Updating a position outside a CNOT's support commutes with its basis action. -/
theorem Register.cnot_update {n} (c t : Fin n) (hct : c ≠ t) (q : Fin n)
    (hqc : q ≠ c) (hqt : q ≠ t) (x : Register n) (v : Bool) :
    cnot c t hct (Function.update x q v) = Function.update (cnot c t hct x) q v := by
  funext r
  by_cases hr : r = t
  · subst r
    simp [cnot, Ne.symm hqt, Ne.symm hqc]
  · by_cases hrq : r = q
    · subst r
      simp [cnot, Function.update_apply, hqt]
    · simp [cnot, Function.update_apply, hr, hrq]

end SQIR
