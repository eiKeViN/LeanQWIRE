/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.RawCorrectness
public import VQO.RZArith.ConstantStructural
public import VQO.RZArith.Variable

/-! # Literal source syntax and proved arithmetic

The raw source recipes used by extraction elaborate to the bounded arithmetic
constructions proved in `Constant` and `Variable`. Wrapper association may
differ, but evaluation agrees definitionally. Thus the literal-source fixtures
and the universal word theorems concern the same constructions.
-/

@[expose] public section
namespace VQO.RZArith.Raw
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

theorem erase_rz_adder' (x : Fin r) (n size : Nat) (M : Bits) :
    erase (RZArith.rz_adder' (sizes := sizes) x n size M) = rz_adder' x.val n size M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RZArith.rz_adder', rz_adder', erase, ih]
    cases M n <;> rfl

theorem erase_rz_sub' (x : Fin r) (n size : Nat) (M : Bits) :
    erase (RZArith.rz_sub' (sizes := sizes) x n size M) = rz_sub' x.val n size M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RZArith.rz_sub', rz_sub', erase, ih]
    cases M n <;> rfl

theorem elaborate_rz_adder' (x : Fin r) (n size : Nat) (M : Bits)
    (hn : n ≤ size) (hsize : size ≤ sizes x) :
    (rz_adder' x.val n size M).elaborate sizes =
      some (RZArith.rz_adder' x n size M) := by
  rw [← erase_rz_adder' (sizes := sizes)]
  exact elaborate_erase_of_wellFormed _ (RZArith.rz_adder'_wellFormed x n size M hn hsize)

theorem elaborate_rz_sub' (x : Fin r) (n size : Nat) (M : Bits)
    (hn : n ≤ size) (hsize : size ≤ sizes x) :
    (rz_sub' x.val n size M).elaborate sizes =
      some (RZArith.rz_sub' x n size M) := by
  rw [← erase_rz_sub' (sizes := sizes)]
  exact elaborate_erase_of_wellFormed _ (RZArith.rz_sub'_wellFormed x n size M hn hsize)

/-- The bounded expression with exactly the raw wrapper's parentheses. -/
def constantForm (subtract : Bool) (x : Fin r) (n : Nat) (M : Bits) : OQASM.Expr sizes :=
  .seq (.seq (.seq (.rev x) (.qft x n))
    (if subtract then RZArith.rz_sub x n M else RZArith.rz_adder x n M))
    (.seq (.rqft x n) (.rev x))

theorem elaborate_rz_adder_form (x : Fin r) (n : Nat) (M : Bits)
    (hn : 0 < n) (hsize : n ≤ sizes x) :
    (rz_adder_form x.val n M).elaborate sizes = some (constantForm false x n M) := by
  have he : erase (constantForm (sizes := sizes) false x n M) = rz_adder_form x.val n M := by
    simp [constantForm, RZArith.rz_adder, rz_adder_form, rz_adder, sequence,
      Expr.inverse, erase, erase_rz_adder']
  rw [← he]
  apply elaborate_erase_of_wellFormed
  simp only [constantForm, Bool.false_eq_true, ↓reduceIte, OQASM.Expr.WellFormed]
  exact ⟨⟨⟨by omega, hsize, by omega⟩,
    RZArith.rz_adder'_wellFormed x n n M (le_refl _) hsize⟩, ⟨⟨hsize, by omega⟩, by omega⟩⟩

theorem elaborate_rz_sub_right (x : Fin r) (n : Nat) (M : Bits)
    (hn : 0 < n) (hsize : n ≤ sizes x) :
    (rz_sub_right x.val n M).elaborate sizes = some (constantForm true x n M) := by
  have he : erase (constantForm (sizes := sizes) true x n M) = rz_sub_right x.val n M := by
    simp [constantForm, RZArith.rz_sub, rz_sub_right, rz_sub, sequence,
      Expr.inverse, erase, erase_rz_sub']
  rw [← he]
  apply elaborate_erase_of_wellFormed
  simp only [constantForm, ↓reduceIte, OQASM.Expr.WellFormed]
  exact ⟨⟨⟨by omega, hsize, by omega⟩,
    RZArith.rz_sub'_wellFormed x n n M (le_refl _) hsize⟩, ⟨⟨hsize, by omega⟩, by omega⟩⟩

@[simp] theorem constantForm_add_eval (x : Fin r) (n : Nat) (M : Bits) (s : State k sizes) :
    (constantForm false x n M).eval s = (RZArith.rz_adder_form x n M).eval s := rfl

@[simp] theorem constantForm_sub_eval (x : Fin r) (n : Nat) (M : Bits) (s : State k sizes) :
    (constantForm true x n M).eval s = (RZArith.rz_sub_right x n M).eval s := rfl

/-- Universal complete-state addition for any accepted literal full-width wrapper. -/
theorem rz_adder_form_sem {e : OQASM.Expr sizes} (x : Fin r) (M : Bits)
    (he : (rz_adder_form x.val (sizes x) M).elaborate sizes = some e)
    (hx : 0 < sizes x) (s : State k sizes) (w : BitVec (sizes x)) (hk : sizes x < k) :
    e.eval (putNormalLE s x w) = putNormalLE s x (w + constantWord (sizes x) M) := by
  have hh := elaborate_rz_adder_form x (sizes x) M hx (le_refl _)
  rw [he] at hh
  cases Option.some.inj hh
  simpa using RZArith.rz_adder_form_sem s x w M hk

/-- Universal complete-state subtraction for the literal source wrapper. -/
theorem rz_sub_right_sem {e : OQASM.Expr sizes} (x : Fin r) (M : Bits)
    (he : (rz_sub_right x.val (sizes x) M).elaborate sizes = some e)
    (hx : 0 < sizes x) (s : State k sizes) (w : BitVec (sizes x)) (hk : sizes x < k) :
    e.eval (putNormalLE s x w) = putNormalLE s x (w - constantWord (sizes x) M) := by
  have hh := elaborate_rz_sub_right x (sizes x) M hx (le_refl _)
  rw [he] at hh
  cases Option.some.inj hh
  simpa using RZArith.rz_sub_right_sem s x w M hk

theorem erase_rz_full_adder' (x y : Fin r) (n size : Nat) (hy : n ≤ sizes y) :
    erase (RZArith.rz_full_adder' (sizes := sizes) x n size y) =
      rz_full_adder' x.val n size y.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RZArith.rz_full_adder', rz_full_adder', dite_eq_left (by omega : n < sizes y),
      erase, ih (by omega)]

theorem erase_rz_full_sub' (x y : Fin r) (n size : Nat) (hy : n ≤ sizes y) :
    erase (RZArith.rz_full_sub' (sizes := sizes) x n size y) =
      rz_full_sub' x.val n size y.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RZArith.rz_full_sub', rz_full_sub', dite_eq_left (by omega : n < sizes y),
      erase, ih (by omega)]

theorem rz_full_adder'_wellFormed (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hsize : size ≤ sizes x) (hy : n ≤ sizes y) :
    (RZArith.rz_full_adder' (sizes := sizes) x n size y).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [RZArith.rz_full_adder', dite_eq_left (by omega : n < sizes y),
      OQASM.Expr.WellFormed]
    exact ⟨by omega, ih (by omega) (by omega)⟩

theorem rz_full_sub'_wellFormed (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hsize : size ≤ sizes x) (hy : n ≤ sizes y) :
    (RZArith.rz_full_sub' (sizes := sizes) x n size y).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [RZArith.rz_full_sub', dite_eq_left (by omega : n < sizes y),
      OQASM.Expr.WellFormed]
    exact ⟨by omega, ih (by omega) (by omega)⟩

theorem elaborate_rz_full_adder' (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hsize : size ≤ sizes x) (hy : n ≤ sizes y) :
    (rz_full_adder' x.val n size y.val).elaborate sizes =
      some (RZArith.rz_full_adder' x n size y) := by
  rw [← erase_rz_full_adder' (sizes := sizes) x y n size hy]
  exact elaborate_erase_of_wellFormed _ (rz_full_adder'_wellFormed x y n size hn hsize hy)

theorem elaborate_rz_full_sub' (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hsize : size ≤ sizes x) (hy : n ≤ sizes y) :
    (rz_full_sub' x.val n size y.val).elaborate sizes =
      some (RZArith.rz_full_sub' x n size y) := by
  rw [← erase_rz_full_sub' (sizes := sizes) x y n size hy]
  exact elaborate_erase_of_wellFormed _ (rz_full_sub'_wellFormed x y n size hn hsize hy)

def variableForm (subtract : Bool) (x : Fin r) (n : Nat) (y : Fin r) : OQASM.Expr sizes :=
  .seq (.seq (.seq (.rev x) (.qft x n))
    (if subtract then RZArith.rz_full_sub x n y else RZArith.rz_full_adder x n y))
    (.seq (.rqft x n) (.rev x))

theorem elaborate_rz_full_adder_form (x y : Fin r) (n : Nat)
    (hn : 0 < n) (hsize : n ≤ sizes x) (hy : n ≤ sizes y) :
    (rz_full_adder_form x.val n y.val).elaborate sizes = some (variableForm false x n y) := by
  have he : erase (variableForm (sizes := sizes) false x n y) =
      rz_full_adder_form x.val n y.val := by
    simp [variableForm, RZArith.rz_full_adder, rz_full_adder_form, rz_full_adder, sequence,
      Expr.inverse, erase, erase_rz_full_adder' x y n n hy]
  rw [← he]
  apply elaborate_erase_of_wellFormed
  simp only [variableForm, Bool.false_eq_true, ↓reduceIte, OQASM.Expr.WellFormed]
  exact ⟨⟨⟨by omega, hsize, by omega⟩,
    rz_full_adder'_wellFormed x y n n (le_refl _) hsize hy⟩,
    ⟨⟨hsize, by omega⟩, by omega⟩⟩

theorem elaborate_rz_full_sub_form (x y : Fin r) (n : Nat)
    (hn : 0 < n) (hsize : n ≤ sizes x) (hy : n ≤ sizes y) :
    (rz_full_sub_form x.val n y.val).elaborate sizes = some (variableForm true x n y) := by
  have he : erase (variableForm (sizes := sizes) true x n y) =
      rz_full_sub_form x.val n y.val := by
    simp [variableForm, RZArith.rz_full_sub, rz_full_sub_form, rz_full_sub, sequence,
      Expr.inverse, erase, erase_rz_full_sub' x y n n hy]
  rw [← he]
  apply elaborate_erase_of_wellFormed
  simp only [variableForm, ↓reduceIte, OQASM.Expr.WellFormed]
  exact ⟨⟨⟨by omega, hsize, by omega⟩,
    rz_full_sub'_wellFormed x y n n (le_refl _) hsize hy⟩,
    ⟨⟨hsize, by omega⟩, by omega⟩⟩

@[simp] theorem variableForm_add_eval (x y : Fin r) (n : Nat) (s : State k sizes) :
    (variableForm false x n y).eval s = (RZArith.rz_full_adder_form x n y).eval s := rfl

@[simp] theorem variableForm_sub_eval (x y : Fin r) (n : Nat) (s : State k sizes) :
    (variableForm true x n y).eval s = (RZArith.rz_full_sub_form x n y).eval s := rfl

theorem rz_full_adder_form_sem {e : OQASM.Expr sizes} (x y : Fin r)
    (he : (rz_full_adder_form x.val (sizes x) y.val).elaborate sizes = some e)
    (hx : 0 < sizes x) (hy : sizes x ≤ sizes y) (hxy : x ≠ y)
    (s : State k sizes) (w : BitVec (sizes x)) (hk : sizes x < k) :
    e.eval (putNormalLE s x w) =
      putNormalLE s x (w + BitVec.ofNat (sizes x) (normalWordLE s y).toNat) := by
  have hh := elaborate_rz_full_adder_form x y (sizes x) hx (le_refl _) hy
  rw [he] at hh
  cases Option.some.inj hh
  simpa using RZArith.rz_full_adder_form_sem s x y w hxy hy hk

theorem rz_full_sub_form_sem {e : OQASM.Expr sizes} (x y : Fin r)
    (he : (rz_full_sub_form x.val (sizes x) y.val).elaborate sizes = some e)
    (hx : 0 < sizes x) (hy : sizes x ≤ sizes y) (hxy : x ≠ y)
    (s : State k sizes) (w : BitVec (sizes x)) (hk : sizes x < k) :
    e.eval (putNormalLE s x w) =
      putNormalLE s x (w - BitVec.ofNat (sizes x) (normalWordLE s y).toNat) := by
  have hh := elaborate_rz_full_sub_form x y (sizes x) hx (le_refl _) hy
  rw [he] at hh
  cases Option.some.inj hh
  simpa using RZArith.rz_full_sub_form_sem s x y w hxy hy hk

end VQO.RZArith.Raw
