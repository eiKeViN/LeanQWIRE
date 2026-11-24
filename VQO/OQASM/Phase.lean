/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import ForMathlib.Data.BitVec.OfFn
public import SQIR.Examples.QPE.QFT

/-! # Exact finite dyadic phases

A phase records an integer number of `2⁻precision` turns, modulo one full turn.
Arithmetic and dyadic rotations are executable. Their interpretation uses the
existing SQIR Fourier phase, with exact equality including scalar phase.
-/

@[expose] public section
namespace VQO.OQASM

abbrev Phase (precision : Nat) := ZMod (2 ^ precision)

namespace Phase

/-- The canonical rational representative, measured in full turns. -/
def value {precision : Nat} (p : Phase precision) : ℚ :=
  (p.val : ℚ) / 2 ^ precision

/-- Interpret the executable dyadic residue in the existing complex semantics. -/
noncomputable def factor {precision : Nat} (p : Phase precision) : ℂ :=
  SQIR.Examples.QFT.turn (value p)

/-- A rotation by `2⁻q` full turns. Its precision contract is `q ≤ precision`. -/
def dyadic (precision q : Nat) : Phase precision :=
  (2 ^ (precision - q) : Nat)

def rotate {precision : Nat} (p : Phase precision) (q : Nat) : Phase precision :=
  p + dyadic precision q

def unrotate {precision : Nat} (p : Phase precision) (q : Nat) : Phase precision :=
  p - dyadic precision q

/-- Most-significant-first phase bits, retaining the source binary-fraction order. -/
def ofBits {precision : Nat} (bits : Fin precision → Bool) : Phase precision :=
  ((BitVec.ofFnBE bits).toNat : Nat)

/-- Read the fixed-precision binary fraction represented by a phase. -/
def read {precision : Nat} (p : Phase precision) (i : Fin precision) : Bool :=
  (BitVec.ofNat precision p.val).getMsbD i

@[simp] theorem read_ofBits {precision : Nat} (bits : Fin precision → Bool)
    (i : Fin precision) : read (ofBits bits) i = bits i := by
  simp only [read, ofBits, ZMod.val_natCast_of_lt (BitVec.isLt _),
    BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.getMsbD_ofFnBE]

@[simp] theorem ofBits_read {precision : Nat} (p : Phase precision) : ofBits (read p) = p := by
  have hv : BitVec.ofFnBE (read p) = BitVec.ofNat precision p.val := by
    change BitVec.ofFnBE (BitVec.toFnBE (BitVec.ofNat precision p.val)) = _
    exact BitVec.ofFnBE_toFnBE _
  simp only [ofBits, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt p),
    ZMod.natCast_zmod_val]

@[simp] theorem value_zero (precision : Nat) : value (0 : Phase precision) = 0 := by
  simp [value]

theorem factor_eq {precision : Nat} (p : Phase precision) :
    factor p = SQIR.Examples.QFT.turn ((p.val : ℝ) / (2 : ℝ) ^ precision) := by
  simp only [factor, value, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

@[simp] theorem factor_zero (precision : Nat) : factor (0 : Phase precision) = 1 := by
  simp [factor]

/-- Integer full turns disappear, including the wrap of the modular representative. -/
theorem factor_natCast (precision a : Nat) :
    factor (a : Phase precision) =
      SQIR.Examples.QFT.turn ((a : ℝ) / (2 : ℝ) ^ precision) := by
  rw [factor_eq, ZMod.val_natCast]
  have hpow : (2 : ℝ) ^ precision ≠ 0 := by positivity
  have hdiv : (a : ℝ) / (2 : ℝ) ^ precision =
      ((a % 2 ^ precision : Nat) : ℝ) / (2 : ℝ) ^ precision +
        (a / 2 ^ precision : Nat) := by
    have h := Nat.mod_add_div a (2 ^ precision)
    have hr : ((a % 2 ^ precision : Nat) : ℝ) +
        (2 : ℝ) ^ precision * (a / 2 ^ precision : Nat) = a := by
      exact_mod_cast h
    apply (div_eq_iff hpow).mpr
    rw [add_mul, div_mul_cancel₀ _ hpow]
    nlinarith [hr]
  rw [hdiv, SQIR.Examples.QFT.turn_add, SQIR.Examples.QFT.turn_nat, mul_one]

theorem factor_add {precision : Nat} (p q : Phase precision) :
    factor (p + q) = factor p * factor q := by
  have hcast : ((p.val + q.val : Nat) : Phase precision) = p + q := by
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [← hcast, factor_natCast, Nat.cast_add, add_div,
    SQIR.Examples.QFT.turn_add, factor_eq, factor_eq]

theorem factor_ne_zero {precision : Nat} (p : Phase precision) : factor p ≠ 0 :=
  Complex.exp_ne_zero _

theorem factor_neg {precision : Nat} (p : Phase precision) :
    factor (-p) = (factor p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← factor_add, neg_add_cancel, factor_zero]

theorem factor_sub {precision : Nat} (p q : Phase precision) :
    factor (p - q) = factor p / factor q := by
  rw [sub_eq_add_neg, factor_add, factor_neg, div_eq_mul_inv]

@[simp] theorem dyadic_zero (precision : Nat) : dyadic precision 0 = 0 := by
  simp only [dyadic, Nat.sub_zero, ZMod.natCast_self]

theorem factor_dyadic {precision q : Nat} (hq : q ≤ precision) :
    factor (dyadic precision q) = SQIR.Examples.QFT.turn (1 / (2 : ℝ) ^ q) := by
  rw [dyadic, factor_natCast]
  have hpow : (2 : ℝ) ^ precision = (2 : ℝ) ^ (precision - q) * (2 : ℝ) ^ q := by
    rw [← pow_add, Nat.sub_add_cancel hq]
  congr 1
  push_cast
  rw [hpow]
  field_simp

@[simp] theorem unrotate_rotate {precision : Nat} (p : Phase precision) (q : Nat) :
    unrotate (rotate p q) q = p := by simp [unrotate, rotate]

@[simp] theorem rotate_unrotate {precision : Nat} (p : Phase precision) (q : Nat) :
    rotate (unrotate p q) q = p := by simp [unrotate, rotate]

@[simp] theorem rotate_zero {precision : Nat} (p : Phase precision) : rotate p 0 = p := by
  simp [rotate]

@[simp] theorem unrotate_zero {precision : Nat} (p : Phase precision) : unrotate p 0 = p := by
  simp [unrotate]

theorem factor_rotate {precision q : Nat} (p : Phase precision) (hq : q ≤ precision) :
    factor (rotate p q) = factor p * SQIR.Examples.QFT.turn (1 / (2 : ℝ) ^ q) := by
  rw [rotate, factor_add, factor_dyadic hq]

theorem factor_unrotate {precision q : Nat} (p : Phase precision) (hq : q ≤ precision) :
    factor (unrotate p q) = factor p / SQIR.Examples.QFT.turn (1 / (2 : ℝ) ^ q) := by
  rw [unrotate, factor_sub, factor_dyadic hq]

end Phase
end VQO.OQASM
