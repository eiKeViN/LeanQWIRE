/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.FourierArithmetic
public import Mathlib.Tactic

/-! # Arithmetic facts for the source Fourier comparison and modular adder -/

@[expose] public section
namespace VQO.RZArith
set_option backward.isDefEq.respectTransparency false

/-- A high bit is a signed comparison only while the positive and negative
differences both fit the signed half of the word. -/
theorem sub_highbit {n a m : Nat} (hm : m < 2 ^ n) (ha : a < 2 * m) :
    ((BitVec.ofNat (n + 1) a) - BitVec.ofNat (n + 1) m).getMsbD 0 =
      decide (a < m) := by
  have hp : 0 < 2 ^ n := by positivity
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  have hm2 : m < 2 ^ (n + 1) := by omega
  have ha2 : a < 2 ^ (n + 1) := by omega
  rw [BitVec.getMsbD_last, BitVec.toNat_sub]
  simp only [Nat.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2,
    Nat.mod_eq_of_lt ha2]
  by_cases h : a < m
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_true, decide_eq_true_eq]
    omega
  · have he : 2 ^ (n + 1) - m + a = 2 ^ (n + 1) + (a - m) := by omega
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, decide_eq_false_iff_not, not_le]
    omega

/-- One conditional correction suffices for the sum of two reduced inputs. -/
theorem reduced_add_correction {a b m : Nat} (ha : a < m) (hb : b < m) :
    (if a + b < m then a + b else a + b - m) = (a + b) % m := by
  by_cases h : a + b < m
  · simp [h, Nat.mod_eq_of_lt h]
  · have hle : m ≤ a + b := by omega
    simp only [h, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

theorem sub_highbit_word {n : Nat} (w : BitVec n) (m : Nat) (hn : 0 < n)
    (hm : m < 2 ^ (n - 1)) (ha : w.toNat < 2 * m) :
    (w - BitVec.ofNat n m).getMsbD 0 = decide (w.toNat < m) := by
  cases n with
  | zero => omega
  | succ n => simpa using sub_highbit (n := n) hm ha

/-- The source cleanup complements the sign of `result - addend`. -/
theorem reduced_add_cleanup {a b m : Nat} (ha : a < m) (hb : b < m) :
    ((a + b) % m < a) ↔ m ≤ a + b := by
  rw [← reduced_add_correction ha hb]
  split_ifs <;> omega

/-- The corrected word is the reduced modular sum even after wrapped subtraction. -/
theorem modadd_word {n a b m : Nat} (hm : m < 2 ^ n)
    (ha : a < m) (hb : b < m) :
    (if a + b < m then
      (BitVec.ofNat (n + 1) b + BitVec.ofNat (n + 1) a -
        BitVec.ofNat (n + 1) m) + BitVec.ofNat (n + 1) m
    else BitVec.ofNat (n + 1) b + BitVec.ofNat (n + 1) a -
      BitVec.ofNat (n + 1) m) = BitVec.ofNat (n + 1) ((a + b) % m) := by
  have hm2 : m < 2 ^ (n + 1) := by
    rw [Nat.pow_succ]
    omega
  rw [BitVec.ofNat_add_ofNat, Nat.add_comm b a]
  by_cases h : a + b < m
  · simp only [h, ↓reduceIte, BitVec.sub_add_cancel]
    rw [Nat.mod_eq_of_lt h]
  · simp only [h, ↓reduceIte]
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ hm2 (by omega)]
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ a + b), Nat.mod_eq_of_lt (by omega)]

theorem modadd_word_width {n a b m : Nat} (hn : 0 < n) (hm : m < 2 ^ (n - 1))
    (ha : a < m) (hb : b < m) :
    (if a + b < m then
      (BitVec.ofNat n b + BitVec.ofNat n a - BitVec.ofNat n m) + BitVec.ofNat n m
    else BitVec.ofNat n b + BitVec.ofNat n a - BitVec.ofNat n m) =
      BitVec.ofNat n ((a + b) % m) := by
  cases n with
  | zero => omega
  | succ n => exact modadd_word hm ha hb

theorem modadd_highbit {n a b m : Nat} (hn : 0 < n) (hm : m < 2 ^ (n - 1))
    (ha : a < m) (hb : b < m) :
    (BitVec.ofNat n b + BitVec.ofNat n a - BitVec.ofNat n m).getMsbD 0 =
      decide (a + b < m) := by
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ n => simp [Nat.pow_succ, Nat.mul_comm]
  rw [BitVec.ofNat_add_ofNat, Nat.add_comm b a]
  have hs : a + b < 2 ^ n := by omega
  simpa [Nat.mod_eq_of_lt hs] using
    sub_highbit_word (BitVec.ofNat n (a + b)) m hn hm (by simp [Nat.mod_eq_of_lt hs]; omega)

theorem sub_highbit_reduced {n a b : Nat} (hn : 0 < n)
    (ha : a < 2 ^ (n - 1)) (hb : b < 2 ^ (n - 1)) :
    (BitVec.ofNat n b - BitVec.ofNat n a).getMsbD 0 = decide (b < a) := by
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ n => simp [Nat.pow_succ, Nat.mul_comm]
  by_cases h : b < a
  · have hb2 : b < 2 ^ n := by omega
    simpa [Nat.mod_eq_of_lt hb2] using
      sub_highbit_word (BitVec.ofNat n b) a hn ha (by simp [Nat.mod_eq_of_lt hb2]; omega)
  · rw [BitVec.ofNat_sub_ofNat_of_le b a (by omega) (by omega), BitVec.getMsbD_last]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b - a < 2 ^ n by omega), h,
      decide_false, decide_eq_false_iff_not, not_le]
    omega

end VQO.RZArith
