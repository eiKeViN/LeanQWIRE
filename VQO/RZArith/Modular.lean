/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Compare

/-! # Source Fourier modular addition

These expressions retain the source add/subtract, high-bit control and ancilla
cleanup sequence. The flag is a separate normal coordinate, and the arithmetic
word has a spare sign bit.
-/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

def mod_adder_half (x : Fin r) (c : Pos sizes) (A M : Nat → Bool)
    (hn : 0 < sizes x) : Expr sizes :=
  .seq (.seq (.seq (rz_adder x (sizes x) A) (rz_sub x (sizes x) M))
    (qft_cu x c hn)) (one_cu_adder x (sizes x) c M)

def clean_hbit (x : Fin r) (c : Pos sizes) (M : Nat → Bool)
    (hn : 0 < sizes x) : Expr sizes :=
  .seq (.seq (rz_sub x (sizes x) M) (qft_acu x c hn))
    (rz_sub x (sizes x) M).inverse

def mod_adder (x : Fin r) (c : Pos sizes) (A M : Nat → Bool)
    (hn : 0 < sizes x) : Expr sizes :=
  .seq (mod_adder_half x c A M hn) (clean_hbit x c A hn)

/-- The literal alternative source expression; its different control placement
is retained as syntax and is not substituted for the proved main construction. -/
def rz_modadder_alt (c₁ : Pos sizes) (x : Fin r) (c : Pos sizes)
    (A M : Nat → Bool) (hn : 0 < sizes x) : Expr sizes :=
  .seq (.seq (.seq (.seq (.seq (one_cu_adder x (sizes x) c₁ A)
    (rz_sub x (sizes x) M)) (qft_cu x c hn))
      (.seq (one_cu_adder x (sizes x) c M) (one_cu_sub x (sizes x) c₁ A)))
        (qft_acu x c hn)) (one_cu_adder x (sizes x) c₁ A)

theorem clean_hbit_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (M : Nat → Bool) (hn : 0 < sizes x)
    (hc : c.1 ≠ x) (hk : sizes x < k) :
    (clean_hbit x c M hn).eval (putPhi s x w) =
      toggle (putPhi s x w) c (!(w - constantWord (sizes x) M).getMsbD 0) := by
  simp only [clean_hbit, Expr.eval_seq, rz_sub_sem _ _ _ _ (Nat.le_of_lt hk)]
  rw [qft_acu_sem s x _ c hn hc hk, ← putPhi_toggle s x _ c _ hc]
  rw [rz_sub_inverse_sem _ _ _ _ (Nat.le_of_lt hk)]
  rw [BitVec.sub_add_cancel, putPhi_toggle s x w c _ hc]

theorem mod_adder_half_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (A M : Nat → Bool) (hn : 0 < sizes x)
    (hc : c.1 ≠ x) (hk : sizes x < k) (phase : Phase k) (hflag : s c = .nor false phase) :
    (mod_adder_half x c A M hn).eval (putPhi s x w) =
      toggle (putPhi s x
        (if (w + constantWord (sizes x) A - constantWord (sizes x) M).getMsbD 0 then
          (w + constantWord (sizes x) A - constantWord (sizes x) M) + constantWord (sizes x) M
        else w + constantWord (sizes x) A - constantWord (sizes x) M)) c
          ((w + constantWord (sizes x) A - constantWord (sizes x) M).getMsbD 0) := by
  simp only [mod_adder_half, Expr.eval_seq, rz_adder_sem _ _ _ _ (Nat.le_of_lt hk),
    rz_sub_sem _ _ _ _ (Nat.le_of_lt hk)]
  rw [qft_cu_sem s x _ c hn hc hk]
  cases hs : (w + constantWord (sizes x) A - constantWord (sizes x) M).getMsbD 0
  · simp [one_cu_adder, Expr.eval, hc, hflag, Val.bit]
  · simp only [↓reduceIte]
    rw [← putPhi_toggle s x _ c true hc]
    have hbit : (putPhi (toggle s c true) x
        (w + constantWord (sizes x) A - constantWord (sizes x) M) c).bit = true := by
      simp [hc, toggle, hflag, Val.flip, Val.bit]
    simp only [one_cu_adder, Expr.eval, hbit, ↓reduceIte]
    rw [rz_adder_sem _ _ _ _ (Nat.le_of_lt hk)]
    exact putPhi_toggle s x _ c true hc

theorem mod_adder_half_nat (s : State k sizes) (x : Fin r) (c : Pos sizes)
    (a b m : Nat) (hn : 0 < sizes x) (hc : c.1 ≠ x) (hk : sizes x < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hm : m < 2 ^ (sizes x - 1)) (ha : a < m) (hb : b < m) :
    (mod_adder_half x c (fun i => a.testBit i) (fun i => m.testBit i) hn).eval
        (putPhi s x (BitVec.ofNat (sizes x) b)) =
      toggle (putPhi s x (BitVec.ofNat (sizes x) ((a + b) % m))) c (decide (a + b < m)) := by
  rw [mod_adder_half_sem s x _ c _ _ hn hc hk phase hflag]
  simp only [constantWord_testBit, modadd_highbit hn hm ha hb]
  simp only [decide_eq_true_eq]
  rw [modadd_word_width hn hm ha hb]

/-- Universal modular addition for the literal source construction. Both inputs
are reduced, the extra high bit prevents signed wraparound, and the clean flag
is restored. The equality retains every scalar phase and every ambient value. -/
theorem mod_adder_sem (s : State k sizes) (x : Fin r) (c : Pos sizes)
    (a b m : Nat) (hn : 0 < sizes x) (hc : c.1 ≠ x) (hk : sizes x < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hm : m < 2 ^ (sizes x - 1)) (ha : a < m) (hb : b < m) :
    (mod_adder x c (fun i => a.testBit i) (fun i => m.testBit i) hn).eval
        (putPhi s x (BitVec.ofNat (sizes x) b)) =
      putPhi s x (BitVec.ofNat (sizes x) ((a + b) % m)) := by
  have hm0 : 0 < m := by omega
  have hr : (a + b) % m < m := Nat.mod_lt _ hm0
  rw [mod_adder, Expr.eval_seq, mod_adder_half_nat s x c a b m hn hc hk phase hflag hm ha hb]
  rw [← putPhi_toggle s x _ c _ hc]
  rw [clean_hbit_sem _ x _ c _ hn hc hk]
  simp only [constantWord_testBit]
  rw [sub_highbit_reduced hn (ha.trans hm) (hr.trans hm)]
  rw [putPhi_toggle s x _ c _ hc, toggle_toggle]
  have he : (!(decide ((a + b) % m < a))) = decide (a + b < m) := by
    by_cases h : a + b < m
    · have hnlt : ¬(a + b) % m < a := by
        rw [reduced_add_cleanup ha hb]
        omega
      simp [h, hnlt]
    · have hlt : (a + b) % m < a := by
        rw [reduced_add_cleanup ha hb]
        omega
      simp [h, hlt]
  rw [he, Bool.xor_self, toggle_false]

end VQO.RZArith
