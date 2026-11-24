/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Word
public import ForMathlib.Data.Nat.ModEqArithmetic

/-! # Source constant Fourier adders and subtractors

These are the literal increasing low-bit loops from `RZArith.v`. The finite
numeric contracts include wraparound, arbitrary local phases and every spectator.
-/

@[expose] public section
namespace VQO.RZArith
open OQASM
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

def rz_adder' (x : Fin r) : Nat → Nat → (Nat → Bool) → Expr sizes
  | 0, _, _ => .skip
  | n + 1, size, M => .seq (rz_adder' x n size M)
      (if M n then .sr (size - (n + 1)) x else .skip)

def rz_adder (x : Fin r) (n : Nat) (M : Nat → Bool) : Expr sizes :=
  rz_adder' x n n M

def rz_sub' (x : Fin r) : Nat → Nat → (Nat → Bool) → Expr sizes
  | 0, _, _ => .skip
  | n + 1, size, M => .seq (rz_sub' x n size M)
      (if M n then .srr (size - (n + 1)) x else .skip)

def rz_sub (x : Fin r) (n : Nat) (M : Nat → Bool) : Expr sizes :=
  rz_sub' x n n M

def one_cu_adder (x : Fin r) (n : Nat) (c : Pos sizes) (M : Nat → Bool) : Expr sizes :=
  .cu c (rz_adder x n M)

def one_cu_sub (x : Fin r) (n : Nat) (c : Pos sizes) (M : Nat → Bool) : Expr sizes :=
  .cu c (rz_sub x n M)

/-- The source's little endian constant, cut to `n` low bits. -/
def constantValue (n : Nat) (M : Nat → Bool) : Nat :=
  ∑ i ∈ Finset.range n, if M i then 2 ^ i else 0

def constantWord (n : Nat) (M : Nat → Bool) : BitVec n :=
  BitVec.ofNat n (constantValue n M)

@[simp] theorem constantValue_zero (M : Nat → Bool) : constantValue 0 M = 0 := by
  simp [constantValue]

@[simp] theorem constantValue_succ (n : Nat) (M : Nat → Bool) :
    constantValue (n + 1) M = constantValue n M + if M n then 2 ^ n else 0 := by
  simp [constantValue, Finset.sum_range_succ]

@[simp] theorem constantWord_testBit (n M : Nat) :
    constantWord n (fun i => M.testBit i) = BitVec.ofNat n M := by
  have hv : constantValue n (fun i => M.testBit i) = M % 2 ^ n := by
    unfold constantValue
    rw [← Nat.sum_testBit_mul_two_pow M n]
    apply Finset.sum_congr rfl
    intro i hi
    cases hbit : M.testBit i <;> simp [hbit]
  rw [constantWord, hv]
  apply BitVec.eq_of_toNat_eq
  simp

/-- The exact partial source loop adds the low `n` bits of the constant. -/
theorem rz_adder'_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (n : Nat) (M : Nat → Bool) (hn : n ≤ sizes x) (hk : sizes x ≤ k) :
    (rz_adder' x n (sizes x) M).eval (putPhi s x w) =
      putPhi s x (w + BitVec.ofNat (sizes x) (constantValue n M)) := by
  induction n with
  | zero => simp [rz_adder']
  | succ n ih =>
    rw [rz_adder', Expr.eval_seq, ih (by omega)]
    cases hM : M n
    · simp [hM, constantValue_succ]
    · rw [ite_eq_left rfl]
      rw [eval_sr_putPhi _ _ _ _ (by omega) hk]
      have he : sizes x - (sizes x - (n + 1) + 1) = n := by omega
      simp only [he, constantValue_succ, hM, ite_true, BitVec.ofNat_add]
      rw [add_assoc]

/-- The exact partial inverse loop subtracts the low `n` bits. -/
theorem rz_sub'_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (n : Nat) (M : Nat → Bool) (hn : n ≤ sizes x) (hk : sizes x ≤ k) :
    (rz_sub' x n (sizes x) M).eval (putPhi s x w) =
      putPhi s x (w - BitVec.ofNat (sizes x) (constantValue n M)) := by
  induction n with
  | zero => simp [rz_sub']
  | succ n ih =>
    rw [rz_sub', Expr.eval_seq, ih (by omega)]
    cases hM : M n
    · simp [hM, constantValue_succ]
    · rw [ite_eq_left rfl]
      rw [eval_srr_putPhi _ _ _ _ (by omega) hk]
      have he : sizes x - (sizes x - (n + 1) + 1) = n := by omega
      simp only [he, constantValue_succ, hM, ite_true, BitVec.ofNat_add]
      rw [sub_sub]

theorem rz_adder_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat → Bool) (hk : sizes x ≤ k) :
    (rz_adder x (sizes x) M).eval (putPhi s x w) =
      putPhi s x (w + constantWord (sizes x) M) :=
  rz_adder'_sem s x w (sizes x) M (le_refl _) hk

theorem rz_sub_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat → Bool) (hk : sizes x ≤ k) :
    (rz_sub x (sizes x) M).eval (putPhi s x w) =
      putPhi s x (w - constantWord (sizes x) M) :=
  rz_sub'_sem s x w (sizes x) M (le_refl _) hk

theorem rz_adder_nat_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat) (hk : sizes x ≤ k) :
    (rz_adder x (sizes x) (fun i => M.testBit i)).eval (putPhi s x w) =
      putPhi s x (w + BitVec.ofNat (sizes x) M) := by
  simpa using rz_adder_sem s x w (fun i => M.testBit i) hk

theorem rz_sub_nat_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat) (hk : sizes x ≤ k) :
    (rz_sub x (sizes x) (fun i => M.testBit i)).eval (putPhi s x w) =
      putPhi s x (w - BitVec.ofNat (sizes x) M) := by
  simpa using rz_sub_sem s x w (fun i => M.testBit i) hk

/-- Source normal-register wrapper, including the two reversals. -/
def rz_adder_form (x : Fin r) (n : Nat) (M : Nat → Bool) : Expr sizes :=
  .seq (.seq (.rev x) (.qft x n))
    (.seq (rz_adder x n M) (.seq (.rqft x n) (.rev x)))

def rz_sub_right (x : Fin r) (n : Nat) (M : Nat → Bool) : Expr sizes :=
  .seq (.seq (.rev x) (.qft x n))
    (.seq (rz_sub x n M) (.seq (.rqft x n) (.rev x)))

theorem rz_adder_form_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat → Bool) (hk : sizes x < k) :
    (rz_adder_form x (sizes x) M).eval (putNormalLE s x w) =
      putNormalLE s x (w + constantWord (sizes x) M) := by
  change (Expr.rev x).eval (State.turnRqft
    ((rz_adder x (sizes x) M).eval (State.turnQft
      ((Expr.rev x).eval (putNormalLE s x w)) x (sizes x))) x (sizes x)) = _
  rw [eval_rev_putNormalLE, turnQft_putNormalBE,
    rz_adder_sem _ _ _ _ (Nat.le_of_lt hk), turnRqft_putPhi _ _ _ hk,
    eval_rev_putNormalBE, Expr.eval_rev_rev]
  rfl

theorem rz_sub_right_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat → Bool) (hk : sizes x < k) :
    (rz_sub_right x (sizes x) M).eval (putNormalLE s x w) =
      putNormalLE s x (w - constantWord (sizes x) M) := by
  change (Expr.rev x).eval (State.turnRqft
    ((rz_sub x (sizes x) M).eval (State.turnQft
      ((Expr.rev x).eval (putNormalLE s x w)) x (sizes x))) x (sizes x)) = _
  rw [eval_rev_putNormalLE, turnQft_putNormalBE,
    rz_sub_sem _ _ _ _ (Nat.le_of_lt hk), turnRqft_putPhi _ _ _ hk,
    eval_rev_putNormalBE, Expr.eval_rev_rev]
  rfl

/-- Literal inverse of the subtraction loop adds the same constant. -/
theorem rz_sub'_inverse_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (n : Nat) (M : Nat → Bool) (hn : n ≤ sizes x) (hk : sizes x ≤ k) :
    (rz_sub' x n (sizes x) M).inverse.eval (putPhi s x w) =
      putPhi s x (w + BitVec.ofNat (sizes x) (constantValue n M)) := by
  induction n generalizing w with
  | zero => simp [rz_sub', Expr.inverse]
  | succ n ih =>
    simp only [rz_sub', Expr.inverse, Expr.eval_seq]
    cases hM : M n
    · simpa [hM, Expr.inverse, constantValue_succ] using ih w (by omega)
    · simp only [ite_true, Expr.inverse]
      rw [eval_sr_putPhi _ _ _ _ (by omega) hk, ih _ (by omega)]
      have he : sizes x - (sizes x - (n + 1) + 1) = n := by omega
      simp only [he, constantValue_succ, hM, ite_true, BitVec.ofNat_add]
      congr 1
      abel

/-- Literal inverse of the addition loop subtracts the same constant. -/
theorem rz_adder'_inverse_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (n : Nat) (M : Nat → Bool) (hn : n ≤ sizes x) (hk : sizes x ≤ k) :
    (rz_adder' x n (sizes x) M).inverse.eval (putPhi s x w) =
      putPhi s x (w - BitVec.ofNat (sizes x) (constantValue n M)) := by
  induction n generalizing w with
  | zero => simp [rz_adder', Expr.inverse]
  | succ n ih =>
    simp only [rz_adder', Expr.inverse, Expr.eval_seq]
    cases hM : M n
    · simpa [hM, Expr.inverse, constantValue_succ] using ih w (by omega)
    · simp only [ite_true, Expr.inverse]
      rw [eval_srr_putPhi _ _ _ _ (by omega) hk, ih _ (by omega)]
      have he : sizes x - (sizes x - (n + 1) + 1) = n := by omega
      simp only [he, constantValue_succ, hM, ite_true, BitVec.ofNat_add]
      congr 1
      abel

theorem rz_sub_inverse_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat → Bool) (hk : sizes x ≤ k) :
    (rz_sub x (sizes x) M).inverse.eval (putPhi s x w) =
      putPhi s x (w + constantWord (sizes x) M) :=
  rz_sub'_inverse_sem s x w (sizes x) M (le_refl _) hk

theorem rz_adder_inverse_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (M : Nat → Bool) (hk : sizes x ≤ k) :
    (rz_adder x (sizes x) M).inverse.eval (putPhi s x w) =
      putPhi s x (w - constantWord (sizes x) M) :=
  rz_adder'_inverse_sem s x w (sizes x) M (le_refl _) hk

/-- The coherent constant adder preserves an arbitrary control and all spectators. -/
theorem one_cu_adder_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (M : Nat → Bool) (hc : c.1 ≠ x) (hk : sizes x ≤ k) :
    (one_cu_adder x (sizes x) c M).eval (putPhi s x w) =
      putPhi s x (if (s c).bit then w + constantWord (sizes x) M else w) := by
  rcases c with ⟨y, i⟩
  simp only [one_cu_adder, Expr.eval, putPhi_ne _ _ _ _ _ hc]
  cases h : (s ⟨y, i⟩).bit
  · rfl
  · exact rz_adder_sem s x w M hk

theorem one_cu_sub_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (M : Nat → Bool) (hc : c.1 ≠ x) (hk : sizes x ≤ k) :
    (one_cu_sub x (sizes x) c M).eval (putPhi s x w) =
      putPhi s x (if (s c).bit then w - constantWord (sizes x) M else w) := by
  rcases c with ⟨y, i⟩
  simp only [one_cu_sub, Expr.eval, putPhi_ne _ _ _ _ _ hc]
  cases h : (s ⟨y, i⟩).bit
  · rfl
  · exact rz_sub_sem s x w M hk

/-- A Fourier input can be supplied by its semantic word invariant directly. -/
theorem rz_adder_correct {s : State k sizes} {x : Fin r} {w : BitVec (sizes x)}
    (hw : PhiWord s x w) (M : Nat → Bool) (hk : sizes x ≤ k) :
    (rz_adder x (sizes x) M).eval s = putPhi s x (w + constantWord (sizes x) M) := by
  conv_lhs => rw [← putPhi_eq_self hw]
  exact rz_adder_sem s x w M hk

theorem rz_sub_correct {s : State k sizes} {x : Fin r} {w : BitVec (sizes x)}
    (hw : PhiWord s x w) (M : Nat → Bool) (hk : sizes x ≤ k) :
    (rz_sub x (sizes x) M).eval s = putPhi s x (w - constantWord (sizes x) M) := by
  conv_lhs => rw [← putPhi_eq_self hw]
  exact rz_sub_sem s x w M hk

end VQO.RZArith
