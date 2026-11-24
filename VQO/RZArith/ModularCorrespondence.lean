/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Correspondence
public import VQO.RZArith.RawModular
public import VQO.RZArith.ModularMultiply

/-! # Exact source correspondence for main modular arithmetic

The literal main source circuits erase exactly from their bounded counterparts.
Successful bounds elaboration therefore identifies the circuits to which the
universal modular-addition and multiply-accumulation theorems apply.
-/

@[expose] public section
namespace VQO.RZArith.Raw
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

theorem erase_qft_cu (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    erase (RZArith.qft_cu x c hn) = qft_cu x.val (c.1.val,c.2.val) (sizes x) := rfl

theorem erase_qft_acu (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    erase (RZArith.qft_acu x c hn) = qft_acu x.val (c.1.val,c.2.val) (sizes x) := rfl

theorem erase_mod_adder_half (x : Fin r) (c : Pos sizes) (A M : Bits) (hn : 0 < sizes x) :
    erase (RZArith.mod_adder_half x c A M hn) =
      mod_adder_half x.val (sizes x) (c.1.val,c.2.val) A M := by
  simp [RZArith.mod_adder_half, RZArith.one_cu_adder, RZArith.rz_adder, RZArith.rz_sub,
    mod_adder_half, one_cu_adder, rz_adder, rz_sub, sequence, erase, erase_qft_cu,
    erase_rz_adder', erase_rz_sub']

theorem erase_clean_hbit (x : Fin r) (c : Pos sizes) (M : Bits) (hn : 0 < sizes x) :
    erase (RZArith.clean_hbit x c M hn) =
      clean_hbit x.val (sizes x) (c.1.val,c.2.val) M := by
  simp [RZArith.clean_hbit, RZArith.rz_sub, clean_hbit, rz_sub, sequence, erase,
    erase_inverse, erase_qft_acu, erase_rz_sub']

theorem erase_mod_adder (x : Fin r) (c : Pos sizes) (A M : Bits) (hn : 0 < sizes x) :
    erase (RZArith.mod_adder x c A M hn) =
      mod_adder x.val (sizes x) (c.1.val,c.2.val) A M := by
  simp only [RZArith.mod_adder, mod_adder, erase, erase_mod_adder_half, erase_clean_hbit]

theorem mod_adder_wellFormed (x : Fin r) (c : Pos sizes) (A M : Bits) (hn : 0 < sizes x) :
    (RZArith.mod_adder x c A M hn).WellFormed := by
  have hA := RZArith.rz_adder'_wellFormed x (sizes x) (sizes x) A (le_refl _) (le_refl _)
  have hM := RZArith.rz_adder'_wellFormed x (sizes x) (sizes x) M (le_refl _) (le_refl _)
  have hSA := RZArith.rz_sub'_wellFormed x (sizes x) (sizes x) A (le_refl _) (le_refl _)
  have hSM := RZArith.rz_sub'_wellFormed x (sizes x) (sizes x) M (le_refl _) (le_refl _)
  simpa [RZArith.mod_adder, RZArith.mod_adder_half, RZArith.clean_hbit,
    RZArith.one_cu_adder, RZArith.rz_adder, RZArith.rz_sub, OQASM.Expr.WellFormed,
    RZArith.qft_cu_wellFormed, RZArith.qft_acu_wellFormed] using
    And.intro (And.intro (And.intro (And.intro hA hSM)
      (RZArith.qft_cu_wellFormed x c hn)) hM)
      (And.intro (And.intro hSA (RZArith.qft_acu_wellFormed x c hn))
        ((OQASM.Expr.wellFormed_inverse _).mpr hSA))

theorem elaborate_qft_cu (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    (qft_cu x.val (c.1.val,c.2.val) (sizes x)).elaborate sizes =
      some (RZArith.qft_cu x c hn) := by
  rw [← erase_qft_cu x c hn]
  exact elaborate_erase_of_wellFormed _ (RZArith.qft_cu_wellFormed x c hn)

theorem elaborate_qft_acu (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    (qft_acu x.val (c.1.val,c.2.val) (sizes x)).elaborate sizes =
      some (RZArith.qft_acu x c hn) := by
  rw [← erase_qft_acu x c hn]
  exact elaborate_erase_of_wellFormed _ (RZArith.qft_acu_wellFormed x c hn)

theorem elaborate_mod_adder (x : Fin r) (c : Pos sizes) (A M : Bits) (hn : 0 < sizes x) :
    (mod_adder x.val (sizes x) (c.1.val,c.2.val) A M).elaborate sizes =
      some (RZArith.mod_adder x c A M hn) := by
  rw [← erase_mod_adder x c A M hn]
  exact elaborate_erase_of_wellFormed _ (mod_adder_wellFormed x c A M hn)

theorem mod_adder_sem {e : OQASM.Expr sizes} (s : State k sizes) (x : Fin r) (c : Pos sizes)
    (a b m : Nat) (hn : 0 < sizes x)
    (he : (mod_adder x.val (sizes x) (c.1.val,c.2.val) (nat2fb a) (nat2fb m)).elaborate sizes =
      some e)
    (hc : c.1 ≠ x) (hk : sizes x < k) (phase : Phase k) (hflag : s c = .nor false phase)
    (hm : m < 2^(sizes x-1)) (ha : a < m) (hb : b < m) :
    e.eval (putPhi s x (BitVec.ofNat (sizes x) b)) =
      putPhi s x (BitVec.ofNat (sizes x) ((a+b)%m)) := by
  have hh := elaborate_mod_adder x c (nat2fb a) (nat2fb m) hn
  rw [he] at hh
  cases Option.some.inj hh
  exact RZArith.mod_adder_sem s x c a b m hn hc hk phase hflag hm ha hb

theorem erase_rz_modmult' (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (n : Nat) (hn : n ≤ sizes y) :
    erase (RZArith.rz_modmult' y x c A M hy hwidth n hn) =
      rz_modmult' y.val x.val n (sizes y) (c.1.val,c.2.val) A M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RZArith.rz_modmult', rz_modmult', erase, ih, erase_mod_adder]
    rfl

theorem erase_rz_modmult_half (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    erase (RZArith.rz_modmult_half y x c A M hy hwidth) =
      rz_modmult_half y.val x.val (sizes y) (c.1.val,c.2.val) A M := by
  simp [RZArith.rz_modmult_half, rz_modmult_half, sequence, erase, erase_rz_modmult']

theorem erase_rz_modmult_full (y x : Fin r) (c : Pos sizes) (A Ainv M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    erase (RZArith.rz_modmult_full y x c A Ainv M hy hwidth) =
      rz_modmult_full y.val x.val (sizes y) (c.1.val,c.2.val) A Ainv M := by
  simp only [RZArith.rz_modmult_full, rz_modmult_full, erase, erase_inverse, erase_rz_modmult_half]
  rw [hwidth]

theorem rz_modmult'_wellFormed (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (n : Nat) (hn : n ≤ sizes y) :
    (RZArith.rz_modmult' y x c A M hy hwidth n hn).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih (by omega), mod_adder_wellFormed y c _ _ hy⟩

theorem rz_modmult_half_wellFormed (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (RZArith.rz_modmult_half y x c A M hy hwidth).WellFormed := by
  exact ⟨⟨⟨le_refl _, hy⟩, rz_modmult'_wellFormed y x c A M hy hwidth _ (le_refl _)⟩,
    ⟨le_refl _, hy⟩⟩

theorem elaborate_rz_modmult' (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (n : Nat) (hn : n ≤ sizes y) :
    (rz_modmult' y.val x.val n (sizes y) (c.1.val,c.2.val) A M).elaborate sizes =
      some (RZArith.rz_modmult' y x c A M hy hwidth n hn) := by
  rw [← erase_rz_modmult' y x c A M hy hwidth n hn]
  exact elaborate_erase_of_wellFormed _ (rz_modmult'_wellFormed y x c A M hy hwidth n hn)

theorem elaborate_rz_modmult_half (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (rz_modmult_half y.val x.val (sizes y) (c.1.val,c.2.val) A M).elaborate sizes =
      some (RZArith.rz_modmult_half y x c A M hy hwidth) := by
  rw [← erase_rz_modmult_half y x c A M hy hwidth]
  exact elaborate_erase_of_wellFormed _ (rz_modmult_half_wellFormed y x c A M hy hwidth)

theorem elaborate_rz_modmult_full (y x : Fin r) (c : Pos sizes) (A Ainv M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (rz_modmult_full y.val x.val (sizes y) (c.1.val,c.2.val) A Ainv M).elaborate sizes =
      some (RZArith.rz_modmult_full y x c A Ainv M hy hwidth) := by
  rw [← erase_rz_modmult_full y x c A Ainv M hy hwidth]
  apply elaborate_erase_of_wellFormed
  exact ⟨rz_modmult_half_wellFormed y x c A M hy hwidth,
    (OQASM.Expr.wellFormed_inverse _).mpr
      (rz_modmult_half_wellFormed x y c Ainv M (by omega) hwidth.symm)⟩

theorem rz_modmult_half_sem {e : OQASM.Expr sizes} (s : State k sizes)
    (y x : Fin r) (c : Pos sizes) (A M B : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (he : (rz_modmult_half y.val x.val (sizes y) (c.1.val,c.2.val) A M).elaborate sizes = some e)
    (hxy : x ≠ y) (hc : c.1 ≠ y) (hk : sizes y < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hM : M < 2^(sizes y-1)) (hB : B < M) :
    e.eval (putNormalBE s y (BitVec.ofNat (sizes y) B)) =
      putNormalBE s y (BitVec.ofNat (sizes y) ((B + A*(normalWordBE s x).toNat)%M)) := by
  have hh := elaborate_rz_modmult_half y x c A M hy hwidth
  rw [he] at hh
  cases Option.some.inj hh
  exact RZArith.rz_modmult_half_sem s y x c A M B hy hwidth hxy hc hk phase hflag hM hB

end VQO.RZArith.Raw
