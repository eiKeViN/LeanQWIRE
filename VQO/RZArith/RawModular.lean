/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Raw

/-! # Literal Fourier modular arithmetic source recipes

Source: `RZArith.v` 57–128 at the pinned VQO revision. These raw definitions
retain source offsets, supplied inverse constants and sequencing. Bounds and
modes are checked by `Raw.Expr.elaborate` and the OQASM mode checker; executable
acceptance alone does not certify numeric modular arithmetic preconditions.
-/

@[expose] public section
namespace VQO.RZArith.Raw

def rz_compare_half (x n : Nat) (c : Position) (M : Nat) : Expr :=
  sequence [rz_sub x n (nat2fb M), .rqft x n, cnot (x,0) c]

def rz_compare (x n : Nat) (c : Position) (M : Nat) : Expr :=
  let pre : Expr := .seq (rz_sub x n (nat2fb M)) (.rqft x n)
  .seq (rz_compare_half x n c M) pre.inverse

def qft_cu (x : Nat) (c : Position) (n : Nat) : Expr :=
  sequence [.rqft x n, cnot (x,0) c, .qft x n]

def qft_acu (x : Nat) (c : Position) (n : Nat) : Expr :=
  sequence [.rqft x n, sequence [.x (x,0), cnot (x,0) c, .x (x,0)], .qft x n]

def mod_adder_half (x n : Nat) (c : Position) (A M : Bits) : Expr :=
  sequence [rz_adder x n A, rz_sub x n M, qft_cu x c n, one_cu_adder x n c M]

def clean_hbit (x n : Nat) (c : Position) (M : Bits) : Expr :=
  sequence [rz_sub x n M, qft_acu x c n, (rz_sub x n M).inverse]

def mod_adder (x n : Nat) (c : Position) (A M : Bits) : Expr :=
  .seq (mod_adder_half x n c A M) (clean_hbit x n c A)

def rz_modmult' (y x : Nat) : Nat → Nat → Position → Nat → Nat → Expr
  | 0, _, _, _, _ => .skip
  | n+1, size, c, A, M => .seq (rz_modmult' y x n size c A M)
      (.cu (x,size-(n+1)) (mod_adder y size c (nat2fb ((2^n*A)%M)) (nat2fb M)))

def rz_modmult_half (y x size : Nat) (c : Position) (A M : Nat) : Expr :=
  sequence [.qft y size, rz_modmult' y x size size c A M, .rqft y size]

def rz_modmult_full (y x n : Nat) (c : Position) (A Ainv M : Nat) : Expr :=
  .seq (rz_modmult_half y x n c A M) (rz_modmult_half x y n c Ainv M).inverse

def one_cu_sub (x n : Nat) (c : Position) (M : Bits) : Expr := .cu c (rz_sub x n M)

def rz_modadder_alt (c₁ : Position) (x n : Nat) (c : Position) (A M : Bits) : Expr :=
  sequence [one_cu_adder x n c₁ A, rz_sub x n M, qft_cu x c n,
    one_cu_adder x n c M, one_cu_sub x n c₁ A, qft_acu x c n, one_cu_adder x n c₁ A]

def rz_modmult_alt' (y x : Nat) : Nat → Nat → Position → Nat → Nat → Expr
  | 0, _, _, _, _ => .skip
  | n+1, size, c, A, M => .seq (rz_modmult_alt' y x n size c A M)
      (rz_modadder_alt (x,size-(n+1)) y size c (nat2fb ((2^n*A)%M)) (nat2fb M))

def rz_modmult_half_alt (y x size : Nat) (c : Position) (A M : Nat) : Expr :=
  sequence [.qft y size, rz_modmult_alt' y x size size c A M, .rqft y size]

def rz_modmult_full_alt (y x n : Nat) (c : Position) (A Ainv M : Nat) : Expr :=
  .seq (rz_modmult_half_alt y x n c A M) (rz_modmult_half_alt x y n c Ainv M).inverse

end VQO.RZArith.Raw
