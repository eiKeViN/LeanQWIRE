/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Syntax
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-! # Literal OQIMP bit functions

The source uses unbounded `Nat → Bool`, with explicit cuts. In particular binary
addition is *not* silently truncated; unsupported operators return zero, exactly
as `OQIMP.v` at e57d3fc. Fixed point constants reverse their finite prefix.
-/

@[expose] public section
namespace VQO.OQIMP

def cut (f : Bits) (n : Nat) : Bits := fun i => if i < n then f i else false
def natToBits (n : Nat) : Bits := n.testBit
def bitsToNat (f : Bits) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsToNat f n + (if f n then 1 else 0) * 2 ^ n
def reverseBits (n : Nat) (f : Bits) : Bits :=
  fun i => if i < n then f (n - 1 - i) else f i
def negateBits (n : Nat) (f : Bits) : Bits :=
  fun i => if i < n then !f i else f i
def carry (b : Bool) (f g : Bits) : Nat → Bool
  | 0 => b
  | n + 1 => (f n && g n) ^^ (g n && carry b f g n) ^^ (f n && carry b f g n)
def sumBits (b : Bool) (f g : Bits) : Bits := fun i => carry b f g i ^^ f i ^^ g i
def binXor (f g : Bits) (n : Nat) : Bits := cut (fun i => f i ^^ g i) n
def lRotate (f : Bits) (n : Nat) : Bits := fun i => f ((i + n - 1) % n)

def applyUnary (op : QOp) (size : Nat) (t : BType) (x y : Bits) : Bits :=
  match op with
  | .nadd | .fadd => cut (sumBits false x y) size
  | .nsub | .fsub => cut (sumBits true (negateBits size x) y) size
  | .qxor => binXor y x (if t = .bl then 1 else size)
  | .nfac => natToBits ((bitsToNat x size).factorial % 2 ^ size)
  | .fdiv => natToBits (bitsToNat y size / bitsToNat x size)
  | _ => natToBits 0

def applyBin (op : QOp) (size : Nat) (_t : BType) (x y z : Bits) : Bits :=
  match op with
  | .nadd | .fadd => sumBits false y z
  | .nsub | .fsub => sumBits true y (negateBits size z)
  | .nmul => binXor x (natToBits ((bitsToNat y size * bitsToNat z size) % 2 ^ size)) size
  | .ndiv => binXor x (natToBits (bitsToNat y size / bitsToNat z size)) size
  | .nmod => binXor x (natToBits (bitsToNat y size % bitsToNat z size)) size
  | .fmul => binXor x (natToBits ((bitsToNat y size * bitsToNat z size) / 2 ^ size)) size
  | .fndiv => natToBits ((bitsToNat y size * bitsToNat z size) / 2 ^ size)
  | _ => natToBits 0

@[simp] theorem cut_apply_ge (f : Bits) {n i : Nat} (h : n ≤ i) : cut f n i = false := by
  simp [cut, Nat.not_lt.mpr h]
@[simp] theorem cut_apply_lt (f : Bits) {n i : Nat} (h : i < n) : cut f n i = f i := by
  simp [cut, h]
@[simp] theorem cut_cut (f : Bits) (n : Nat) : cut (cut f n) n = cut f n := by
  funext i; simp [cut]
@[simp] theorem binXor_self (f : Bits) (n : Nat) : binXor f f n = fun _ => false := by
  funext i; simp [binXor, cut]
theorem bitsToNat_lt (f : Bits) (n : Nat) : bitsToNat f n < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih => cases h : f n <;> simp [bitsToNat, h, pow_succ] <;> omega

end VQO.OQIMP
