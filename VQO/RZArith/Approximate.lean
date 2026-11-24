/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Raw

/-! # Literal approximate Fourier arithmetic recipes

Source: `RZArith.v` 4585–4666. `b` is the retained Fourier-prefix length.
This module preserves source truncating subtraction, the comparison SWAP and
the by-swap routines' access to index `n`. It asserts no approximation-error
theorem. Bounds and modes must both pass before native soundness is applied.
-/

@[expose] public section
namespace VQO.RZArith.Raw

def appx_full_adder' (x : Nat) : Nat → Nat → Nat → Nat → Expr
  | 0, _, _, _ => .skip
  | n+1, b, size, y => .seq
      (if n+1 ≤ b then .cu (y,(size-b)+n) (.sr (b-(n+1)) x) else .skip)
      (appx_full_adder' x n b size y)

def appx_full_adder (x n b y : Nat) : Expr := appx_full_adder' x n b n y

def appx_full_adder_form (x n b y : Nat) : Expr :=
  let pre := .seq (.rev x) (.qft x b)
  sequence [pre, appx_full_adder x n b y, pre.inverse]

def appx_full_adder_out (size b : Nat) : Expr := appx_full_adder_form 0 size b 1

def appx_adder' (x : Nat) : Nat → Nat → Bits → Expr → Expr
  | 0, _, _, acc => acc
  | n+1, b, M, acc => appx_adder' x n b M
      (.seq (if n+1 ≤ b ∧ M n then .sr (b-(n+1)) x else .skip) acc)

def appx_adder (x n b : Nat) (M : Bits) : Expr := appx_adder' x n b M .skip

def appx_adder_form (x n b : Nat) (M : Bits) : Expr :=
  let pre := .seq (.rev x) (.qft x b)
  sequence [pre, appx_adder x n b M, pre.inverse]

def appx_adder_out (size b : Nat) (M : Bits) : Expr := appx_adder_form 0 size b M

def appx_sub' (x : Nat) : Nat → Nat → Bits → Expr → Expr
  | 0, _, _, acc => acc
  | n+1, b, M, acc => appx_sub' x n b M
      (.seq (if n+1 ≤ b ∧ M n then .srr (b-(n+1)) x else .skip) acc)

def appx_sub (x n b : Nat) (M : Bits) : Expr := appx_sub' x n b M .skip

def appx_sub_form (x n b : Nat) (M : Bits) : Expr :=
  let pre := .seq (.rev x) (.qft x b)
  sequence [pre, appx_sub x n b M, pre.inverse]

def appx_sub_out (size b : Nat) (M : Bits) : Expr := appx_sub_form 0 size b M

def appx_compare_half3 (x n b : Nat) (c : Position) (M : Bits) : Expr :=
  sequence [appx_sub x n b M, .rqft x b, swap (x,0) c]

def appx_moder' : Nat → Nat → Nat → Nat → Nat → Bits → Expr
  | 0, _, _, _, _, _ => .skip
  | i+1, n, b, x, ex, M => sequence [appx_compare_half3 x n b (ex,i) M,
      .rshift x, .qft x (b-1), .cu (ex,i) (appx_adder x n (b-1) M), .x (ex,i),
      appx_moder' i n (b-1) x ex (cut_n (div_two_spec M) n)]

def nLshift (x : Nat) : Nat → Expr
  | 0 => .skip
  | n+1 => .seq (.lshift x) (nLshift x n)

def appx_div_mod (n x ex M : Nat) : Expr :=
  let i := findnum M (n-1)
  sequence [.rev x, .qft x n, appx_moder' (i+1) n n x ex (nat2fb (2^i*M)),
    .rqft x (n-(i+1)), nLshift x (i+1), .rev x]

/-- Source parameter `n` is the highest touched index, not the register width. -/
def rshift_by_swap : Nat → Nat → Expr
  | 0, _ => .skip
  | n+1, x => .seq (rshift_by_swap n x) (swap (x,n) (x,n+1))

def lshift_by_swap : Nat → Nat → Expr
  | 0, _ => .skip
  | n+1, x => .seq (swap (x,n) (x,n+1)) (lshift_by_swap n x)

def nLshift_a (x n : Nat) : Nat → Expr
  | 0 => .skip
  | step+1 => .seq (lshift_by_swap n x) (nLshift_a x n step)

def appx_moder'_a : Nat → Nat → Nat → Nat → Nat → Bits → Expr
  | 0, _, _, _, _, _ => .skip
  | i+1, n, b, x, ex, M => sequence [appx_compare_half3 x n b (ex,i) M,
      rshift_by_swap n x, .qft x (b-1),
      .cu (ex,i) (appx_adder x n (b-1) M), .x (ex,i),
      appx_moder'_a i n (b-1) x ex (cut_n (div_two_spec M) n)]

def appx_div_mod_a (n x ex M : Nat) : Expr :=
  let i := findnum M (n-1)
  sequence [.rev x, .qft x n, appx_moder'_a (i+1) n n x ex (nat2fb (2^i*M)),
    .rqft x (n-(i+1)), nLshift_a x n (i+1), .rev x]

def app_div_mod_out (size M : Nat) : Expr := appx_div_mod (size+1) 0 1 M
def app_div_mod_aout (size M : Nat) : Expr := appx_div_mod_a (size+1) 0 1 M

end VQO.RZArith.Raw
