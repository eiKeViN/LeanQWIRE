/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Raw

/-! # Literal source comparison and division recipes

Source: `RZArith.v` 4436–4536. These definitions preserve the source recipes,
including `rz_full_comparator`'s Fourier-mode control and `rz_moder`'s attempted
copy from a Fourier register. Bounds acceptance alone gives neither a mode nor
a numeric correctness certificate. `rz_div` and `rz_div_mod` have separate
checked normal-mode instances in the regressions.
The literal `rz_div` also retains its `findnum M n` choice: at width three,
divisor three and clean zero input/output it copies quotient two. Mode
acceptance is therefore intentionally separate from a quotient specification.
-/

@[expose] public section
namespace VQO.RZArith.Raw

/-- Source recipe; its arithmetic result is `M-x-1`, not `M-x`. -/
def rz_sub_left (M : Bits) (x n : Nat) : Expr :=
  let pre := .seq (.rev x) (.qft x n)
  sequence [pre, rz_sub x n M, pre.inverse, negator0 n x]

def rz_comparator (x n : Nat) (c : Position) (M : Nat) : Expr :=
  let pre := sequence [.rev x, .qft x n, rz_sub x n (nat2fb M), .rqft x n]
  sequence [pre, cnot (x,0) c, pre.inverse]

/-- Literal source construction: mode checking rejects positive-width instances. -/
def rz_full_comparator (x n : Nat) (c : Position) (y : Nat) : Expr :=
  let pre := sequence [.seq (.rev x) (.rev y), .qft x n, .qft y n,
    rz_full_sub x n y, .rqft x n]
  sequence [pre, cnot (x,0) c, pre.inverse]

def rz_compare_half3 (x n : Nat) (c : Position) (M : Bits) : Expr :=
  sequence [rz_sub x n M, .rqft x n, cnot (x,0) c]

def rz_compare_half2 (x n : Nat) (c : Position) (M : Bits) : Expr :=
  sequence [rz_sub x n M, .rqft x n,
    sequence [.x (x,0), cnot (x,0) c, .x (x,0)]]

def rz_moder' : Nat → Nat → Nat → Nat → Bits → Expr
  | 0, _, _, _, _ => .skip
  | i+1, n, x, ex, M => sequence [rz_compare_half3 x n (ex,i) M, .qft x n,
      .cu (ex,i) (rz_adder x n M), .x (ex,i),
      rz_moder' i n x ex (cut_n (div_two_spec M) n)]

/-- Source modulo compute/copy/uncompute. Its copy reads Phi `x`. -/
def rz_moder (n x re ex M : Nat) : Expr :=
  let i := findnum M n
  let pre := .seq (.seq (.rev x) (.rev re)) (.qft x n)
  let body := rz_moder' (i+1) n x ex (nat2fb (2^i*M))
  sequence [pre, body, copyto x re n, body.inverse, pre.inverse]

def rz_moder_out (size M : Nat) : Expr := rz_moder (size+1) 0 1 2 M

def rz_div (n x re ex M : Nat) : Expr :=
  let i := findnum M n
  let pre := .seq (.rev x) (.qft x n)
  let body := rz_moder' (i+1) n x ex (nat2fb (2^i*M))
  sequence [pre, body, copyto ex re n, body.inverse, pre.inverse]

def rz_div_out (size M : Nat) : Expr := rz_div (size+1) 0 1 2 M

def rz_div_mod (n x ex M : Nat) : Expr :=
  let i := findnum M (n-1)
  let pre := .seq (.rev x) (.qft x n)
  sequence [pre, rz_moder' (i+1) n x ex (nat2fb (2^i*M)), pre.inverse]

def rz_div_mod_out (size M : Nat) : Expr := rz_div_mod (size+1) 0 1 M

end VQO.RZArith.Raw
