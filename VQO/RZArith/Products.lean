/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Raw

/-! # Literal late RZArith product constructions

Source: `RZArith.v` 2892–2987 and 4539–4582 at the pinned VQO revision.
These are actual OQASM recipes, with truncation at each source step. In
particular `flt_mult` deliberately retains the source's absence of QFT/RQFT;
its successful bounds translation does not certify a normal-mode program.
No universal whole-product arithmetic specification is asserted here.
The source full fixed-point construction also retains its cleanup order:
the two-bit clean-workword instance with inputs one and one returns multiplicand
two and accumulator two. The regression records this literal behavior explicitly.
-/

@[expose] public section
namespace VQO.RZArith.Raw

def nat_mult' : Nat → Nat → Nat → Nat → Bits → Expr
  | 0, _, _, _, _ => .skip
  | n+1, size, x, ex, M => .seq (one_cu_adder ex size (x,n) M)
      (nat_mult' n size x ex (cut_n (times_two_spec M) size))

def nat_mult (size x re : Nat) (M : Bits) : Expr :=
  let pre := .seq (.rev x) (.rev re)
  sequence [pre, .qft re size, nat_mult' size size x re M, .rqft re size, pre.inverse]

def nat_mult_out (size : Nat) (M : Bits) : Expr := nat_mult size 0 1 M

def flt_mult' : Nat → Nat → Nat → Nat → Bits → Expr
  | 0, _, _, _, _ => .skip
  | n+1, size, x, ex, M => .seq (one_cu_adder ex size (x,size-(n+1)) M)
      (flt_mult' n size x ex (cut_n (div_two_spec M) size))

def flt_mult (size x re : Nat) (M : Bits) : Expr :=
  let pre := .seq (.rev x) (.rev re)
  sequence [pre, flt_mult' size size x re M, pre.inverse]

def rz_full_adder_i (size re y : Nat) : Nat → Nat → Expr
  | 0, _ => .skip
  | n+1, i => .seq (rz_full_adder_i size re y n i)
      (.cu (y,n) (.sr (size-(n+1)-i) re))

def one_cu_full_adder_i (c : Position) (re y size n i : Nat) : Expr :=
  .cu c (rz_full_adder_i size re y n i)

def nat_full_mult' : Nat → Nat → Nat → Nat → Nat → Expr
  | 0, _, _, _, _ => .skip
  | n+1, size, x, y, re => .seq (nat_full_mult' n size x y re)
      (one_cu_full_adder_i (x,size-(n+1)) re y size (size-n) n)

def nat_full_mult (size x y re : Nat) : Expr :=
  sequence [.seq (.rev re) (.rev x), .qft re size,
    nat_full_mult' size size x y re, .rqft re size, .seq (.rev re) (.rev x)]

def nat_full_mult_out (size : Nat) : Expr := nat_full_mult size 0 1 2

def flt_full_mult' : Nat → Nat → Nat → Nat → Nat → Nat → Expr
  | 0, _, _, _, _, _ => .skip
  | n+1, size, x, y, re, ex => sequence [one_cu_full_adder (x,n) re size y,
      swap (y,size-1) (ex,n), .lshift y, flt_full_mult' n size x y re ex]

def flt_full_mult_quar (size x y re ex : Nat) : Expr :=
  flt_full_mult' size size x y re ex

def clean_high_flt : Nat → Nat → Nat → Nat → Expr
  | 0, _, _, _ => .skip
  | n+1, size, y, ex => sequence [clean_high_flt n size y ex,
      swap (y,size-1) (ex,n), .lshift y]

def flt_full_mult (size x y re ex : Nat) : Expr :=
  let pre := sequence [.rev re, .rev x, .rev y]
  sequence [pre, .qft re size,
    .seq (flt_full_mult_quar size x y re ex) (clean_high_flt size size y ex).inverse,
    .rqft re size, pre]

/-- Literal three-round fused add/multiply benchmark. -/
def nat_con_add_mult (n x y re : Nat) : Expr :=
  let round := [rz_full_adder re n x, .rev x, nat_full_mult' n n x y re, .rev x,
    rz_full_adder re n y, .rev y, nat_full_mult' n n y x re, .rev y]
  sequence ([.rev re, .qft re n] ++ round ++ round ++ round ++ [.rqft re n, .rev re])

def nat_con_add_mult_out (size : Nat) : Expr := nat_con_add_mult size 0 1 2

def nat_old_con_add_mult (n x y re : Nat) : Expr :=
  let round := [rz_full_adder_form re n x, nat_full_mult n x y re,
    rz_full_adder_form re n y, nat_full_mult n y x re]
  sequence (round ++ round ++ round)

def nat_old_con_add_mult_out (size : Nat) : Expr := nat_old_con_add_mult size 0 1 2

end VQO.RZArith.Raw
