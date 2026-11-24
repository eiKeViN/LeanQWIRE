/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Raw

/-! # Literal classical OQIMP backend

These are the source `CLArith.v` recipes (27–77, 4477–4650), expressed in
natural-coordinate OQASM. Unlike the bounded RCIR API, the source width-zero
adder still touches offset zero. Elaboration/checking must reject invalid
coordinates; no wire is clamped and no scratch premise is silently repaired.
-/

@[expose] public section
namespace VQO.OQIMP.Classical
open VQO.RZArith.Raw

abbrev Expr := VQO.RZArith.Raw.Expr
abbrev Position := VQO.RZArith.Raw.Position
abbrev Bits := VQO.RZArith.Raw.Bits

def ccx (a b c : Position) : Expr := .cu a (.cu b (.x c))

def maj (a b c : Position) : Expr := sequence [cnot c b, cnot c a, ccx a b c]
def uma (a b c : Position) : Expr := sequence [ccx a b c, cnot c a, cnot a b]

def majSeq' : Nat → Nat → Nat → Position → Nat → Expr
  | 0, x, y, c, i => maj c (y,i) (x,0)
  | n+1, x, y, c, i => .seq (majSeq' n x y c i) (maj (x,n) (y,n+1+i) (x,n+1))

def umaSeq' : Nat → Nat → Nat → Position → Nat → Expr
  | 0, x, y, c, i => uma c (y,i) (x,0)
  | n+1, x, y, c, i => .seq (uma (x,n) (y,n+1+i) (x,n+1)) (umaSeq' n x y c i)

def adderI (n x y : Nat) (c : Position) (i : Nat) : Expr :=
  .seq (majSeq' (n-1) x y c i) (umaSeq' (n-1) x y c i)

def adder01 (n x y : Nat) (c : Position) : Expr := adderI n x y c 0

def highbit (n x : Nat) (c : Position) : Expr :=
  sequence [.x (x,n-1), .x c, cnot (x,n-1) c, .x c, .x (x,n-1)]

def highb01 (n x y : Nat) (c d : Position) : Expr :=
  let pre := majSeq' (n-1) x y c 0
  sequence [pre, highbit n x d, pre.inverse]

def comparator01 (n x y : Nat) (c d : Position) : Expr :=
  let pre := .seq (.x c) (negator0 n x)
  sequence [pre, highb01 n x y c d, pre.inverse]

def subtractor01 (n x y : Nat) (c : Position) : Expr :=
  let pre := .seq (.x c) (negator0 n x)
  sequence [pre, adder01 n x y c, pre.inverse]

/-- Source `init_v`, XOR initialization in increasing offset order. -/
def initV : Nat → Nat → Bits → Expr
  | 0, _, _ => .skip
  | n+1, x, v => if v n then .seq (initV n x v) (.x (x,n)) else initV n x v

def oneClCuAdder (control : Position) (ex re n : Nat) (c : Position) (M : Bits) : Expr :=
  .cu control (sequence [initV n ex M, adder01 n ex re c, initV n ex M])

def clNatMult' : Nat → Nat → Nat → Nat → Position → Bits → Expr
  | 0, _, _, _, _, _ => .skip
  | n+1, size, x, re, c, M => .seq (clNatMult' n size x re c M)
      (if M n then adderI (size-n) x re c n else .skip)

def clNatMult (size x re : Nat) (c : Position) (M : Bits) : Expr :=
  clNatMult' size size x re c M

def clFltMult' : Nat → Nat → Nat → Nat → Nat → Position → Bits → Expr
  | 0, _, _, _, _, _, _ => .skip
  | n+1, size, x, ex, re, c, M =>
      .seq (oneClCuAdder (x,size-(n+1)) ex re size c M)
        (clFltMult' n size x ex re c (cut_n (div_two_spec M) size))

def clFltMult (size x re ex : Nat) (c : Position) (M : Bits) : Expr :=
  clFltMult' size size x ex re c M

def clFullMult' : Nat → Nat → Nat → Nat → Nat → Position → Expr
  | 0, _, _, _, _, _ => .skip
  | n+1, size, x, y, re, c => .seq (clFullMult' n size x y re c)
      (.cu (y,n) (adderI (size-n) x re c n))

def clFullMult (size x y re : Nat) (c : Position) : Expr :=
  clFullMult' size size x y re c

def clfFullMult' : Nat → Nat → Nat → Nat → Nat → Nat → Position → Expr
  | 0, _, _, _, _, _, _ => .skip
  | n+1, size, x, y, re, ex, c => sequence [clfFullMult' n size x y re ex c,
      .cu (x,n) (adder01 size y re c), swap (y,0) (ex,n), .rshift y]

def cleanHighFlt : Nat → Nat → Nat → Expr
  | 0, _, _ => .skip
  | n+1, y, ex => sequence [cleanHighFlt n y ex, swap (y,0) (ex,n), .rshift y]

def clfFullMult (size x y re ex : Nat) (c : Position) : Expr :=
  .seq (clfFullMult' size size x y re ex c) (cleanHighFlt size y ex).inverse

def clModer' : Nat → Nat → Nat → Nat → Nat → Position → Bits → Expr
  | 0, _, _, _, _, _, _ => .skip
  | j+1, n, x, y, ex, c, M => sequence [initV n y M, .x (ex,j),
      comparator01 n y x c (ex,j), .cu (ex,j) (subtractor01 n y x c), initV n y M,
      clModer' j n x y ex c (cut_n (div_two_spec M) n)]

def clModer (n x re y ex : Nat) (c : Position) (M : Nat) : Expr :=
  let i := findnum M n
  let pre := clModer' (i+1) n x y ex c (nat2fb (2^i*M))
  sequence [pre, copyto x re n, pre.inverse]

def clDiv (n x re y ex : Nat) (c : Position) (M : Nat) : Expr :=
  let i := findnum M n
  let pre := clModer' (i+1) n x y ex c (nat2fb (2^i*M))
  sequence [pre, copyto ex re n, pre.inverse]

end VQO.OQIMP.Classical
