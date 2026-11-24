/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Syntax

/-! # Checked coordinates for literal RZArith source constructions

The source uses natural-number register names and offsets. This small raw syntax
retains those operands until `Expr.elaborate` checks them against a finite schema.
In particular an out-of-range source operand is rejected, never clamped or
silently omitted. Source dummy-wire skips become OQASM's empty skip.
-/

@[expose] public section
namespace VQO.RZArith.Raw

abbrev Position := Nat × Nat
abbrev Bits := Nat → Bool

inductive Expr where
  | skip
  | x (p : Position)
  | cu (p : Position) (body : Expr)
  | rz (q : Nat) (p : Position)
  | rrz (q : Nat) (p : Position)
  | sr (q reg : Nat)
  | srr (q reg : Nat)
  | lshift (reg : Nat)
  | rshift (reg : Nat)
  | rev (reg : Nat)
  | qft (reg bound : Nat)
  | rqft (reg bound : Nat)
  | seq (first second : Expr)
  deriving DecidableEq, Repr

namespace Expr

def inverse : Expr → Expr
  | .skip => .skip
  | .x p => .x p
  | .cu p e => .cu p e.inverse
  | .rz q p => .rrz q p
  | .rrz q p => .rz q p
  | .sr q reg => .srr q reg
  | .srr q reg => .sr q reg
  | .lshift reg => .rshift reg
  | .rshift reg => .lshift reg
  | .rev reg => .rev reg
  | .qft reg b => .rqft reg b
  | .rqft reg b => .qft reg b
  | .seq a b => .seq b.inverse a.inverse

@[simp] theorem inverse_inverse (e : Expr) : e.inverse.inverse = e := by
  induction e <;> simp [inverse, *]

def register {r : Nat} (x : Nat) : Option (Fin r) :=
  if h : x < r then some ⟨x, h⟩ else none

def position {r : Nat} (sizes : Fin r → Nat) (p : Position) :
    Option (OQASM.Pos sizes) := do
  let x ← register p.1
  if h : p.2 < sizes x then some ⟨x, ⟨p.2, h⟩⟩ else none

/-- Bounds-only translation. Modes are checked separately by the OQASM checker. -/
def elaborate {r : Nat} (sizes : Fin r → Nat) : Expr → Option (OQASM.Expr sizes)
  | .skip => some .skip
  | .x p => return .x (← position sizes p)
  | .cu p e => return .cu (← position sizes p) (← elaborate sizes e)
  | .rz q p => return .rz q (← position sizes p)
  | .rrz q p => return .rrz q (← position sizes p)
  | .sr q reg => do
      let reg ← register reg
      if q < sizes reg then some (.sr q reg) else none
  | .srr q reg => do
      let reg ← register reg
      if q < sizes reg then some (.srr q reg) else none
  | .lshift reg => do
      let reg ← register reg
      if 0 < sizes reg then some (.lshift reg) else none
  | .rshift reg => do
      let reg ← register reg
      if 0 < sizes reg then some (.rshift reg) else none
  | .rev reg => do
      let reg ← register reg
      if 0 < sizes reg then some (.rev reg) else none
  | .qft reg b => do
      let reg ← register reg
      if b ≤ sizes reg ∧ 0 < sizes reg then some (.qft reg b) else none
  | .rqft reg b => do
      let reg ← register reg
      if b ≤ sizes reg ∧ 0 < sizes reg then some (.rqft reg b) else none
  | .seq a b => return .seq (← elaborate sizes a) (← elaborate sizes b)

end Expr

/-- The source's left-associative sequential composition. -/
def sequence : List Expr → Expr
  | [] => .skip
  | e :: es => es.foldl .seq e

def cnot (p q : Position) : Expr := .cu p (.x q)

def swap (p q : Position) : Expr :=
  if p = q then .skip else sequence [cnot p q, cnot q p, cnot p q]

def copyto (x y : Nat) : Nat → Expr
  | 0 => .skip
  | n + 1 => .seq (copyto x y n) (cnot (x, n) (y, n))

def negator0 : Nat → Nat → Expr
  | 0, _ => .skip
  | n + 1, x => .seq (negator0 n x) (.x (x, n))

def cut_n (f : Bits) (n : Nat) : Bits := fun i => if i < n then f i else false
def nat2fb (n : Nat) : Bits := n.testBit
def times_two_spec (f : Bits) : Bits := fun i => if i = 0 then false else f (i - 1)
def div_two_spec (f : Bits) : Bits := fun i => f (i + 1)

def findnum' : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, i => i
  | n + 1, x, y, i => if y ≤ x then i else findnum' n (2*x) y (i+1)

def findnum (x n : Nat) : Nat := findnum' n x (2^(n-1)) 0

/- Literal dependencies shared by the late source families. The bounded,
proof-oriented arithmetic API lives in `Constant` and `Variable`. -/
def rz_adder' (x : Nat) : Nat → Nat → Bits → Expr
  | 0, _, _ => .skip
  | n + 1, size, M => .seq (rz_adder' x n size M)
      (if M n then .sr (size - (n+1)) x else .skip)

def rz_adder (x n : Nat) (M : Bits) : Expr := rz_adder' x n n M

def rz_sub' (x : Nat) : Nat → Nat → Bits → Expr
  | 0, _, _ => .skip
  | n + 1, size, M => .seq (rz_sub' x n size M)
      (if M n then .srr (size - (n+1)) x else .skip)

def rz_sub (x n : Nat) (M : Bits) : Expr := rz_sub' x n n M

def rz_adder_form (x n : Nat) (M : Bits) : Expr :=
  let pre := .seq (.rev x) (.qft x n)
  sequence [pre, rz_adder x n M, pre.inverse]

def rz_sub_right (x n : Nat) (M : Bits) : Expr :=
  let pre := .seq (.rev x) (.qft x n)
  sequence [pre, rz_sub x n M, pre.inverse]

def one_cu_adder (x n : Nat) (c : Position) (M : Bits) : Expr :=
  .cu c (rz_adder x n M)

def rz_full_adder' (x : Nat) : Nat → Nat → Nat → Expr
  | 0, _, _ => .skip
  | n + 1, size, y => .seq (.cu (y,n) (.sr (size-(n+1)) x))
      (rz_full_adder' x n size y)

def rz_full_adder (x n y : Nat) : Expr := rz_full_adder' x n n y

def one_cu_full_adder (c : Position) (x n y : Nat) : Expr :=
  .cu c (rz_full_adder x n y)

def rz_full_adder_form (x n y : Nat) : Expr :=
  let pre := .seq (.rev x) (.qft x n)
  sequence [pre, rz_full_adder x n y, pre.inverse]

def rz_full_sub' (x : Nat) : Nat → Nat → Nat → Expr
  | 0, _, _ => .skip
  | n + 1, size, y => .seq (.cu (y,n) (.srr (size-(n+1)) x))
      (rz_full_sub' x n size y)

def rz_full_sub (x n y : Nat) : Expr := rz_full_sub' x n n y

def rz_full_sub_form (x n y : Nat) : Expr :=
  let pre := .seq (.rev x) (.qft x n)
  sequence [pre, rz_full_sub x n y, pre.inverse]

end VQO.RZArith.Raw
