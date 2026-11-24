/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.RZArith.Products
import VQO.RZArith.Division
import VQO.RZArith.Approximate
import VQO.RZArith.Checked

/-! # Checked literal late source families and source counterexamples -/

namespace VQOTests.RZArithLate
open VQO VQO.OQASM

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

private def sizes (r n : Nat) : Fin r → Nat := fun _ => n
private def nor (r : Nat) : ModeEnv r := fun _ => .nor

private def accepted {r : Nat} (n : Nat) (raw : RZArith.Raw.Expr) : Bool :=
  (raw.check (sizes r n) (nor r)).isSome

private def source {r n : Nat} (words : Fin r → Nat) : State 6 (sizes r n) :=
  fun p => .nor ((words p.1).testBit p.2.val) 0

private def execute {r n : Nat} (raw : RZArith.Raw.Expr) (words : Fin r → Nat) :
    State 6 (sizes r n) :=
  ((raw.elaborate (sizes r n)).getD .skip).eval (source words)

private def read {r n : Nat} (s : State 6 (sizes r n)) (x : Fin r) : Nat :=
  (BitVec.ofFnBE (fun i => (s ⟨x,i⟩).bit)).reverse.toNat

example : accepted (r := 2) 2 (RZArith.Raw.nat_mult 2 0 1 (RZArith.Raw.nat2fb 11)) := by decide
example : accepted (r := 3) 2 (RZArith.Raw.nat_full_mult 2 0 1 2) := by decide
example : accepted (r := 4) 2 (RZArith.Raw.flt_full_mult 2 0 1 2 3) := by decide
example : accepted (r := 3) 2 (RZArith.Raw.nat_con_add_mult 2 0 1 2) := by decide
example : accepted (r := 3) 2 (RZArith.Raw.nat_old_con_add_mult 2 0 1 2) := by decide
example : accepted (r := 3) 3 (RZArith.Raw.rz_div 3 0 1 2 3) := by decide
example : accepted (r := 2) 3 (RZArith.Raw.rz_div_mod 3 0 1 3) := by decide
example : accepted (r := 2) 3 (RZArith.Raw.appx_div_mod 3 0 1 3) := by decide
example : accepted (r := 2) 3 (RZArith.Raw.appx_full_adder_form 0 3 2 1) := by decide
example : accepted (r := 1) 3 (RZArith.Raw.appx_adder_form 0 3 0 (RZArith.Raw.nat2fb 7)) := by decide
example : accepted (r := 1) 3 (RZArith.Raw.appx_sub_form 0 3 2 (RZArith.Raw.nat2fb 7)) := by decide

/-- Literal fixed-point constant multiplication has SR under normal-mode `Rev`. -/
example : ¬ accepted (r := 2) 2 (RZArith.Raw.flt_mult 2 0 1 (RZArith.Raw.nat2fb 3)) := by decide

/-- The full comparator transforms its addend to Phi, then uses it as a control. -/
example : ¬ accepted (r := 3) 2 (RZArith.Raw.rz_full_comparator 0 2 (2,0) 1) := by decide

/-- The source modulo wrapper attempts CNOT from the still-Fourier remainder. -/
example : ¬ accepted (r := 3) 3 (RZArith.Raw.rz_moder 3 0 1 2 3) := by decide

/-- The source `rz_div` zero-divisor search requests a fourth quotient bit. -/
example : (RZArith.Raw.rz_div 3 0 1 2 0).elaborate (sizes 3 3) = none := by decide

/-- The source extraction endpoint and allocation helper use different widths. -/
example : (RZArith.Raw.rz_div_out 2 3).elaborate (sizes 3 2) = none := by decide

/-- By-swap parameter 2 touches index 2, so a width-2 register is rejected. -/
example : (RZArith.Raw.rshift_by_swap 2 0).elaborate (sizes 1 2) = none := by decide
example : (RZArith.Raw.lshift_by_swap 2 0).elaborate (sizes 1 2) = none := by decide
example : accepted (r := 1) 3 (RZArith.Raw.rshift_by_swap 2 0) := by decide
example : accepted (r := 1) 3 (RZArith.Raw.lshift_by_swap 2 0) := by decide
example : (RZArith.Raw.appx_div_mod_a 3 0 1 3).elaborate (sizes 2 3) = none := by decide

/-- Oversized constants are truncated by the actual finite construction. -/
example : read (execute (n := 2) (RZArith.Raw.nat_mult 2 0 1 (RZArith.Raw.nat2fb 11))
    (fun i : Fin 2 => if i = 0 then 3 else 1)) 1 = 2 := by decide

example : read (execute (n := 2) (RZArith.Raw.nat_full_mult 2 0 1 2)
    (fun i : Fin 3 => if i = 2 then 1 else 3)) 2 = 2 := by decide

/-- Source complement after x-M gives M-x-1, including this concrete off-by-one. -/
example : read (execute (n := 2) (RZArith.Raw.rz_sub_left (RZArith.Raw.nat2fb 3) 0 2)
    (fun _ : Fin 1 => 1)) 0 = 1 := by decide

/-- The source quotient wrapper's shifted divisor can exceed the sign capacity. -/
example : read (execute (n := 3) (RZArith.Raw.rz_div 3 0 1 2 3)
    (fun _ : Fin 3 => 0)) 1 = 2 := by decide

/-- Literal full fixed-point multiplication reverses the multiplicand's final bits. -/
private def fixedOut := execute (n := 2) (RZArith.Raw.flt_full_mult 2 0 1 2 3)
  (fun i : Fin 4 => if i < 2 then 1 else 0)

example : read fixedOut 0 = 1 ∧ read fixedOut 1 = 2 ∧
    read fixedOut 2 = 2 ∧ read fixedOut 3 = 0 := by decide

/-- Retaining two Fourier bits adds a shifted two-bit constant and preserves bit 0. -/
example : read (execute (n := 3) (RZArith.Raw.appx_adder_form 0 3 2 (RZArith.Raw.nat2fb 3))
    (fun _ : Fin 1 => 1)) 0 = 7 := by decide

example : read (execute (n := 3) (RZArith.Raw.appx_full_adder_form 0 3 2 1)
    (fun i : Fin 2 => if i = 0 then 1 else 3)) 0 = 3 := by decide

private def multiply := RZArith.Raw.nat_full_mult 2 0 1 2
private def certificate : RZArith.Raw.Checked (sizes 3 2) (nor 3) multiply :=
  (multiply.check (sizes 3 2) (nor 3)).get (by decide)

/-- This literal source product uses the existing exact full-vector theorem. -/
example (s : State 6 (sizes 3 2)) (hs : State.Invariant (nor 3) s)
    (L : Layout (sizes 3 2)) :
    (certificate.compile L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (certificate.compile L).layoutOut (certificate.expr.eval s) := by
  apply certificate.compile_sound (by decide) ?_ s hs L
  intro x b h
  simp [nor] at h

end VQOTests.RZArithLate
