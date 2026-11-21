/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic

/-! # Fixed-register SQIR gate syntax

This intrinsically bounded fragment uses H, X, Z and CNOT. Source operand checks are retained
at the raw-natural-number boundary. Empty circuits act as identity even at register width zero.
-/

@[expose] public section

namespace SQIR

/-- Computational-basis assignments to a fixed register; position zero is an explicit label. -/
abbrev Register (n : Nat) := Fin n → Bool

/-- CNOT requires distinct control and target positions. -/
inductive Gate (n : Nat) where
  | h (q : Fin n)
  | x (q : Fin n)
  | z (q : Fin n)
  | cx (control target : Fin n) (distinct : control ≠ target)
  deriving DecidableEq, Repr

/-- The positions on which a gate can act. -/
def Gate.support {n} : Gate n → Finset (Fin n)
  | .h q | .x q | .z q => {q}
  | .cx c t _ => {c, t}

/-- External gate syntax with unchecked natural-number operands. -/
inductive RawGate where
  | h (q : Nat)
  | x (q : Nat)
  | z (q : Nat)
  | cx (control target : Nat)
  deriving DecidableEq, Repr

def Gate.erase {n} : Gate n → RawGate
  | .h q => .h q.val
  | .x q => .x q.val
  | .z q => .z q.val
  | .cx c t _ => .cx c.val t.val

/-- Bounds and operand separation, corresponding to the source's unitary typing checks. -/
def RawGate.WellFormed (n : Nat) : RawGate → Prop
  | .h q | .x q | .z q => q < n
  | .cx c t => c < n ∧ t < n ∧ c ≠ t

instance (n : Nat) (g : RawGate) : Decidable (g.WellFormed n) := by
  cases g <;> simp only [RawGate.WellFormed] <;> infer_instance

/-- Check an external gate; neither out-of-range operands nor aliasing CNOT are accepted. -/
def RawGate.check (n : Nat) : RawGate → Option (Gate n)
  | .h q => if h : q < n then some (.h ⟨q, h⟩) else none
  | .x q => if h : q < n then some (.x ⟨q, h⟩) else none
  | .z q => if h : q < n then some (.z ⟨q, h⟩) else none
  | .cx c t =>
    if hc : c < n then
      if ht : t < n then
        if hct : c ≠ t then
          some (.cx ⟨c, hc⟩ ⟨t, ht⟩ (fun h => hct (congrArg Fin.val h)))
        else none
      else none
    else none

@[simp] theorem RawGate.check_isSome_iff (n : Nat) (g : RawGate) :
    (g.check n).isSome = true ↔ g.WellFormed n := by
  cases g <;> simp only [check, WellFormed] <;> split_ifs <;> simp_all

/-- Successful checking preserves the exact named gate and its operand order. -/
theorem RawGate.erase_of_check {n : Nat} {r : RawGate} {g : Gate n}
    (h : r.check n = some g) : g.erase = r := by
  cases r <;> simp only [check] at h <;> split_ifs at h <;>
    simp_all only [Option.some.injEq] <;> subst g <;> rfl

/-- Gate sequences execute from left to right. -/
abbrev Circuit (n : Nat) := List (Gate n)

end SQIR
