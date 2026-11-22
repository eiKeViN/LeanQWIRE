/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs

/-! # Fixed-register SQIR gate syntax

This intrinsically bounded fragment uses H, X, Z, rational multiples of π and CNOT. Source operand checks are retained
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
  | phase (angle : ℚ) (q : Fin n)
  | cx (control target : Fin n) (distinct : control ≠ target)
  deriving DecidableEq, Repr

/-- The positions on which a gate can act. -/
def Gate.support {n} : Gate n → Finset (Fin n)
  | .h q | .x q | .z q | .phase _ q => {q}
  | .cx c t _ => {c, t}

/-- Exact phase gates; the rational parameter is measured in multiples of π. -/
abbrev Gate.S {n} (q : Fin n) : Gate n := .phase (1 / 2) q
abbrev Gate.T {n} (q : Fin n) : Gate n := .phase (1 / 4) q
abbrev Gate.Sdg {n} (q : Fin n) : Gate n := .phase (-(1 / 2)) q
abbrev Gate.Tdg {n} (q : Fin n) : Gate n := .phase (-(1 / 4)) q

/-- The adjoint negates phase angles, rather than merely reversing gate order. -/
def Gate.dagger {n} : Gate n → Gate n
  | .h q => .h q
  | .x q => .x q
  | .z q => .z q
  | .phase a q => .phase (-a) q
  | .cx c t hct => .cx c t hct

@[simp] theorem Gate.dagger_S {n} (q : Fin n) : (Gate.S q).dagger = Gate.Sdg q := rfl
@[simp] theorem Gate.dagger_T {n} (q : Fin n) : (Gate.T q).dagger = Gate.Tdg q := rfl
@[simp] theorem Gate.dagger_Sdg {n} (q : Fin n) : (Gate.Sdg q).dagger = Gate.S q := by
  simp [S, dagger]
@[simp] theorem Gate.dagger_Tdg {n} (q : Fin n) : (Gate.Tdg q).dagger = Gate.T q := by
  simp [T, dagger]

@[simp] theorem Gate.dagger_dagger {n} (g : Gate n) : g.dagger.dagger = g := by
  cases g <;> simp [dagger]

@[simp] theorem Gate.support_dagger {n} (g : Gate n) : g.dagger.support = g.support := by
  cases g <;> rfl

/-- External gate syntax with unchecked natural-number operands. -/
inductive RawGate where
  | h (q : Nat)
  | x (q : Nat)
  | z (q : Nat)
  | phase (angle : ℚ) (q : Nat)
  | cx (control target : Nat)
  deriving DecidableEq, Repr

def Gate.erase {n} : Gate n → RawGate
  | .h q => .h q.val
  | .x q => .x q.val
  | .z q => .z q.val
  | .phase a q => .phase a q.val
  | .cx c t _ => .cx c.val t.val

/-- External adjoints retain their natural operands and negate only phase parameters. -/
def RawGate.dagger : RawGate → RawGate
  | .h q => .h q
  | .x q => .x q
  | .z q => .z q
  | .phase a q => .phase (-a) q
  | .cx c t => .cx c t

@[simp] theorem Gate.erase_dagger {n} (g : Gate n) :
    g.dagger.erase = g.erase.dagger := by cases g <;> rfl

/-- Bounds and operand separation, corresponding to the source's unitary typing checks. -/
def RawGate.WellFormed (n : Nat) : RawGate → Prop
  | .h q | .x q | .z q | .phase _ q => q < n
  | .cx c t => c < n ∧ t < n ∧ c ≠ t

instance (n : Nat) (g : RawGate) : Decidable (g.WellFormed n) := by
  cases g <;> simp only [RawGate.WellFormed] <;> infer_instance

/-- Check an external gate; neither out-of-range operands nor aliasing CNOT are accepted. -/
def RawGate.check (n : Nat) : RawGate → Option (Gate n)
  | .h q => if h : q < n then some (.h ⟨q, h⟩) else none
  | .x q => if h : q < n then some (.x ⟨q, h⟩) else none
  | .z q => if h : q < n then some (.z ⟨q, h⟩) else none
  | .phase a q => if h : q < n then some (.phase a ⟨q, h⟩) else none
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

/-- Reverse execution order and take each primitive's genuine adjoint. -/
def Circuit.dagger {n} (c : Circuit n) : Circuit n := c.reverse.map Gate.dagger

@[simp] theorem Circuit.dagger_nil {n} : dagger ([] : Circuit n) = [] := rfl

@[simp] theorem Circuit.dagger_cons {n} (g : Gate n) (gs : Circuit n) :
    dagger (g :: gs) = dagger gs ++ [g.dagger] := by
  simp [dagger]

@[simp] theorem Circuit.dagger_dagger {n} (c : Circuit n) : c.dagger.dagger = c := by
  simp [dagger, List.map_reverse, List.map_map, Function.comp_def]

end SQIR
