/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Ingest.Circuit

/-! # Checked source-style opcode and operand-list import

The opcode carries its arity. Exact-length operand lists are checked against the
existing SQIR natural-number boundary; out-of-range and aliased operands fail.
-/
@[expose] public section
namespace VyZX
open SQIR

inductive GateOpcode : Nat → Type where
  | h : GateOpcode 1
  | x : GateOpcode 1
  | z : GateOpcode 1
  | phase (a : ℚ) : GateOpcode 1
  | cx : GateOpcode 2

def GateOpcode.toRaw {k : Nat} : GateOpcode k → List Nat → Option RawGate
  | .h, [q] => some (.h q)
  | .x, [q] => some (.x q)
  | .z, [q] => some (.z q)
  | .phase a, [q] => some (.phase a q)
  | .cx, [c, t] => some (.cx c t)
  | _, _ => none

def GateOpcode.checkedGate {k : Nat} (n : Nat) (op : GateOpcode k) (qs : List Nat) :
    Option (Gate n) := (op.toRaw qs).bind (RawGate.check n)

/-- Every live operand occurs once and is in range; the list has the opcode's exact arity. -/
theorem GateOpcode.checkedGate_isSome_iff {k : Nat} (n : Nat) (op : GateOpcode k)
    (qs : List Nat) :
    (op.checkedGate n qs).isSome = true ↔
      qs.length = k ∧ (∀ q ∈ qs, q < n) ∧ qs.Nodup := by
  cases op <;>
    rcases qs with _ | ⟨q, _ | ⟨r, _ | ⟨s, rest⟩⟩⟩ <;>
    simp [checkedGate, toRaw, RawGate.check, List.nodup_cons, and_assoc]
  split_ifs <;> simp_all

noncomputable def ZX.ingestOperands {k : Nat} (n : Nat) (op : GateOpcode k)
    (qs : List Nat) : Option (ZX n n) := (op.checkedGate n qs).map ingestGate

theorem ZX.ingestOperands_isSome_iff {k : Nat} (n : Nat) (op : GateOpcode k)
    (qs : List Nat) :
    (ingestOperands n op qs).isSome = true ↔
      qs.length = k ∧ (∀ q ∈ qs, q < n) ∧ qs.Nodup := by
  simpa only [ingestOperands, Option.isSome_map] using op.checkedGate_isSome_iff n qs

theorem ZX.ingestOperands_correct {k n : Nat} (op : GateOpcode k) (qs : List Nat)
    (d : ZX n n) (h : ingestOperands n op qs = some d) :
    ∃ g : Gate n, op.checkedGate n qs = some g ∧ d.denote = g.matrix.val := by
  unfold ingestOperands at h
  cases hg : op.checkedGate n qs with
  | none => simp [hg] at h
  | some g =>
    simp only [hg, Option.map_some, Option.some.injEq] at h
    subst d
    exact ⟨g, rfl, denote_ingestGate g⟩

end VyZX
