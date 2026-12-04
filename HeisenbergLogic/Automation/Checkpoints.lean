/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Generators

/-!
# Exact execution checkpoints

Finite branch codes freeze an actual execution result, including the classical predicate,
row phases, row order and every disjunct. The sequencing lemma retains the executor's own
outer duplicate-removal step rather than assuming a different execution association.
-/

@[expose] public section

namespace HeisenbergLogic.Automation

open Measurement Stabilizer

variable {n : Nat}

/-- Finite data for one complete symbolic branch, retaining the literal classical condition. -/
def branchCode (b : GeneratorBranch n) : ClassicalPred × List (Nat × List Pauli) :=
  (b.condition, b.rows.map PhasedPauli.code)

/-- Equal codes identify the complete branch, not only its denotation. -/
theorem branchCode_injective : Function.Injective (branchCode (n := n)) := by
  intro a b h
  cases a with
  | mk ac ar =>
    cases b with
    | mk bc br =>
      obtain ⟨hc, hr⟩ := Prod.mk.inj h
      have rows := PhasedPauli.rows_eq_of_codes_eq hr
      cases hc
      cases rows
      rfl

/-- Keep the complete order and multiplicity of the branch list in a finite code. -/
def branchCodes (bs : List (GeneratorBranch n)) :
    List (ClassicalPred × List (Nat × List Pauli)) := bs.map branchCode

theorem branchCodes_injective : Function.Injective (branchCodes (n := n)) := by
  intro a b h
  exact (List.map_inj_right (fun _ _ he => branchCode_injective he)).mp h

/-- A kernel-checked code comparison certifies the actual optional execution result. -/
theorem eq_some_of_branchCodes {actual : Option (List (GeneratorBranch n))}
    {expected : List (GeneratorBranch n)}
    (h : actual.map branchCodes = some (branchCodes expected)) : actual = some expected := by
  cases actual with
  | none => simp at h
  | some rows =>
    have he : rows = expected := branchCodes_injective (Option.some.inj h)
    exact congrArg some he

/-- Reuse an exact first-stage computation for a singleton input. The residual execution
and the original outer merge are both retained, including failure and zero-vector witnesses. -/
theorem forward_singleton_seq_of_prefix {p q : Program n} {b : GeneratorBranch n}
    {mid : List (GeneratorBranch n)} (hp : forwardBranch p b = some mid) :
    forward (.seq p q) [b] =
      (mapBranches (forwardBranch q) mid).map (fun out => merge (out ++ [])) := by
  change ((forwardBranch (.seq p q) b).bind
    (fun out => some (merge (out ++ [])))) = _
  change (((forwardBranch p b).bind (mapBranches (forwardBranch q))).bind
    (fun out => some (merge (out ++ [])))) = _
  rw [hp]
  cases hq : mapBranches (forwardBranch q) mid <;> simp only [Option.bind_some, hq] <;> rfl

end HeisenbergLogic.Automation
