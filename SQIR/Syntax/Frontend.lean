/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Basic

/-! # Checked import of external indexed gate lists

The external representation retains natural-number operands. Successful checking preserves
every instruction and its operand order, and succeeds exactly when all instructions satisfy
the register bounds and CNOT distinctness condition.
-/

@[expose] public section

namespace SQIR

abbrev RawCircuit := List RawGate

def Circuit.erase {n : Nat} (c : Circuit n) : RawCircuit := c.map Gate.erase

/-- Every intrinsically valid gate survives export and rechecking unchanged. -/
@[simp] theorem Gate.check_erase {n : Nat} (g : Gate n) :
    g.erase.check n = some g := by
  cases g with
  | h q | x q | z q | phase _ q => simp [Gate.erase, RawGate.check, q.isLt]
  | cx c t distinct =>
    have hct : c.val ≠ t.val := fun h => distinct (Fin.ext h)
    simp [Gate.erase, RawGate.check, c.isLt, t.isLt, hct]

/-- Raw input has a syntactic adjoint without requiring any parameter approximation. -/
def RawCircuit.dagger (c : RawCircuit) : RawCircuit := c.reverse.map RawGate.dagger

@[simp] theorem Circuit.erase_dagger {n : Nat} (c : Circuit n) :
    c.dagger.erase = c.erase.dagger := by
  simp [Circuit.erase, Circuit.dagger, RawCircuit.dagger, List.map_reverse, List.map_map,
    Function.comp_def]

/-- Checking commutes with taking the exact primitive adjoint. -/
theorem RawGate.check_dagger (n : Nat) (g : RawGate) :
    g.dagger.check n = (g.check n).map Gate.dagger := by
  cases g <;> simp only [RawGate.check, RawGate.dagger] <;> split_ifs <;> rfl

def RawCircuit.WellFormed (n : Nat) (c : RawCircuit) : Prop :=
  ∀ g ∈ c, g.WellFormed n

@[simp] theorem RawCircuit.wellFormed_nil (n : Nat) :
    WellFormed n [] := by simp [WellFormed]

@[simp] theorem RawCircuit.wellFormed_cons (n : Nat) (g : RawGate) (c : RawCircuit) :
    WellFormed n (g :: c) ↔ g.WellFormed n ∧ WellFormed n c := by
  simp [WellFormed]

/-- Executable all-or-nothing checking; no invalid gate is dropped or reinterpreted. -/
def RawCircuit.check (n : Nat) : RawCircuit → Option (Circuit n)
  | [] => some []
  | g :: c => do
    let g' ← g.check n
    let c' ← check n c
    pure (g' :: c')

/-- Export and checked import round-trip on every intrinsically valid circuit. -/
@[simp] theorem Circuit.check_erase {n : Nat} (c : Circuit n) :
    RawCircuit.check n c.erase = some c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    change RawCircuit.check n (c.map Gate.erase) = some c at ih
    simp [Circuit.erase, RawCircuit.check, ih]

/-- The list checker accepts exactly the pointwise well-formed inputs. -/
@[simp] theorem RawCircuit.check_isSome_iff (n : Nat) (c : RawCircuit) :
    (check n c).isSome = true ↔ WellFormed n c := by
  induction c with
  | nil => simp [check]
  | cons g c ih =>
    cases hg : g.check n <;> cases hc : check n c <;>
      simp_all [check, ← RawGate.check_isSome_iff]

/-- A successful check preserves the exact complete external instruction sequence. -/
theorem RawCircuit.erase_of_check {n : Nat} {c : RawCircuit} {checked : Circuit n}
    (h : check n c = some checked) : checked.erase = c := by
  induction c generalizing checked with
  | nil => simpa [check, Circuit.erase] using h.symm
  | cons g c ih =>
    cases hg : g.check n <;> cases hc : check n c <;> simp [check, hg, hc] at h
    next g' c' =>
      subst checked
      simp [Circuit.erase, RawGate.erase_of_check hg,
        show c'.map Gate.erase = c from ih hc]

/-- Checking does not change the gate count. -/
theorem RawCircuit.length_of_check {n : Nat} {c : RawCircuit} {checked : Circuit n}
    (h : check n c = some checked) : checked.length = c.length := by
  have he := congrArg List.length (erase_of_check h)
  simpa [Circuit.erase] using he

/-- The checked result is characterized by lossless reconstruction of the external input. -/
theorem RawCircuit.check_eq_some_iff {n : Nat} {c : RawCircuit} {checked : Circuit n} :
    check n c = some checked ↔ checked.erase = c := by
  constructor
  · exact erase_of_check
  · intro h
    rw [← h]
    exact Circuit.check_erase checked

end SQIR
