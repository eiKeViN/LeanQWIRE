/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Basic
public import Mathlib.Data.List.Basic

/-! # Source-style first-reference matching -/

@[expose] public section
namespace VOQC
open SQIR

/-- None of the instructions in a list references a selected operand. -/
def NoRef {n} (q : Fin n) (l : Circuit n) : Prop := ∀ g ∈ l, q ∉ g.support

instance {n} (q : Fin n) (l : Circuit n) : Decidable (NoRef q l) :=
  inferInstanceAs (Decidable (∀ g ∈ l, q ∉ g.support))

@[simp] theorem noRef_nil {n} (q : Fin n) : NoRef q [] := by simp [NoRef]
@[simp] theorem noRef_append {n} (q : Fin n) (l r : Circuit n) :
    NoRef q (l ++ r) ↔ NoRef q l ∧ NoRef q r := by simp [NoRef, or_imp, forall_and]

/-- First touching instruction, with an exact lossless split and a disjoint skipped prefix. -/
structure Next {n} (q : Fin n) (input : Circuit n) where
  before : Circuit n
  gate : Gate n
  rest : Circuit n
  reconstruct : input = before ++ gate :: rest
  skipped : NoRef q before
  touches : q ∈ gate.support

def nextOn {n} (q : Fin n) : (input : Circuit n) → Option (Next q input)
  | [] => none
  | g :: tail =>
    if h : q ∈ g.support then
      some ⟨[], g, tail, rfl, noRef_nil q, h⟩
    else
      match nextOn q tail with
      | none => none
      | some m => some ⟨g :: m.before, m.gate, m.rest,
          by simp only [List.cons_append]; rw [← m.reconstruct],
          by simpa [NoRef] using And.intro h m.skipped, m.touches⟩

end VOQC
