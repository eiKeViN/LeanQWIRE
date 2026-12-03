/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.Order.Setoid.FiniteGenerated
public import Mathlib.Data.Fintype.Prod

/-!
# Cached decisions for finite vertex identification

The generated relation has a compact mathematical definition, but recursively deciding that
definition repeats the same previous-class queries. A finite relation table stores each
stage once. Its membership is proved equivalent to the original relation, so quotient
vertices and all quotient theorems retain their existing definitions.
-/

@[expose] public section

universe u

namespace Setoid.FiniteGenerated

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A finite truth table for the generated equivalence relation. Each merge reads the
previous table instead of recursively recalculating its class queries. -/
def relationTable : List (V × V) → Finset (V × V)
  | [] => Finset.univ.filter (fun p => p.1 = p.2)
  | (a, b) :: pairs =>
      let previous := relationTable pairs
      Finset.univ.filter fun p =>
        p ∈ previous ∨
          (((p.1, a) ∈ previous ∨ (p.1, b) ∈ previous) ∧
            ((p.2, a) ∈ previous ∨ (p.2, b) ∈ previous))

/-- Cached membership decides exactly the original generated equivalence. -/
@[simp] theorem mem_relationTable (pairs : List (V × V)) (x y : V) :
    (x, y) ∈ relationTable pairs ↔ (setoid pairs).r x y := by
  induction pairs generalizing x y with
  | nil =>
      change (x, y) ∈ Finset.univ.filter (fun p : V × V => p.1 = p.2) ↔ x = y
      simp
  | cons p pairs ih =>
      obtain ⟨a, b⟩ := p
      simp only [relationTable, Finset.mem_filter, Finset.mem_univ, true_and]
      change ((x, y) ∈ relationTable pairs ∨
        (((x, a) ∈ relationTable pairs ∨ (x, b) ∈ relationTable pairs) ∧
          ((y, a) ∈ relationTable pairs ∨ (y, b) ∈ relationTable pairs))) ↔
        ((setoid pairs).r x y ∨
          (((setoid pairs).r x a ∨ (setoid pairs).r x b) ∧
            ((setoid pairs).r y a ∨ (setoid pairs).r y b)))
      simp only [ih]

/-- On a finite carrier use the cached class table for generated-relation decisions.
The generic decision procedure remains available when no finite enumeration is supplied. -/
instance (priority := 1100) finiteSetoidDecidable (pairs : List (V × V)) :
    DecidableRel (setoid pairs).r :=
  let table := relationTable pairs
  fun x y => decidable_of_iff ((x, y) ∈ table) (mem_relationTable pairs x y)

/-- Enumerate quotient vertices with one shared relation table. Keeping the table outside
the complete enumeration also avoids rebuilding it at each deduplication comparison. -/
instance (priority := 1100) finiteCarrierFintype (pairs : List (V × V)) :
    Fintype (Carrier pairs) :=
  let table := relationTable pairs
  let decision : DecidableRel (setoid pairs).r :=
    fun x y => decidable_of_iff ((x, y) ∈ table) (mem_relationTable pairs x y)
  @Quotient.fintype V inferInstance (setoid pairs) decision

end Setoid.FiniteGenerated
