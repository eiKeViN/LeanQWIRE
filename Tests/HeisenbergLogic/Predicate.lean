/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Predicate.WellFormed
public import HeisenbergLogic.Conjugation

/-! # Full-predicate semantics, separated constraints and tensor transport regressions

The cases distinguish false predicates from zero-only eigenspaces, exercise actual separated
padding and gate transport, and preserve the well-formed premises of semantic algebra.
-/

@[expose] public section

namespace HeisenbergLogicTests.Predicate

open HeisenbergLogic

theorem bottom_rejects_zero : ¬ (Predicate.bottom : Predicate 1).Holds 0 :=
  Predicate.not_holds_bottom 0

theorem empty_cap_accepts_every_vector (ψ : SQIR.Register 2 → ℂ) :
    (Predicate.cap []).Holds ψ := Predicate.holds_cap_nil ψ

theorem zero_operator_accepts_zero : (Predicate.atom (0 : Operator 1)).Holds 0 :=
  satisfies_zero_vector 0

theorem zero_operator_only_zero (ψ : SQIR.Register 1 → ℂ) :
    (Predicate.atom (0 : Operator 1)).Holds ψ ↔ ψ = 0 := by
  simp [Predicate.Holds, Satisfies, eq_comm]

theorem zero_operator_is_not_bottom :
    ¬ Predicate.Equivalent (.atom (0 : Operator 1)) .bottom := by
  intro h
  exact (h 0).mp zero_operator_accepts_zero

theorem cap_order_irrelevant (A B : Operator 2) :
    Predicate.Equivalent (.cap [A, B]) (.cap [B, A]) :=
  Predicate.Equivalent.cap_perm (List.Perm.swap B A [])

theorem cup_order_irrelevant (P Q : Predicate 2) :
    Predicate.Equivalent (.cup P Q) (.cup Q P) := Predicate.Equivalent.cup_comm P Q

theorem cap_implies_ordered_product (A B : Operator 2) :
    Predicate.Entails (.cap [A, B]) (.atom (A * B)) := Predicate.Entails.mul A B

def oneBlock (As : List (Operator 1)) : SepSpec 1 :=
  ⟨WirePartition.single 1, fun _ => As⟩

theorem one_block_padding_recovers_operator (A : Operator 1) :
    (oneBlock [A]).partition.blockOperator (0 : Fin 1) A = A :=
  WirePartition.blockOperator_single 1 A

theorem one_block_sep_is_original_assertion (A : Operator 1) :
    Predicate.Equivalent (.sep (oneBlock [A])) (.atom A) := by
  intro ψ
  rw [Predicate.holds_sep, SepSpec.satisfiesAll_operators]
  change (∀ i : Fin 1, ∀ B ∈ [A],
    Satisfies ((WirePartition.single 1).blockOperator i B) ψ) ↔ Satisfies A ψ
  have he := congrArg (fun M : Operator 1 => Satisfies M ψ)
    (WirePartition.blockOperator_single 1 A)
  constructor
  · intro h
    exact he.mp (h 0 A (List.mem_singleton_self A))
  · intro h i B hB
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have hBA : B = A := List.mem_singleton.mp hB
    subst B
    exact he.mpr h

theorem no_separated_constraints_accept_every_vector (ψ : SQIR.Register 1 → ℂ) :
    (Predicate.sep (oneBlock [])).Holds ψ := by
  rw [Predicate.holds_sep, SepSpec.satisfiesAll_operators]
  change ∀ i : Fin 1, ∀ A ∈ ([] : List (Operator 1)), _
  intro i A hA
  exact (List.not_mem_nil hA).elim

theorem separated_padding_wellFormed (A : Operator 1) (hA : WellFormed A) :
    Predicate.WellFormed (.cap (oneBlock [A]).operators) := by
  apply Predicate.wellFormed_sep_cap
  intro i B hB
  simpa [oneBlock] using (List.mem_singleton.mp hB) ▸ hA

/-- The full predicate layer consumes an actual H gate intertwining proof. -/
theorem hadamard_atom :
    Predicate.Triple [SQIR.Gate.h (0 : Fin 1)]
      (.atom (Pauli.at 0 .x).val) (.atom (Pauli.at 0 .z).val) :=
  Predicate.Triple.of_intertwines (by simpa only [intertwines_singleton] using Conjugation.h_x 0)

theorem hadamard_cup :
    Predicate.Triple [SQIR.Gate.h (0 : Fin 1)]
      (.cup (.atom (Pauli.at 0 .x).val) (.atom (Pauli.at 0 .z).val))
      (.cup (.atom (Pauli.at 0 .z).val) (.atom (Pauli.at 0 .x).val)) :=
  Predicate.Triple.cup hadamard_atom
    (Predicate.Triple.of_intertwines (by simpa only [intertwines_singleton] using Conjugation.h_z 0))

/-- Restricted reverse semantics proves a whole-operator relation from the semantic triple. -/
theorem hadamard_reverse :
    Intertwines [SQIR.Gate.h (0 : Fin 1)] (Pauli.at 0 .x).val (Pauli.at 0 .z).val :=
  (Predicate.triple_iff_intertwines (WellFormed.atom 0 .x (by decide))
    (WellFormed.atom 0 .z (by decide))).mp hadamard_atom

theorem tensor_local_spectators_commute (A : Operator 2) (B : Operator 3) :
    Operator.tensor A (1 : Operator 3) * Operator.tensor (1 : Operator 2) B =
      Operator.tensor 1 B * Operator.tensor A 1 := Operator.tensor_left_right_commute A B

/-- The tensor bridge uses the actual structured parallel program built from two H circuits. -/
theorem actual_parallel_hadamards :
    (SQIR.UnitaryProgram.par (SQIR.Circuit.toProgram [SQIR.Gate.h (0 : Fin 1)])
      (SQIR.Circuit.toProgram [SQIR.Gate.h (0 : Fin 1)])).matrix.val *
        Operator.tensor (Pauli.at (0 : Fin 1) .x).val (Pauli.at (0 : Fin 1) .z).val =
      Operator.tensor (Pauli.at (0 : Fin 1) .z).val (Pauli.at (0 : Fin 1) .x).val *
        (SQIR.UnitaryProgram.par (SQIR.Circuit.toProgram [SQIR.Gate.h (0 : Fin 1)])
          (SQIR.Circuit.toProgram [SQIR.Gate.h (0 : Fin 1)])).matrix.val :=
  intertwines_parallel (by simpa only [intertwines_singleton] using Conjugation.h_x 0)
    (by simpa only [intertwines_singleton] using Conjugation.h_z 0)

theorem predicate_register_transport (P : Predicate 2) (ψ : SQIR.Register 2 → ℂ)
    (e : SQIR.Register 2 ≃ SQIR.Register 2) :
    (Predicate.reindex e P).Holds ψ ↔ P.Holds (ψ ∘ e.symm) :=
  Predicate.holds_reindex e P ψ

end HeisenbergLogicTests.Predicate
