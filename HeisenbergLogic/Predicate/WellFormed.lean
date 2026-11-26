/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Predicate.Transport
public import HeisenbergLogic.WellFormed

/-! # Well-formed full predicates and restricted semantic algebra

The source's syntactic well-formed assertions are represented by their checked semantic
contract: traceless Hermitian involutions. Atomic semantic triples recover intertwiners under
that contract, enabling the algebraic rules without asserting them for arbitrary triples.
-/

@[expose] public section

namespace HeisenbergLogic

namespace Operator

/-- Complete basis transport preserves the trace exactly. -/
theorem trace_reindex {m n : Nat} (e : SQIR.Register m ≃ SQIR.Register n) (A : Operator n) :
    Matrix.trace (reindex e A) = Matrix.trace A := by
  unfold reindex Matrix.trace Matrix.diag
  exact e.sum_comp (fun q => A q q)

end Operator

/-- Padding by identities preserves the observable well-formedness contract. -/
theorem WirePartition.blockOperator_wellFormed {n : Nat} (p : WirePartition n)
    (i : Fin p.blocks) {A : Operator (p.width i)} (hA : WellFormed A) :
    WellFormed (p.blockOperator i A) where
  hermitian := by
    change (p.blockOperator i A).conjTranspose = p.blockOperator i A
    rw [p.blockOperator_conjTranspose, hA.hermitian]
  square := by rw [← p.blockOperator_mul, hA.square, p.blockOperator_one]
  trace_zero := by
    let R := (j : {j : Fin p.blocks // j ≠ i}) → SQIR.Register (p.width j)
    let M := A.kronecker (1 : Matrix R R ℂ)
    change (∑ x, M (p.splitBlock i x) (p.splitBlock i x)) = 0
    rw [(p.splitBlock i).sum_comp (fun x => M x x)]
    change Matrix.trace M = 0
    dsimp only [M, Matrix.kronecker]
    rw [Matrix.trace_kronecker, hA.trace_zero, zero_mul]

namespace Predicate

variable {n : Nat}

/-- Well-formed source predicates, retaining intrinsic widths and complete wire partitions.
Separated local assertions need no independence assumption until a product-state conclusion
is requested. `bottom` is the source error constructor and is not well formed. -/
def WellFormed : Predicate n → Prop
  | .atom A => HeisenbergLogic.WellFormed A
  | .cap As => ∀ A ∈ As, HeisenbergLogic.WellFormed A
  | .cup P Q => WellFormed P ∧ WellFormed Q
  | .sep s => ∀ i, ∀ A ∈ s.constraints i, HeisenbergLogic.WellFormed A
  | .bottom => False

/-- Source separated well-formed constraints remain well formed after global padding. -/
theorem wellFormed_sep_cap (s : SepSpec n) (h : WellFormed (.sep s)) :
    WellFormed (.cap s.operators) := by
  intro A hA
  rcases List.mem_flatMap.mp hA with ⟨i, _, hi⟩
  rcases List.mem_map.mp hi with ⟨B, hB, rfl⟩
  exact s.partition.blockOperator_wellFormed i (h i B hB)

/-- Atomic reverse semantics uses the source's observable restrictions explicitly. -/
theorem triple_iff_intertwines {c : SQIR.Circuit n} {A B : Operator n}
    (hA : WellFormed (.atom A)) (hB : WellFormed (.atom B)) :
    Triple c (.atom A) (.atom B) ↔ Intertwines c A B :=
  HeisenbergLogic.WellFormed.triple_iff_intertwines hA hB

namespace Triple

/-- Semantic scaling is justified by reverse correspondence for the unscaled observables. -/
theorem scale {c : SQIR.Circuit n} {A B : Operator n}
    (h : Triple c (.atom A) (.atom B))
    (hA : WellFormed (.atom A)) (hB : WellFormed (.atom B)) (a : ℂ) :
    Triple c (.atom (a • A)) (.atom (a • B)) :=
  ((HeisenbergLogic.WellFormed.intertwines_of_triple hA hB h).smul a).sound

/-- Addition is a semantic Hoare rule when both constituent triples have the reverse contract. -/
theorem add {c : SQIR.Circuit n} {A B C D : Operator n}
    (h : Triple c (.atom A) (.atom B)) (h' : Triple c (.atom C) (.atom D))
    (hA : WellFormed (.atom A)) (hB : WellFormed (.atom B))
    (hC : WellFormed (.atom C)) (hD : WellFormed (.atom D)) :
    Triple c (.atom (A + C)) (.atom (B + D)) :=
  ((HeisenbergLogic.WellFormed.intertwines_of_triple hA hB h).add
    (HeisenbergLogic.WellFormed.intertwines_of_triple hC hD h')).sound

/-- Ordered product transport follows under the same well-formed constituent premises. -/
theorem mul {c : SQIR.Circuit n} {A B C D : Operator n}
    (h : Triple c (.atom A) (.atom B)) (h' : Triple c (.atom C) (.atom D))
    (hA : WellFormed (.atom A)) (hB : WellFormed (.atom B))
    (hC : WellFormed (.atom C)) (hD : WellFormed (.atom D)) :
    Triple c (.atom (A * C)) (.atom (B * D)) :=
  ((HeisenbergLogic.WellFormed.intertwines_of_triple hA hB h).mul
    (HeisenbergLogic.WellFormed.intertwines_of_triple hC hD h')).sound

end Triple
end Predicate
end HeisenbergLogic
