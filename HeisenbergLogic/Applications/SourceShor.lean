/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.CodeSpecifications

/-! # Exact bridge from the source Shor gate order

The Heisenberg-Logic source performs all three Hadamards before the three independent fanouts.
The existing SQIR encoder groups the Hadamard and fanout within each three-wire block. Gates
on disjoint blocks commute as exact amplitude operators, connecting the two literal lists.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open SQIR Stabilizer

/-- Literal gate order in `Example_error_correction_Shor9.v`. -/
def sourceShor9Encoder : Circuit 9 :=
  [.cx 0 3 (by decide), .cx 0 6 (by decide), .h 0, .h 3, .h 6,
   .cx 0 1 (by decide), .cx 0 2 (by decide),
   .cx 3 4 (by decide), .cx 3 5 (by decide),
   .cx 6 7 (by decide), .cx 6 8 (by decide)]

private theorem h_commutes_circuit (q : Fin n) (c : Circuit n)
    (hd : ∀ g ∈ c, Disjoint (Gate.h q).support g.support) :
    Commute (Gate.h q).matrix c.matrix := by
  induction c with
  | nil => simp
  | cons g gs ih =>
    change Commute (Gate.h q).matrix (Circuit.matrix gs * g.matrix)
    exact (ih (fun a ha => hd a (List.mem_cons_of_mem g ha))).mul_right
      (Gate.matrix_commute _ _ (hd g (List.mem_cons_self)))

/-- Exact equality, including global scalar phase, with the reused SQIR encoder view. -/
theorem sourceShor9Encoder_matrix : sourceShor9Encoder.matrix = shor9Encoder.matrix := by
  let f0 : Circuit 9 := [.cx 0 1 (by decide), .cx 0 2 (by decide)]
  let f3 : Circuit 9 := [.cx 3 4 (by decide), .cx 3 5 (by decide)]
  let f6 : Circuit 9 := [.cx 6 7 (by decide), .cx 6 8 (by decide)]
  have h30 : Commute (Gate.h (3 : Fin 9)).matrix f0.matrix := by
    apply h_commutes_circuit
    intro g hg
    simp [f0] at hg
    rcases hg with rfl | rfl <;> decide +kernel
  have h60 : Commute (Gate.h (6 : Fin 9)).matrix f0.matrix := by
    apply h_commutes_circuit
    intro g hg
    simp [f0] at hg
    rcases hg with rfl | rfl <;> decide +kernel
  have h63 : Commute (Gate.h (6 : Fin 9)).matrix f3.matrix := by
    apply h_commutes_circuit
    intro g hg
    simp [f3] at hg
    rcases hg with rfl | rfl <;> decide +kernel
  change (SQIR.Examples.NineQubitCode.outerEncode ++
    [Gate.h 0, Gate.h 3, Gate.h 6] ++ f0 ++ f3 ++ f6).matrix =
    (SQIR.Examples.NineQubitCode.outerEncode ++
      [Gate.h 0] ++ f0 ++ [Gate.h 3] ++ f3 ++ [Gate.h 6] ++ f6).matrix
  simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    mul_assoc]
  rw [h60.symm.left_comm, h63.symm.left_comm, h30.symm.left_comm]

/-- Source-order Shor computes the same simultaneous propagated generator assertions. -/
theorem sourceShor9_triple (b : Bool) :
    TripleAll sourceShor9Encoder ((initialRows 9 b).map PhasedPauli.matrix)
      ((shor9Rows b).map PhasedPauli.matrix) := by
  simpa only [TripleAll, sourceShor9Encoder_matrix] using shor9_triple b

/-- The conventional source code and logical generators also hold in literal source order. -/
theorem sourceShor9_code_triple (b : Bool) :
    TripleAll sourceShor9Encoder ((initialRows 9 b).map PhasedPauli.matrix)
      ((shor9CodeRows b).map PhasedPauli.matrix) := by
  simpa only [TripleAll, sourceShor9Encoder_matrix] using shor9_code_triple b

end HeisenbergLogic.Applications
