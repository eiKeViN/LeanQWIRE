/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation.InverseCancellation
public import SQIR.UnitarySem.Basic

/-! # Conservative inverse cancellation for indexed SQIR gates

A gate and its true syntactic adjoint can be deleted across an intervening sequence whose
gate supports are disjoint from that pair. Rational phases are never assumed self-inverse. Support checking and optimization are
executable; the soundness proof uses the actual complex unitary denotation of each indexed gate.
-/

@[expose] public section

namespace VOQC

/-- Conservative executable commutation test: disjoint operand sets. -/
def disjoint {n : Nat} (g h : SQIR.Gate n) : Bool :=
  decide (Disjoint g.support h.support)

/-- Cancel inverse pairs without changing register width or constructing new gates. -/
def cancel {n : Nat} (c : SQIR.Circuit n) : SQIR.Circuit n :=
  InverseCancellation.optimize SQIR.Gate.dagger disjoint c

/-- Optimization only deletes instructions, preserving their order and operand metadata. -/
theorem cancel_sublist {n : Nat} (c : SQIR.Circuit n) : (cancel c).Sublist c :=
  InverseCancellation.optimize_sublist SQIR.Gate.dagger disjoint c

/-- Gate count is never increased. -/
theorem cancel_length_le {n : Nat} (c : SQIR.Circuit n) : (cancel c).length ≤ c.length :=
  InverseCancellation.optimize_length_le SQIR.Gate.dagger disjoint c

private theorem product_eq_matrix {n : Nat} (c : SQIR.Circuit n) :
    InverseCancellation.product SQIR.Gate.matrix c = SQIR.Circuit.matrix c := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    change InverseCancellation.product SQIR.Gate.matrix tail * g.matrix =
      SQIR.Circuit.matrix tail * g.matrix
    rw [ih]

/-- Exact matrix equality, including global phase and every off-diagonal entry. -/
theorem cancel_matrix {n : Nat} (c : SQIR.Circuit n) :
    SQIR.Circuit.matrix (cancel c) = SQIR.Circuit.matrix c := by
  rw [← product_eq_matrix, ← product_eq_matrix]
  exact InverseCancellation.optimize_product SQIR.Gate.matrix SQIR.Gate.dagger
    (fun g => by rw [SQIR.Gate.matrix_dagger]; exact inv_mul_cancel _)
    disjoint (fun g h hd => SQIR.Gate.matrix_commute g h (of_decide_eq_true hd)) c

/-- The complete density channel is preserved on arbitrary, possibly correlated input matrices. -/
theorem cancel_channel {n : Nat} (c : SQIR.Circuit n) :
    SQIR.Circuit.channel (cancel c) = SQIR.Circuit.channel c := by
  unfold SQIR.Circuit.channel
  rw [cancel_matrix]

/-- Every property of individual source gates survives, such as a hardware-connectivity rule. -/
theorem cancel_preserves {n : Nat} (p : SQIR.Gate n → Prop) (c : SQIR.Circuit n)
    (h : ∀ g ∈ c, p g) : ∀ g ∈ cancel c, p g := by
  intro g hg
  exact h g ((cancel_sublist c).subset hg)

end VOQC
