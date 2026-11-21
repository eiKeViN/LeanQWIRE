/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Examples.GHZ

/-! # Coherent repetition encoding of an arbitrary input qubit

This is the `share` circuit of QWIRE's HOAS examples. It extends one input qubit with fresh zero
qubits and local CNOTs. Its specification retains off-diagonal input entries: it is a coherent
repetition encoding, rather than classical measurement or copying an unknown quantum state.
-/

@[expose] public section

namespace LeanQWIRE.Examples

/-- Encode one qubit into `n + 1` repetition-code qubits, in the left-associated GHZ layout. -/
def share : (n : Nat) → Circuit .qubit (ghzWire n)
  | 0 => .id .qubit
  | n + 1 => (Circuit.relabel (WireIso.unitRight .qubit).symm).seq
      (((share n).par (.gate (.init false))).seq (ghzExtend n))

/-- Exact coherent encoding on arbitrary input matrices, including unknown mixed states. -/
theorem share_correct (n : Nat) (mode : Mode) (ρ : Matrix Bool Bool ℂ)
    (i j : (ghzWire n).Basis) :
    (share n).denote mode ρ i j =
      if ghzUniform n i ∧ ghzUniform n j then ρ (ghzLeader n i) (ghzLeader n j) else 0 := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih =>
    rcases i with ⟨a, b⟩
    rcases j with ⟨c, d⟩
    change (ghzExtend n).denote mode
      (((share n).par (.gate (.init false))).denote mode
        ((Circuit.relabel (WireIso.unitRight .qubit).symm).denote mode ρ)) (a, b) (c, d) = _
    rw [ghzExtend_denote]
    change (((share n).denote mode).kron (MatrixMap.prepareBasis false)
      (ρ.submatrix (fun x : Bool × Unit => x.1) (fun x : Bool × Unit => x.1)))
      (a, xor (ghzLeader n a) b) (c, xor (ghzLeader n c) d) = _
    rw [MatrixMap.kron_def]
    simp only [Fintype.sum_unique]
    simp only [ih]
    cases ha : ghzLeader n a <;> cases hc : ghzLeader n c <;> cases b <;> cases d <;>
      simp [Matrix.single, ghzUniform, ghzLeader, ha, hc,
        and_comm, MatrixMap.prepareBasis_apply]

theorem share_assertionFree (n : Nat) : (share n).AssertionFree := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simpa [share, ghzExtend, Gates.cnot, Circuit.AssertionFree, Gate.AssertionFree] using ih

end LeanQWIRE.Examples
