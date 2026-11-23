/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Examples.HOASExamples.Basic

/-! # GHZ preparation for every positive number of qubits -/

@[expose] public section

namespace QWIRE.Examples

/-- A nonempty, left-associated register; `ghzWire n` contains `n + 1` qubits. -/
def ghzWire : Nat → Wire
  | 0 => .qubit
  | n + 1 => .tensor (ghzWire n) .qubit

/-- The oldest qubit is the control used to extend the GHZ register. -/
def ghzLeader : (n : Nat) → (ghzWire n).Basis → Bool
  | 0, b => b
  | n + 1, p => ghzLeader n p.1

/-- All qubits in a computational basis string agree with the oldest qubit. -/
def ghzUniform : (n : Nat) → (ghzWire n).Basis → Prop
  | 0, _ => True
  | n + 1, p => ghzUniform n p.1 ∧ ghzLeader n p.1 = p.2

/-- The finite basis predicate is decidable by inspecting the register recursively. -/
instance ghzUniformDecidable : (n : Nat) → (p : (ghzWire n).Basis) → Decidable (ghzUniform n p)
  | 0, _ => isTrue trivial
  | n + 1, p => @instDecidableAnd (ghzUniform n p.1) (ghzLeader n p.1 = p.2)
      (ghzUniformDecidable n p.1) (inferInstance)

theorem ghzWire_quantum : (n : Nat) → (ghzWire n).IsQuantum
  | 0 => trivial
  | n + 1 => ⟨ghzWire_quantum n, trivial⟩

/-- Extending by controlled X is a basis permutation and therefore an exact unitary operation. -/
def ghzExtendPerm (n : Nat) : Equiv.Perm ((ghzWire (n + 1)).Basis) where
  toFun p := (p.1, xor (ghzLeader n p.1) p.2)
  invFun p := (p.1, xor (ghzLeader n p.1) p.2)
  left_inv := by
    rintro ⟨p, b⟩
    cases h : ghzLeader n p <;> cases b <;> simp [h] <;> rfl
  right_inv := by
    rintro ⟨p, b⟩
    cases h : ghzLeader n p <;> cases b <;> simp [h] <;> rfl

/-- The untouched wires after removing the oldest control wire. -/
def ghzTail : Nat → Wire
  | 0 => .unit
  | n + 1 => .tensor (ghzTail n) .qubit

def ghzRest : (n : Nat) → (ghzWire n).Basis → (ghzTail n).Basis
  | 0, _ => ()
  | n + 1, p => (ghzRest n p.1, p.2)

/-- Exchange the two newest wires without touching the earlier register. -/
def ghzExchange (n : Nat) :
    WireIso (.tensor (.tensor (ghzWire n) .qubit) .qubit)
      (.tensor (.tensor (ghzWire n) .qubit) .qubit) :=
  (WireIso.assoc (ghzWire n) .qubit .qubit).trans
    ((WireIso.tensor (.id (ghzWire n)) (.swap .qubit .qubit)).trans
      (.symm (.assoc (ghzWire n) .qubit .qubit)))

/-- Focus the oldest control and fresh target beside the untouched tail. -/
def ghzFocus : (n : Nat) → WireIso (.tensor (ghzWire n) .qubit)
    (.tensor (.tensor .qubit .qubit) (ghzTail n))
  | 0 => .symm (.unitRight (.tensor .qubit .qubit))
  | n + 1 => (ghzExchange n).trans
      ((WireIso.tensor (ghzFocus n) (.id .qubit)).trans
        (.assoc (.tensor .qubit .qubit) (ghzTail n) .qubit))

theorem ghzFocus_basis (n : Nat) (p : (ghzWire n).Basis) (b : Bool) :
    (ghzFocus n).basis (p, b) = ((ghzLeader n p, b), ghzRest n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨p, c⟩
    change (((ghzFocus n).basis (p, b)).1, ((ghzFocus n).basis (p, b)).2, c) = _
    rw [ih]
    rfl

/-- A physical GHZ extension contains one local CNOT, plus structural routing and identity. -/
def ghzExtend (n : Nat) : Circuit (ghzWire (n + 1)) (ghzWire (n + 1)) :=
  (Circuit.relabel (ghzFocus n)).seq
    ((Gates.cnot.par (.id (ghzTail n))).seq (.relabel (.symm (ghzFocus n))))

/-- The routed local CNOT has the advertised whole-register basis action. -/
theorem ghzExtend_denote (n : Nat) (mode : Mode) :
    (ghzExtend n).denote mode = MatrixMap.submatrix ℂ (ghzExtendPerm n).symm := by
  change (MatrixMap.submatrix ℂ (ghzFocus n).basis).comp
    (((MatrixMap.submatrix ℂ Gates.cnotPerm.symm).kron
      (MatrixMap.id (ghzTail n).Basis ℂ)).comp
        (MatrixMap.submatrix ℂ (ghzFocus n).basis.symm)) = _
  rw [MatrixMap.submatrix_kron_id, MatrixMap.submatrix_comp, MatrixMap.submatrix_comp]
  congr 1
  funext p
  apply (ghzFocus n).basis.injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rcases p with ⟨p, b⟩
  rw [ghzFocus_basis]
  change ((ghzLeader n p, xor (ghzLeader n p) b), ghzRest n p) =
    (ghzFocus n).basis (p, xor (ghzLeader n p) b)
  rw [ghzFocus_basis]

/-- Fresh zero followed by controlled X extends the cat state by one qubit. -/
noncomputable def ghz : (n : Nat) → Circuit .unit (ghzWire n)
  | 0 => (Circuit.gate (.init false)).seq (Gates.circuit Gates.H)
  | n + 1 =>
    (Circuit.relabel (.symm (.unitLeft .unit))).seq
      (((ghz n).par (.gate (.init false))).seq
        (ghzExtend n))

/-- The GHZ density matrix has exactly the four expected nonzero entries, at every register size. -/
theorem ghz_correct (n : Nat) (mode : Mode) (ρ : Matrix Unit Unit ℂ)
    (i j : (ghzWire n).Basis) :
    (ghz n).denote mode ρ i j =
      if ghzUniform n i ∧ ghzUniform n j then ρ () () / 2 else 0 := by
  induction n generalizing ρ with
  | zero =>
    change (MatrixMap.conj Gates.H.val (MatrixMap.prepareBasis false ρ)) i j = _
    cases i <;> cases j <;>
      simp [ghzUniform, Gates.H, Gates.fromQubit, Qubit.H,
        finTwoEquiv, MatrixMap.conj,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ext_iff, ← pow_two] <;>
      ring_nf <;> norm_num [← Complex.ofReal_pow] <;> constructor <;> ring
  | succ n ih =>
    rcases i with ⟨a, b⟩
    rcases j with ⟨c, d⟩
    change (ghzExtend n).denote mode
      (((ghz n).par (.gate (.init false))).denote mode
        ((Circuit.relabel (.symm (.unitLeft .unit))).denote mode ρ)) (a, b) (c, d) = _
    rw [ghzExtend_denote]
    change (((ghz n).par (.gate (.init false))).denote mode
      ((Circuit.relabel (.symm (.unitLeft .unit))).denote mode ρ))
      (a, xor (ghzLeader n a) b) (c, xor (ghzLeader n c) d) = _
    change (((ghz n).denote mode).kron (MatrixMap.prepareBasis false)
      (ρ.submatrix (fun _ : Unit × Unit => ()) (fun _ : Unit × Unit => ())))
      (a, xor (ghzLeader n a) b) (c, xor (ghzLeader n c) d) = _
    rw [MatrixMap.kron_def]
    simp only [Fintype.sum_unique]
    rw [ih]
    cases ha : ghzLeader n a <;> cases hc : ghzLeader n c <;> cases b <;> cases d <;>
      simp [Matrix.single, ghzUniform, ha, hc, and_comm, div_eq_mul_inv, mul_comm]

/-- The entire preparation uses only initialization, H, local CNOT, and structural routing. -/
theorem ghz_assertionFree (n : Nat) : (ghz n).AssertionFree := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simpa [ghz, ghzExtend, Gates.cnot, Circuit.AssertionFree, Gate.AssertionFree] using ih

end QWIRE.Examples
