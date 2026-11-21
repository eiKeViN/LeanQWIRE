/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import LeanQWIRE.Circuit
public import LeanQWIRE.Oracle.Boolean
public import LeanQWIRE.Oracle.Network
public import LeanQWIRE.Prepare

/-! # Verified reversible Boolean arithmetic

The one-bit formulas follow `calc_sum` and `calc_cout` in QWIRE's `Arithmetic.v`.
The executable ripple algorithm processes little-endian vectors one bit at a time.
Its reversible interface retains the input operands and XORs the computed result
into arbitrary output registers, as do the ReQWIRE arithmetic oracles.
-/

@[expose] public section

namespace LeanQWIRE.Oracle.Arithmetic

/-- Sum bit, with the input order used in ReQWIRE. -/
def sumBit (cin x y : Bool) : Bool := cin ^^ (x ^^ y)

/-- Carry bit, expressed using AND and XOR as in the source compiler input. -/
def carryBit (cin x y : Bool) : Bool := (cin && (x ^^ y)) ^^ (x && y)

/-- The Boolean full adder realizes ordinary natural-number addition. -/
theorem fullAdder_bit_correct (cin x y : Bool) :
    (sumBit cin x y).toNat + 2 * (carryBit cin x y).toNat =
      cin.toNat + x.toNat + y.toNat := by
  cases cin <;> cases x <;> cases y <;> decide

/-- The source carry formula agrees with Lean's majority-based carry. -/
theorem carryBit_eq_carry (cin x y : Bool) : carryBit cin x y = Bool.carry x y cin := by
  cases cin <;> cases x <;> cases y <;> rfl

theorem halfAdder_bit_correct (x y : Bool) :
    (x ^^ y).toNat + 2 * (x && y).toNat = x.toNat + y.toNat := by
  cases x <;> cases y <;> decide

/-- Toggle two target bits with a function of unchanged input registers. -/
def pairOracle {α : Type*} (f : α → Bool × Bool) :
    (α × (Bool × Bool)) ≃ (α × (Bool × Bool)) where
  toFun s := (s.1, (s.2.1 ^^ (f s.1).1, s.2.2 ^^ (f s.1).2))
  invFun s := (s.1, (s.2.1 ^^ (f s.1).1, s.2.2 ^^ (f s.1).2))
  left_inv := by intro s; simp
  right_inv := by intro s; simp

/-- Reversible half adder; the input pair is retained. -/
def halfAdder : ((Bool × Bool) × (Bool × Bool)) ≃ ((Bool × Bool) × (Bool × Bool)) :=
  pairOracle fun p => (p.1 ^^ p.2, p.1 && p.2)

/-- Reversible full adder on `(carry-in, x, y)` and `(sum-target, carry-target)`. -/
def fullAdder : ((Bool × Bool × Bool) × (Bool × Bool)) ≃
    ((Bool × Bool × Bool) × (Bool × Bool)) :=
  pairOracle fun p => (sumBit p.1 p.2.1 p.2.2, carryBit p.1 p.2.1 p.2.2)

@[simp] theorem halfAdder_apply (x y s c : Bool) :
    halfAdder ((x, y), (s, c)) = ((x, y), (s ^^ (x ^^ y), c ^^ (x && y))) := rfl

@[simp] theorem fullAdder_apply (cin x y s c : Bool) :
    fullAdder ((cin, x, y), (s, c)) =
      ((cin, x, y), (s ^^ sumBit cin x y, c ^^ carryBit cin x y)) := rfl

theorem halfAdder_correct (x y : Bool) :
    (halfAdder ((x, y), (false, false))).2.1.toNat +
      2 * (halfAdder ((x, y), (false, false))).2.2.toNat = x.toNat + y.toNat := by
  simpa using halfAdder_bit_correct x y

theorem fullAdder_correct (cin x y : Bool) :
    (fullAdder ((cin, x, y), (false, false))).2.1.toNat +
      2 * (fullAdder ((cin, x, y), (false, false))).2.2.toNat =
        cin.toNat + x.toNat + y.toNat := by
  simpa using fullAdder_bit_correct cin x y

/-- The half adder has two operand wires and two target wires. -/
def halfAdderWire : Wire := .tensor (.tensor .qubit .qubit) (.tensor .qubit .qubit)

/-- The full adder has three operand wires and two target wires. -/
def fullAdderWire : Wire :=
  .tensor (.tensor .qubit (.tensor .qubit .qubit)) (.tensor .qubit .qubit)

/-- CNOT from the first operand to the half-adder sum target. -/
def halfSumX : Equiv.Perm halfAdderWire.Basis := pairOracle fun p => (p.1, false)

/-- CNOT from the second operand to the half-adder sum target. -/
def halfSumY : Equiv.Perm halfAdderWire.Basis := pairOracle fun p => (p.2, false)

/-- Toffoli from both operands to the half-adder carry target. -/
def halfCarry : Equiv.Perm halfAdderWire.Basis :=
  pairOracle fun p => (false, p.1 && p.2)

/-- Three elementary reversible gates implement the half adder. -/
theorem halfAdder_decomposition : halfSumX.trans (halfSumY.trans halfCarry) = halfAdder := by
  ext ⟨⟨x, y⟩, ⟨s, c⟩⟩
  cases x <;> cases y <;> cases s <;> cases c <;> rfl

/-- A half-adder circuit containing two CNOTs and one Toffoli, with spectator wires. -/
def halfAdderCircuit : Circuit halfAdderWire halfAdderWire :=
  .seq (.gate (.permute (by trivial) halfSumX))
    (.seq (.gate (.permute (by trivial) halfSumY))
      (.gate (.permute (by trivial) halfCarry)))

theorem halfAdderCircuit_assertionFree : halfAdderCircuit.AssertionFree := by trivial

/-- Matrix semantics of the decomposed circuit, including coherent inputs. -/
theorem halfAdderCircuit_denote (mode : Mode) :
    halfAdderCircuit.denote mode = MatrixMap.submatrix ℂ halfAdder.symm := by
  ext ρ i j
  change ρ ((halfSumX.trans (halfSumY.trans halfCarry)).symm i)
    ((halfSumX.trans (halfSumY.trans halfCarry)).symm j) =
      ρ (halfAdder.symm i) (halfAdder.symm j)
  rw [halfAdder_decomposition]
  rfl

/-- CNOT from carry-in to the full-adder sum target. -/
def fullSumCin : Equiv.Perm fullAdderWire.Basis := pairOracle fun p => (p.1, false)

/-- CNOT from the first operand to the full-adder sum target. -/
def fullSumX : Equiv.Perm fullAdderWire.Basis := pairOracle fun p => (p.2.1, false)

/-- CNOT from the second operand to the full-adder sum target. -/
def fullSumY : Equiv.Perm fullAdderWire.Basis := pairOracle fun p => (p.2.2, false)

/-- Toffoli controlled by carry-in and the first operand. -/
def fullCarryCinX : Equiv.Perm fullAdderWire.Basis :=
  pairOracle fun p => (false, p.1 && p.2.1)

/-- Toffoli controlled by carry-in and the second operand. -/
def fullCarryCinY : Equiv.Perm fullAdderWire.Basis :=
  pairOracle fun p => (false, p.1 && p.2.2)

/-- Toffoli controlled by both operands. -/
def fullCarryXY : Equiv.Perm fullAdderWire.Basis :=
  pairOracle fun p => (false, p.2.1 && p.2.2)

/-- Three CNOTs and three Toffolis implement the full adder without scratch wires. -/
theorem fullAdder_decomposition :
    fullSumCin.trans (fullSumX.trans (fullSumY.trans
      (fullCarryCinX.trans (fullCarryCinY.trans fullCarryXY)))) = fullAdder := by
  ext ⟨⟨cin, x, y⟩, ⟨s, c⟩⟩
  cases cin <;> cases x <;> cases y <;> cases s <;> cases c <;> rfl

/-- Explicit elementary-gate full-adder circuit, retaining all three operands. -/
def fullAdderCircuit : Circuit fullAdderWire fullAdderWire :=
  .seq (.gate (.permute (by trivial) fullSumCin))
    (.seq (.gate (.permute (by trivial) fullSumX))
      (.seq (.gate (.permute (by trivial) fullSumY))
        (.seq (.gate (.permute (by trivial) fullCarryCinX))
          (.seq (.gate (.permute (by trivial) fullCarryCinY))
            (.gate (.permute (by trivial) fullCarryXY))))))

theorem fullAdderCircuit_assertionFree : fullAdderCircuit.AssertionFree := by trivial

/-- The six-gate decomposition has the full-adder permutation's density semantics. -/
theorem fullAdderCircuit_denote (mode : Mode) :
    fullAdderCircuit.denote mode = MatrixMap.submatrix ℂ fullAdder.symm := by
  ext ρ i j
  change ρ ((fullSumCin.trans (fullSumX.trans (fullSumY.trans
      (fullCarryCinX.trans (fullCarryCinY.trans fullCarryXY))))).symm i)
    ((fullSumCin.trans (fullSumX.trans (fullSumY.trans
      (fullCarryCinX.trans (fullCarryCinY.trans fullCarryXY))))).symm j) =
        ρ (fullAdder.symm i) (fullAdder.symm j)
  rw [fullAdder_decomposition]
  rfl

/-- A little-endian register with `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Numerical interpretation, independent of the addition algorithm. -/
def value : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | _n + 1, x => (x 0).toNat + 2 * value (Fin.tail x)

@[simp] theorem value_zero (x : Bits 0) : value x = 0 := rfl

@[simp] theorem value_cons {n : ℕ} (b : Bool) (x : Bits n) :
    value (Fin.cons b x) = b.toNat + 2 * value x := by simp [value]

/-- Structural ripple-carry addition: a full adder followed by the remaining bits. -/
def ripple : {n : ℕ} → Bits n → Bits n → Bool → Bits n × Bool
  | 0, _, _, cin => (Fin.elim0, cin)
  | _n + 1, x, y, cin =>
      let rest := ripple (Fin.tail x) (Fin.tail y) (carryBit cin (x 0) (y 0))
      (Fin.cons (sumBit cin (x 0) (y 0)) rest.1, rest.2)

/-- Correctness includes the final carry, so no overflow is silently discarded. -/
theorem ripple_correct {n : ℕ} (x y : Bits n) (cin : Bool) :
    value (ripple x y cin).1 + 2 ^ n * (ripple x y cin).2.toNat =
      value x + value y + cin.toNat := by
  induction n generalizing cin with
  | zero => simp [ripple, value]
  | succ n ih =>
      have h := ih (Fin.tail x) (Fin.tail y) (carryBit cin (x 0) (y 0))
      have hbit := fullAdder_bit_correct cin (x 0) (y 0)
      simp only [ripple, value, Fin.cons_zero, Fin.tail_cons, pow_succ] at *
      nlinarith

/-- Every register interpretation lies in its expected range. -/
theorem value_lt {n : ℕ} (x : Bits n) : value x < 2 ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
      have h := ih (Fin.tail x)
      have hb : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
      simp only [value, pow_succ]
      omega

/-- The result register is precisely addition modulo its bit width. -/
theorem ripple_sum {n : ℕ} (x y : Bits n) (cin : Bool) :
    value (ripple x y cin).1 = (value x + value y + cin.toNat) % 2 ^ n := by
  rw [← ripple_correct x y cin, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (value_lt (ripple x y cin).1)]

/-- The carry is the quotient removed by reduction modulo the register width. -/
theorem ripple_carry {n : ℕ} (x y : Bits n) (cin : Bool) :
    (ripple x y cin).2.toNat = (value x + value y + cin.toNat) / 2 ^ n := by
  rw [← ripple_correct x y cin, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
    Nat.div_eq_of_lt (value_lt (ripple x y cin).1), Nat.zero_add]

/-- Arbitrary output registers can be used as the target of the ripple oracle. -/
def xorOutput {n : ℕ} (target output : Bits n × Bool) : Bits n × Bool :=
  (fun i => target.1 i ^^ output.1 i, target.2 ^^ output.2)

@[simp] theorem xorOutput_twice {n : ℕ} (target output : Bits n × Bool) :
    xorOutput (xorOutput target output) output = target := by
  apply Prod.ext
  · funext i
    simp [xorOutput]
  · simp [xorOutput]

/-- A reversible ripple adder preserves both operands and the input carry.
Its inverse executes the same algorithm, and works for every target value. -/
def rippleOracle (n : ℕ) :
    ((Bits n × Bits n × Bool) × (Bits n × Bool)) ≃
      ((Bits n × Bits n × Bool) × (Bits n × Bool)) where
  toFun s := (s.1, xorOutput s.2 (ripple s.1.1 s.1.2.1 s.1.2.2))
  invFun s := (s.1, xorOutput s.2 (ripple s.1.1 s.1.2.1 s.1.2.2))
  left_inv := by intro s; simp
  right_inv := by intro s; simp

@[simp] theorem rippleOracle_apply {n : ℕ} (x y : Bits n) (cin : Bool)
    (target : Bits n × Bool) :
    rippleOracle n ((x, y, cin), target) =
      ((x, y, cin), xorOutput target (ripple x y cin)) := rfl

/-- Zero-initialized targets receive the calculated sum and carry exactly. -/
@[simp] theorem rippleOracle_zero {n : ℕ} (x y : Bits n) (cin : Bool) :
    (rippleOracle n ((x, y, cin), ((fun _ => false), false))).2 = ripple x y cin := by
  apply Prod.ext
  · funext i
    simp [xorOutput]
  · simp [xorOutput]

/-- Numerical correctness of the actual reversible transformation. -/
theorem rippleOracle_correct {n : ℕ} (x y : Bits n) (cin : Bool) :
    let output := (rippleOracle n ((x, y, cin), ((fun _ => false), false))).2
    value output.1 + 2 ^ n * output.2.toNat = value x + value y + cin.toNat := by
  dsimp only
  rw [rippleOracle_zero]
  exact ripple_correct x y cin

/-- One clean carry wire per full-adder stage. -/
def carryClean (n : ℕ) : Bits n := fun _ => false

@[simp] theorem carryClean_tail (n : ℕ) :
    Fin.tail (carryClean (n + 1)) = carryClean n := rfl

@[simp] theorem carryClean_cons (n : ℕ) :
    Fin.cons false (carryClean n) = carryClean (n + 1) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

abbrev RippleData (n : ℕ) := (Bits n × Bits n × Bool) × (Bits n × Bool)
abbrev RippleState (n : ℕ) := RippleData n × Bits n

/-- Expose the least-significant full-adder stage; all other wires are spectators. -/
def rippleStep (n : ℕ) : RippleState (n + 1) ≃
    fullAdderWire.Basis × ((Bits n × Bits n) × ((Bits n × Bool) × Bits n)) where
  toFun s :=
    (((s.1.1.2.2, s.1.1.1 0, s.1.1.2.1 0), (s.1.2.1 0, s.2 0)),
      ((Fin.tail s.1.1.1, Fin.tail s.1.1.2.1), ((Fin.tail s.1.2.1, s.1.2.2), Fin.tail s.2)))
  invFun s :=
    (((Fin.cons s.1.1.2.1 s.2.1.1, Fin.cons s.1.1.2.2 s.2.1.2, s.1.1.1),
      (Fin.cons s.1.2.1 s.2.2.1.1, s.2.2.1.2)), Fin.cons s.1.2.2 s.2.2.2)
  left_inv s := by simp
  right_inv s := by simp; rfl

/-- Pass the first carry ancilla to the recursive stage as its carry-in. -/
def rippleTail (n : ℕ) : RippleState (n + 1) ≃
    RippleState n × (Bool × Bool × Bool × Bool) where
  toFun s :=
    ((((Fin.tail s.1.1.1, Fin.tail s.1.1.2.1, s.2 0),
      (Fin.tail s.1.2.1, s.1.2.2)), Fin.tail s.2),
      (s.1.1.2.2, s.1.1.1 0, s.1.1.2.1 0, s.1.2.1 0))
  invFun s :=
    (((Fin.cons s.2.2.1 s.1.1.1.1, Fin.cons s.2.2.2.1 s.1.1.1.2.1, s.2.1),
      (Fin.cons s.2.2.2.2 s.1.1.2.1, s.1.1.2.2)), Fin.cons s.1.1.1.2.2 s.1.2)
  left_inv s := by simp
  right_inv s := by simp

/-- Explicit local full-adder sequence. -/
def fullAdderNetwork : Network fullAdderWire.Basis :=
  [fullSumCin, fullSumX, fullSumY, fullCarryCinX, fullCarryCinY, fullCarryXY]

/-- The carry-only part is uncomputed after the recursive call. -/
def carryNetwork : Network fullAdderWire.Basis :=
  [fullCarryCinX, fullCarryCinY, fullCarryXY]

theorem fullAdderNetwork_run (cin x y s c : Bool) :
    Network.run fullAdderNetwork ((cin, x, y), (s, c)) =
      ((cin, x, y), (s ^^ sumBit cin x y, c ^^ carryBit cin x y)) := by
  cases cin <;> cases x <;> cases y <;> cases s <;> cases c <;> rfl

theorem carryNetwork_inverse_run (cin x y s c : Bool) :
    Network.run (Network.inverse carryNetwork) ((cin, x, y), (s, c)) =
      ((cin, x, y), (s, c ^^ carryBit cin x y)) := by
  cases cin <;> cases x <;> cases y <;> cases s <;> cases c <;> rfl

/-- An executable linear-size ripple network with explicit carry uncomputation.
Each stage contributes three CNOTs and six Toffolis. The final carry is copied by one CNOT. -/
def rippleNetwork : (n : ℕ) → Network (RippleState n)
  | 0 => [Network.liftGate (Equiv.refl _) (rippleOracle 0)]
  | n + 1 => Network.lift (rippleStep n) fullAdderNetwork ++
      Network.lift (rippleTail n) (rippleNetwork n) ++
      Network.lift (rippleStep n) (Network.inverse carryNetwork)

/-- The entire gate network implements the ripple oracle and restores every carry ancilla. -/
theorem rippleNetwork_correct (n : ℕ) (data : RippleData n) :
    Network.run (rippleNetwork n) (data, carryClean n) =
      (rippleOracle n data, carryClean n) := by
  induction n with
  | zero => simp [rippleNetwork, Network.run, Network.liftGate, Prod.map]
  | succ n ih =>
    rcases data with ⟨⟨x, y, cin⟩, ⟨s, cout⟩⟩
    simp only [rippleNetwork, Network.run_append, Network.run_lift]
    simp only [rippleStep, rippleTail, Equiv.coe_fn_mk, Equiv.symm_mk]
    rw [fullAdderNetwork_run]
    simp only [carryClean, carryClean_tail, Bool.false_xor, Fin.cons_zero, Fin.tail_cons]
    rw [ih]
    simp only [rippleOracle_apply, xorOutput]
    rw [carryNetwork_inverse_run]
    apply Prod.ext
    · apply Prod.ext
      · simp only [Fin.cons_self_tail]
      · apply Prod.ext
        · funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [ripple]
          · simp [ripple, Fin.tail]
        · simp [ripple]
    · simp

/-- Gate count of the synthesized circuit before adding initialization and cleanup. -/
theorem rippleNetwork_length (n : ℕ) : (rippleNetwork n).length = 9 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rippleNetwork, Network.lift, fullAdderNetwork, carryNetwork,
      Network.inverse, ih]
    omega

/-- Physical input and output registers of the reversible ripple oracle. -/
def rippleDataWire (n : ℕ) : Wire :=
  .tensor (.tensor (register n) (.tensor (register n) .qubit))
    (.tensor (register n) .qubit)

/-- Physical registers for data and carry ancillas. -/
def rippleWire (n : ℕ) : Wire := .tensor (rippleDataWire n) (register n)

theorem rippleWire_isQuantum (n : ℕ) : (rippleWire n).IsQuantum :=
  ⟨⟨⟨register_isQuantum n, register_isQuantum n, trivial⟩,
    register_isQuantum n, trivial⟩, register_isQuantum n⟩

def rippleDataEquiv (n : ℕ) : (rippleDataWire n).Basis ≃ RippleData n :=
  Equiv.prodCongr
    (Equiv.prodCongr (registerEquiv n)
      (Equiv.prodCongr (registerEquiv n) (Equiv.refl Bool)))
    (Equiv.prodCongr (registerEquiv n) (Equiv.refl Bool))

def rippleStateEquiv (n : ℕ) : (rippleWire n).Basis ≃ RippleState n :=
  Equiv.prodCongr (rippleDataEquiv n) (registerEquiv n)

/-- The all-zero basis state of the physical carry register. -/
def carryCleanBasis (n : ℕ) : (register n).Basis :=
  (registerEquiv n).symm (carryClean n)

/-- Desired ripple permutation on the physical data registers. -/
def rippleDataPerm (n : ℕ) : Equiv.Perm (rippleDataWire n).Basis :=
  Network.onWire (rippleDataEquiv n) (rippleOracle n)

/-- The physical network preserves the clean carry subspace and realizes the desired data map. -/
theorem rippleNetwork_clean_action (n : ℕ) (data : (rippleDataWire n).Basis) :
    Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n))
      (data, carryCleanBasis n) = (rippleDataPerm n data, carryCleanBasis n) := by
  change (rippleStateEquiv n).symm
    (Network.run (rippleNetwork n) ((rippleStateEquiv n) (data, carryCleanBasis n))) = _
  have h : (rippleStateEquiv n) (data, carryCleanBasis n) =
      (rippleDataEquiv n data, carryClean n) := by
    change (rippleDataEquiv n data,
      (registerEquiv n) ((registerEquiv n).symm (carryClean n))) = _
    rw [Equiv.apply_symm_apply]
  rw [h, rippleNetwork_correct]
  rfl

/-- Typed circuit retaining all `9n+1` elementary gates and all `n` carry ancillas. -/
def rippleCircuit (n : ℕ) : Circuit (rippleWire n) (rippleWire n) :=
  Network.toCircuit (rippleWire_isQuantum n) (rippleStateEquiv n) (rippleNetwork n)

theorem rippleCircuit_assertionFree (n : ℕ) : (rippleCircuit n).AssertionFree :=
  Network.toCircuit_assertionFree _ _ _

/-- Density-matrix semantics of the synthesized ripple gate sequence. -/
theorem rippleCircuit_denote (n : ℕ) (mode : Mode) :
    (rippleCircuit n).denote mode =
      MatrixMap.submatrix ℂ
        (Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n))).symm :=
  Network.toCircuit_denote _ _ _ _

/-- Complete ripple-adder circuit: initialize carry work, run the elementary network,
and assert that every carry ancilla has been restored. -/
def rippleOracleCircuit (n : ℕ) : Circuit (rippleDataWire n) (rippleDataWire n) :=
  Circuit.withWorkspace (rippleDataWire n) (register n) (register_isQuantum n)
    (carryCleanBasis n) (rippleCircuit n)

/-- Full quantum correctness of the synthesized, initialized, and cleaned ripple adder.
This equality holds on arbitrary matrices and in both assertion interpretations. -/
theorem rippleOracleCircuit_denote (n : ℕ) (mode : Mode) :
    (rippleOracleCircuit n).denote mode = MatrixMap.submatrix ℂ (rippleDataPerm n).symm :=
  Circuit.withWorkspace_denote (rippleDataWire n) (register n) (register_isQuantum n)
    (carryCleanBasis n) (rippleCircuit n)
    (Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n)))
    (rippleDataPerm n) (rippleCircuit_denote n) (rippleNetwork_clean_action n) mode

/-- Every cleanup assertion in the complete ripple adder satisfies ReQWIRE validity. -/
theorem rippleOracleCircuit_valid (n : ℕ) : (rippleOracleCircuit n).ValidAncilla :=
  Circuit.withWorkspace_valid (rippleDataWire n) (register n) (register_isQuantum n)
    (carryCleanBasis n) (rippleCircuit n)
    (Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n)))
    (rippleDataPerm n) (rippleCircuit_denote n) (rippleNetwork_clean_action n)

end LeanQWIRE.Oracle.Arithmetic
