/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.QPE.Reversal
public import ForMathlib.Data.BitVec.OfFn

/-! # Integer interfaces for Shor's finite quantum registers

The Fourier layer uses big-endian coordinate labels. Arithmetic code may use
least-significant-first labels; both interpretations are explicit and connected
by the physical coordinate reversal. No integer-bit convention is implicit.
-/

@[expose] public section
namespace SQIR.Register
open scoped BigOperators

/-- Executable bitvector carrying the QFT layer's big-endian integer value. -/
def toBitVecBE {n : Nat} (x : Register n) : BitVec n := BitVec.ofFnBE x

/-- Least-significant-first arithmetic encoding, via the explicit coordinate reversal. -/
def toBitVecLE {n : Nat} (x : Register n) : BitVec n :=
  toBitVecBE (Examples.QFT.reverseBits x)

/-- The executable bitvector interpreter agrees with the existing Fourier integer specification. -/
theorem toBitVecBE_toNat {n : Nat} (x : Register n) :
    (toBitVecBE x).toNat = Examples.QFT.value x := by
  induction n with
  | zero => simp only [toBitVecBE, BitVec.ofFnBE, BitVec.toNat_cast, Examples.QFT.value]; rfl
  | succ n ih =>
    have hx : x = Fin.cons (x 0) (Fin.tail x) := by simp
    conv_lhs => rw [hx]
    rw [toBitVecBE, BitVec.ofFnBE_cons, BitVec.toNat_cons']
    change ((x 0).toNat <<< n) + (toBitVecBE (Fin.tail x)).toNat = _
    rw [ih]
    cases h : x 0 <;> simp [Examples.QFT.value, h, Nat.shiftLeft_eq] <;> rfl

/-- Exact finite integer correspondence, including leading zeroes and width zero. -/
def toFinBE (n : Nat) : Register n ≃ Fin (2^n) :=
  (BitVec.equivBoolVectorBE n).trans BitVec.equivFin.toEquiv

@[simp] theorem toFinBE_val {n : Nat} (x : Register n) :
    (toFinBE n x).val = Examples.QFT.value x := toBitVecBE_toNat x

/-- The sampled phase fraction uses the same finite integer as the arithmetic postprocessor. -/
theorem fraction_toFinBE {n : Nat} (x : Register n) :
    Examples.QFT.fraction x = ((toFinBE n x).val : ℝ) / 2^n := by
  rw [Examples.QFT.fraction_value, toFinBE_val]

/-- Encode an arbitrary natural, reducing it to the actual register width. -/
def ofNatBE (n k : Nat) : Register n :=
  (toFinBE n).symm ⟨k % 2^n, Nat.mod_lt _ (by positivity)⟩

@[simp] theorem toFinBE_ofNatBE (n k : Nat) :
    toFinBE n (ofNatBE n k) = ⟨k % 2^n, Nat.mod_lt _ (by positivity)⟩ :=
  (toFinBE n).apply_symm_apply _

@[simp] theorem value_ofNatBE (n k : Nat) :
    Examples.QFT.value (ofNatBE n k) = k % 2^n := by
  rw [← toFinBE_val]
  simp [ofNatBE]

@[simp] theorem ofNatBE_value {n : Nat} (x : Register n) :
    ofNatBE n (Examples.QFT.value x) = x := by
  apply (toFinBE n).injective
  apply Fin.ext
  simp [Nat.mod_eq_of_lt (Examples.QFT.value_lt_pow x)]

/-- Natural encodings agree exactly when their width-reduced representatives agree. -/
theorem ofNatBE_eq_iff (n a b : Nat) :
    ofNatBE n a = ofNatBE n b ↔ a % 2^n = b % 2^n := by
  constructor
  · intro h
    simpa using congrArg Examples.QFT.value h
  · intro h
    apply (toFinBE n).injective
    apply Fin.ext
    simpa using h

/-- No modular reduction occurs when the natural fits the register. -/
theorem value_ofNatBE_of_lt {n k : Nat} (hk : k < 2^n) :
    Examples.QFT.value (ofNatBE n k) = k := by
  simp [Nat.mod_eq_of_lt hk]

@[simp] theorem reverseBits_reverseBits {n : Nat} (x : Register n) :
    Examples.QFT.reverseBits (Examples.QFT.reverseBits x) = x := by
  funext q
  change x q.rev.rev = x q
  rw [Fin.rev_rev]

/-- Bitvector arithmetic's least-significant coordinate is exactly the QFT reversed value. -/
theorem toBitVecLE_toNat {n : Nat} (x : Register n) :
    (toBitVecLE x).toNat = Examples.QFT.reverseValue x := by
  rw [toBitVecLE, toBitVecBE_toNat]
  have h := Examples.QFT.reverseValue_reverse (Examples.QFT.reverseBits x)
  simpa only [reverseBits_reverseBits] using h.symm

/-- Arithmetic encoding uses coordinate zero as the least significant bit. -/
def ofNatLE (n k : Nat) : Register n := Examples.QFT.reverseBits (ofNatBE n k)

@[simp] theorem toBitVecLE_ofNatLE (n k : Nat) :
    (toBitVecLE (ofNatLE n k)).toNat = k % 2^n := by
  simp only [toBitVecLE, ofNatLE, reverseBits_reverseBits, toBitVecBE_toNat, value_ofNatBE]

/-- Embed a bounded residue without losing its natural-number representative. -/
def ofFinBE {N : Nat} (n : Nat) (_hN : N ≤ 2^n) (x : Fin N) : Register n :=
  ofNatBE n x.val

@[simp] theorem value_ofFinBE {N : Nat} (n : Nat) (hN : N ≤ 2^n) (x : Fin N) :
    Examples.QFT.value (ofFinBE n hN x) = x.val := by
  apply value_ofNatBE_of_lt
  exact lt_of_lt_of_le x.isLt hN

/-- Residue basis labels embed injectively in the larger power-of-two register. -/
theorem ofFinBE_injective {N : Nat} (n : Nat) (hN : N ≤ 2^n) :
    Function.Injective (ofFinBE n hN) := by
  intro x y h
  apply Fin.ext
  simpa using congrArg Examples.QFT.value h

/-- The image is exactly the valid residue subspace used by modular multiplication. -/
theorem mem_range_ofFinBE {N : Nat} (n : Nat) (hN : N ≤ 2^n) (x : Register n) :
    x ∈ Set.range (ofFinBE n hN) ↔ Examples.QFT.value x < N := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [value_ofFinBE]
    exact y.isLt
  · intro hx
    exact ⟨⟨Examples.QFT.value x, hx⟩, ofNatBE_value x⟩

/-- Modular arithmetic reference output; this is not a circuit or reversibility claim. -/
def mulModBE {n : Nat} (N a : Nat) (x : Register n) : Register n :=
  ofNatBE n ((a * Examples.QFT.value x) % N)

/-- The register width preserves the modular result exactly when it can represent all residues. -/
theorem value_mulModBE {n : Nat} (N a : Nat) (hN : 0 < N) (hwidth : N ≤ 2^n)
    (x : Register n) :
    Examples.QFT.value (mulModBE N a x) = (a * Examples.QFT.value x) % N := by
  apply value_ofNatBE_of_lt
  exact lt_of_lt_of_le (Nat.mod_lt _ hN) hwidth

/-- Bitwise XOR of the basis labels agrees exactly with natural-number XOR. -/
theorem value_xor {n : Nat} (x y : Register n) :
    Examples.QFT.value (fun q => x q ^^ y q) =
      Examples.QFT.value x ^^^ Examples.QFT.value y := by
  rw [← toBitVecBE_toNat, toBitVecBE, BitVec.ofFnBE_xor, BitVec.toNat_xor]
  change (toBitVecBE x).toNat ^^^ (toBitVecBE y).toNat = _
  rw [toBitVecBE_toNat, toBitVecBE_toNat]

/-- Significance of a physical coordinate in the big-endian interpretation. -/
def weightBE {n : Nat} (q : Fin n) : Nat := 2^(n-1-q.val)

/-- Updating a bit has a subtraction-free arithmetic contract, valid over naturals. -/
theorem value_update_balance {n : Nat} (x : Register n) (q : Fin n) (b : Bool) :
    Examples.QFT.value (Function.update x q b) + (if x q then weightBE q else 0) =
      Examples.QFT.value x + (if b then weightBE q else 0) := by
  classical
  let old : Fin n → Nat := fun i => if x i then weightBE i else 0
  let new : Fin n → Nat := fun i => if Function.update x q b i then weightBE i else 0
  have he : ∑ i ∈ Finset.univ.erase q, new i = ∑ i ∈ Finset.univ.erase q, old i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [new, old, (Finset.mem_erase.mp hi).1]
  have ho := Finset.sum_erase_add (s := Finset.univ) old (Finset.mem_univ q)
  have hn := Finset.sum_erase_add (s := Finset.univ) new (Finset.mem_univ q)
  rw [he] at hn
  simp only [old, new, Function.update_self] at ho hn
  simp only [Examples.QFT.value_sum, weightBE] at *
  omega

/-- The actual CNOT coordinate permutation has the same arithmetic update contract. -/
theorem value_cnot_balance {n : Nat} (c t : Fin n) (hct : c ≠ t) (x : Register n) :
    Examples.QFT.value (Register.cnot c t hct x) + (if x t then weightBE t else 0) =
      Examples.QFT.value x + (if x t ^^ x c then weightBE t else 0) :=
  value_update_balance x t (x t ^^ x c)

end SQIR.Register
