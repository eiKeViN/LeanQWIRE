/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Registers

/-! # Bit coordinates and arithmetic words

The little-endian register convention used by ripple arithmetic is the existing
BitVec interpretation, not a second integer encoding. These lemmas expose its
coordinate and complement laws to ordinary simplification.
-/

@[expose] public section
namespace SQIR.Register

@[simp] theorem toBitVecLE_getLsbD {n : Nat} (x : Register n) (i : Fin n) :
    (toBitVecLE x).getLsbD i = x i := by
  rw [← BitVec.getMsbD_rev]
  change (BitVec.ofFnBE (Examples.QFT.reverseBits x)).getMsbD i.rev = _
  rw [BitVec.getMsbD_ofFnBE]
  exact congrArg x (Fin.rev_rev i)

/-- Natural bitvector construction is precisely the established LE encoding. -/
@[simp] theorem toBitVecLE_ofNatLE_eq (n k : Nat) :
    toBitVecLE (ofNatLE n k) = BitVec.ofNat n k := by
  apply BitVec.eq_of_toNat_eq
  simp only [toBitVecLE_ofNatLE, BitVec.toNat_ofNat]

/-- Coordinate zero is the least significant arithmetic bit. -/
@[simp] theorem ofNatLE_apply {n : Nat} (k : Nat) (i : Fin n) :
    ofNatLE n k i = k.testBit i.val := by
  rw [← toBitVecLE_getLsbD (ofNatLE n k) i, toBitVecLE_ofNatLE_eq, BitVec.getLsbD_ofNat]
  simp only [i.isLt, decide_true, Bool.true_and]

/-- Reading then encoding an LE register retains every bit, including leading zeroes. -/
@[simp] theorem ofNatLE_toBitVecLE {n : Nat} (x : Register n) :
    ofNatLE n (toBitVecLE x).toNat = x := by
  simp only [ofNatLE, toBitVecLE, toBitVecBE_toNat, ofNatBE_value,
    reverseBits_reverseBits]

/-- Equality of actual arithmetic integers is sufficient for register equality. -/
theorem toBitVecLE_toNat_injective (n : Nat) :
    Function.Injective (fun x : Register n => (toBitVecLE x).toNat) := by
  intro x y h
  change (toBitVecLE x).toNat = (toBitVecLE y).toNat at h
  calc
    x = ofNatLE n (toBitVecLE x).toNat := (ofNatLE_toBitVecLE x).symm
    _ = ofNatLE n (toBitVecLE y).toNat := congrArg (ofNatLE n) h
    _ = y := ofNatLE_toBitVecLE y

/-- The complement is the bitwise, bounded natural complement used by subtraction. -/
theorem toBitVecLE_not {n : Nat} (x : Register n) :
    toBitVecLE (fun i => !x i) = ~~~toBitVecLE x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h₁ := toBitVecLE_getLsbD (fun i => !x i) (⟨i, hi⟩ : Fin n)
  have h₂ := toBitVecLE_getLsbD x (⟨i, hi⟩ : Fin n)
  simpa only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and, h₂] using h₁

theorem toNatLE_not {n : Nat} (x : Register n) :
    (toBitVecLE (fun i => !x i)).toNat = 2^n-1-(toBitVecLE x).toNat := by
  rw [toBitVecLE_not, BitVec.toNat_not]

end SQIR.Register
