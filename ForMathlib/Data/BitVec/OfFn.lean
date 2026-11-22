/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.BitVec
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Boolean function vectors and finite bitvectors

The conversion follows the core `ofBoolListBE` implementation. Coordinate zero
is the most significant bit. The equivalence makes bitvector arithmetic available
to clients whose basis labels are functions `Fin n → Bool`.
-/

@[expose] public section
namespace BitVec

/-- Construct a bitvector from its most-significant-first coordinates. -/
def ofFnBE {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (ofBoolListBE (List.ofFn f)).cast (by simp)

/-- Read a bitvector as most-significant-first coordinates. -/
def toFnBE {n : Nat} (v : BitVec n) : Fin n → Bool := fun q => v.getMsbD q

@[simp] theorem getMsbD_ofFnBE {n : Nat} (f : Fin n → Bool) (q : Fin n) :
    (ofFnBE f).getMsbD q = f q := by
  simp [ofFnBE, List.getD_eq_getElem?_getD, q.isLt]

@[simp] theorem toFnBE_ofFnBE {n : Nat} (f : Fin n → Bool) :
    toFnBE (ofFnBE f) = f := by
  funext q
  exact getMsbD_ofFnBE f q

@[simp] theorem ofFnBE_toFnBE {n : Nat} (v : BitVec n) :
    ofFnBE (toFnBE v) = v := by
  apply eq_of_getMsbD_eq
  intro i hi
  exact getMsbD_ofFnBE (toFnBE v) ⟨i, hi⟩

/-- Exact executable correspondence, retaining all leading zeroes. -/
def equivBoolVectorBE (n : Nat) : (Fin n → Bool) ≃ BitVec n where
  toFun := ofFnBE
  invFun := toFnBE
  left_inv := toFnBE_ofFnBE
  right_inv := ofFnBE_toFnBE

@[simp] theorem ofFnBE_cons {n : Nat} (b : Bool) (f : Fin n → Bool) :
    ofFnBE (Fin.cons b f) = BitVec.cons b (ofFnBE f) := by
  apply eq_of_getMsbD_eq
  intro i hi
  cases i with
  | zero => simpa using getMsbD_ofFnBE (Fin.cons b f) (0 : Fin (n+1))
  | succ i =>
    rw [BitVec.getMsbD_cons_succ]
    calc
      _ = f ⟨i, by omega⟩ := by
        have hq : (⟨i+1, hi⟩ : Fin (n+1)) = (⟨i, by omega⟩ : Fin n).succ := rfl
        simpa only [hq, Fin.cons_succ] using
          getMsbD_ofFnBE (Fin.cons b f) (⟨i+1, hi⟩ : Fin (n+1))
      _ = _ := (getMsbD_ofFnBE f ⟨i, by omega⟩).symm

/-- Coordinate XOR is exactly the existing executable bitvector XOR. -/
@[simp] theorem ofFnBE_xor {n : Nat} (f g : Fin n → Bool) :
    ofFnBE (fun q => f q ^^ g q) = ofFnBE f ^^^ ofFnBE g := by
  apply eq_of_getMsbD_eq
  intro i hi
  rw [BitVec.getMsbD_xor, getMsbD_ofFnBE f ⟨i,hi⟩, getMsbD_ofFnBE g ⟨i,hi⟩]
  exact getMsbD_ofFnBE (fun q => f q ^^ g q) ⟨i,hi⟩

end BitVec
