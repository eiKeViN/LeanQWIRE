/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Lowering
public import Mathlib.Data.List.FinRange

/-! # Source npar, lossless checking and an independent literal native sequence -/

@[expose] public section
namespace SQIR.Extraction

def Operands.singleton {n : Nat} (q : Fin n) : Operands n 1 :=
  ⟨[q.val],rfl,by simp,by simp⟩

/-- The physical one-wire instruction denoted by each arity-one extraction name. -/
noncomputable def singleNative {n : Nat} : Gate 1 → Fin n → NativeGate n
  | .x,q => .single q Real.pi 0 Real.pi
  | .h,q => .single q (Real.pi/2) 0 Real.pi
  | .u1 a,q => .single q 0 0 a
  | .u2 phi lam,q => .single q (Real.pi/2) phi lam
  | .u3 theta phi lam,q => .single q theta phi lam

@[simp] theorem lowerApp_singleton {n : Nat} (g : Gate 1) (q : Fin n) :
    lowerApp g (Operands.singleton q) = [singleNative g q] := by cases g <;> rfl

def Checked.parallelList {n : Nat} (g : Gate 1) : List (Fin n) → Checked n
  | [] => .skip
  | q :: tail => .seq (.app g (Operands.singleton q)) (parallelList g tail)

theorem Checked.erase_parallelList {n : Nat} (g : Gate 1) (qs : List (Fin n)) :
    (parallelList g qs).erase =
      (qs.map Fin.val).foldr (fun q tail => Source.seq (.app g [q]) tail) .skip := by
  induction qs with
  | nil => rfl
  | cons q tail ih => simp only [parallelList,erase,List.map_cons,List.foldr_cons,
      Operands.singleton,ih]

/-- npar executes one actual native gate at each of its bounded positions, in list order. -/
theorem Checked.lower_parallelList {n : Nat} (g : Gate 1) (qs : List (Fin n)) :
    (parallelList g qs).lower = qs.map (singleNative g) := by
  induction qs with
  | nil => rfl
  | cons q tail ih => simp only [parallelList,lower,lowerApp_singleton,List.singleton_append,
      List.map_cons,ih]

private theorem finRange_values (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

def Checked.npar (n : Nat) (g : Gate 1) : Checked n := parallelList g (List.finRange n)

@[simp] theorem Checked.erase_npar (n : Nat) (g : Gate 1) :
    (npar n g).erase = nparSource n g := by
  rw [npar,erase_parallelList,finRange_values,nparSource]

theorem nparSource_check (n : Nat) (g : Gate 1) :
    (nparSource n g).check n = some (Checked.npar n g) := by
  rw [← Checked.erase_npar]
  exact Checked.check_erase _

theorem nparSource_denote (n : Nat) (g : Gate 1) :
    Source.denote n (nparSource n g) =
      some (NativeCircuit.matrix ((List.finRange n).map (singleNative g))) := by
  simp only [Source.denote,nparSource_check,Option.map_some,Checked.matrix,
    Checked.npar,Checked.lower_parallelList]

theorem Checked.npar_native_count (n : Nat) (g : Gate 1) :
    (npar n g).lower.length = n := by simp only [npar,lower_parallelList,List.length_map,
      List.length_finRange]

end SQIR.Extraction
