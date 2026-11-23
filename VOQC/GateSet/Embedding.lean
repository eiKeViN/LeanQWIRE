/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateSet.Basic
public import SQIR.UnitaryOps.NativeEmbedding

/-! # Concrete operand embedding and tensor padding for every checked gate basis -/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem GateSet.matrix_map_left {G} (S : GateSet G) {m : Nat} (k : Nat)
    (c : GateList G m) :
    S.matrix (GateList.mapQubits (Fin.castAddEmb k) c) =
      Matrix.unitaryTransport (Register.splitAdd m k) (Matrix.unitaryTensor (S.matrix c) 1) := by
  unfold GateSet.matrix
  rw [← S.lowerList_map,NativeCircuit.matrix_map_left]

theorem GateSet.matrix_map_right {G} (S : GateSet G) (k : Nat) {m : Nat}
    (c : GateList G m) :
    S.matrix (GateList.mapQubits (Fin.natAddEmb k) c) =
      Matrix.unitaryTransport (Register.splitAdd k m) (Matrix.unitaryTensor 1 (S.matrix c)) := by
  unfold GateSet.matrix
  rw [← S.lowerList_map,NativeCircuit.matrix_map_right]

/-- Widening on the right keeps the exact original natural-number operand list. -/
theorem Operands.map_castAdd_values {m arity : Nat} (k : Nat) (qs : Operands m arity) :
    (Operands.map (Fin.castAddEmb k) qs).values = qs.values := by
  apply List.ext_getElem
  · simpa only [Operands.map,List.length_ofFn] using qs.length_eq.symm
  · intro i hi hj
    simp [Operands.map,Extraction.Operands.at]

theorem Application.erase_map_left {G m} (k : Nat) (a : Application G m) :
    (a.mapQubits (Fin.castAddEmb k)).erase = a.erase := by
  cases a
  simp only [Application.mapQubits,Application.erase,Operands.map_castAdd_values]

theorem GateList.erase_map_left {G m} (k : Nat) (c : GateList G m) :
    eraseList (GateList.mapQubits (Fin.castAddEmb k) c) = eraseList c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    simpa only [GateList.mapQubits,List.map_cons,eraseList,Application.erase_map_left]
      using congrArg (List.cons a.erase) ih

theorem RawApplication.erase_of_check {G n} {raw : RawApplication G} {a : Application G n}
    (h : raw.check n = some a) : a.erase = raw := by
  cases raw with
  | @app arity g qs =>
    cases hc : Extraction.checkOperands n arity qs with
    | none => simp [RawApplication.check,hc] at h
    | some ops =>
      have he : Application.app g ops = a := by simpa [RawApplication.check,hc] using h
      rw [← he]
      simp only [Application.erase,Extraction.values_of_checkOperands hc]

/-- Successful checking preserves constructors, real/rational parameters, order and all operands. -/
theorem eraseList_of_checkList {G n} {raw : List (RawApplication G)} {c : GateList G n}
    (h : checkList n raw = some c) : eraseList c = raw := by
  induction raw generalizing c with
  | nil => simpa [checkList,eraseList] using h.symm
  | cons a tail ih =>
    cases ha : a.check n with
    | none => simp [checkList,ha] at h
    | some a' =>
      cases ht : checkList n tail with
      | none => simp [checkList,ha,ht] at h
      | some rest =>
        have he : a'::rest = c := by simpa [checkList,ha,ht] using h
        rw [← he]
        change a'.erase :: eraseList rest = a :: tail
        rw [RawApplication.erase_of_check ha,ih ht]

end VOQC
