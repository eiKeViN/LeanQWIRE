/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularLayout
public import Mathlib.Data.List.FinRange

/-! # Disjoint physical word placements for the modular adder -/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

def addPairs (n : Nat) : List (Fin (total n) × Fin (total n)) :=
  (constantWires n).zip (accumulatorWires n)
def modulusPairs (n : Nat) : List (Fin (total n) × Fin (total n)) :=
  (modulusWires n).zip (accumulatorWires n)

@[simp] theorem addPairs_fst (n : Nat) : (addPairs n).map Prod.fst = constantWires n := by
  apply List.map_fst_zip
  simp [constantWires,accumulatorWires]
@[simp] theorem addPairs_snd (n : Nat) : (addPairs n).map Prod.snd = accumulatorWires n := by
  apply List.map_snd_zip
  simp [constantWires,accumulatorWires]
@[simp] theorem modulusPairs_fst (n : Nat) : (modulusPairs n).map Prod.fst = modulusWires n := by
  apply List.map_fst_zip
  simp [modulusWires,accumulatorWires]
@[simp] theorem modulusPairs_snd (n : Nat) : (modulusPairs n).map Prod.snd = accumulatorWires n := by
  apply List.map_snd_zip
  simp [modulusWires,accumulatorWires]
@[simp] theorem length_addPairs (n : Nat) : (addPairs n).length = width n := by
  simp [addPairs,constantWires,accumulatorWires,width]
@[simp] theorem length_modulusPairs (n : Nat) : (modulusPairs n).length = width n := by
  simp [modulusPairs,modulusWires,accumulatorWires,width]

private theorem wires_perm {m : Nat} (ps : List (Fin m × Fin m)) :
    (Ripple.wires ps).Perm (ps.map Prod.fst ++ ps.map Prod.snd) := by
  induction ps with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [Ripple.wires,List.map_cons,List.cons_append]
    exact (List.Perm.cons a (List.Perm.cons b ih)).trans
      (List.Perm.cons a List.perm_middle.symm)

theorem mem_wires_iff {m : Nat} (q : Fin m) (ps : List (Fin m×Fin m)) :
    q ∈ Ripple.wires ps ↔ q ∈ ps.map Prod.fst ∨ q ∈ ps.map Prod.snd := by
  rw [(wires_perm ps).mem_iff,List.mem_append]

@[simp] theorem nodup_dataWires (n : Nat) : (dataWires n).Nodup := by
  apply List.nodup_ofFn_ofInjective
  exact Fin.castAdd_injective _ _
@[simp] theorem nodup_modulusWires (n : Nat) : (modulusWires n).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [modulusWire] at hv
  omega
@[simp] theorem nodup_accumulatorWires (n : Nat) : (accumulatorWires n).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [accumulatorWire] at hv
  omega
@[simp] theorem nodup_constantWires (n : Nat) : (constantWires n).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [constantWire] at hv
  omega

theorem constant_accumulator_disjoint (n : Nat) :
    (constantWires n).Disjoint (accumulatorWires n) := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq'
  have h := congrArg Fin.val hj
  have hi := j.isLt
  dsimp only [constantWire,accumulatorWire,constantStart,accumulatorStart] at h
  omega

theorem modulus_accumulator_disjoint (n : Nat) :
    (modulusWires n).Disjoint (accumulatorWires n) := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq'
  have h := congrArg Fin.val hj
  have hi := i.isLt
  dsimp only [modulusWire,accumulatorWire,modulusStart,accumulatorStart] at h
  omega

theorem nodup_addPairs_wires (n : Nat) : (Ripple.wires (addPairs n)).Nodup := by
  apply (wires_perm (addPairs n)).nodup_iff.mpr
  rw [addPairs_fst,addPairs_snd]
  exact (nodup_constantWires n).append (nodup_accumulatorWires n) (constant_accumulator_disjoint n)
theorem nodup_modulusPairs_wires (n : Nat) : (Ripple.wires (modulusPairs n)).Nodup := by
  apply (wires_perm (modulusPairs n)).nodup_iff.mpr
  rw [modulusPairs_fst,modulusPairs_snd]
  exact (nodup_modulusWires n).append (nodup_accumulatorWires n) (modulus_accumulator_disjoint n)

theorem not_mem_addPairs_wires_of_lt {n : Nat} (q : Fin (total n))
    (hq : q.val < modulusStart n) : q ∉ Ripple.wires (addPairs n) := by
  rw [mem_wires_iff,addPairs_fst,addPairs_snd]
  intro h
  rcases h with h | h
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have hv := congrArg Fin.val hi
    dsimp only [constantWire,constantStart,modulusStart] at hv hq
    omega
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have hv := congrArg Fin.val hi
    dsimp only [accumulatorWire,accumulatorStart,modulusStart] at hv hq
    omega

theorem not_mem_modulusPairs_wires_of_lt {n : Nat} (q : Fin (total n))
    (hq : q.val < modulusStart n) : q ∉ Ripple.wires (modulusPairs n) := by
  rw [mem_wires_iff,modulusPairs_fst,modulusPairs_snd]
  intro h
  rcases h with h | h
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have hv := congrArg Fin.val hi
    dsimp only [modulusWire] at hv
    omega
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have hv := congrArg Fin.val hi
    dsimp only [accumulatorWire,accumulatorStart,modulusStart] at hv hq
    omega

theorem nodup_addPairs (n : Nat) :
    (flagWire n :: carryWire n :: Ripple.wires (addPairs n)).Nodup := by
  apply List.Nodup.cons
  · simp only [List.mem_cons,not_or]
    constructor
    · apply Fin.ne_of_val_ne
      dsimp only [flagWire,carryWire]
      omega
    · apply not_mem_addPairs_wires_of_lt
      dsimp only [flagWire,modulusStart]
      omega
  · apply List.Nodup.cons
    · apply not_mem_addPairs_wires_of_lt
      dsimp only [carryWire,modulusStart]
      omega
    · exact nodup_addPairs_wires n

theorem nodup_modulusPairs (n : Nat) :
    (flagWire n :: carryWire n :: Ripple.wires (modulusPairs n)).Nodup := by
  apply List.Nodup.cons
  · simp only [List.mem_cons,not_or]
    constructor
    · apply Fin.ne_of_val_ne
      dsimp only [flagWire,carryWire]
      omega
    · apply not_mem_modulusPairs_wires_of_lt
      dsimp only [flagWire,modulusStart]
      omega
  · apply List.Nodup.cons
    · apply not_mem_modulusPairs_wires_of_lt
      dsimp only [carryWire,modulusStart]
      omega
    · exact nodup_modulusPairs_wires n

end SQIR.Shor.Arithmetic.Modular
