/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Frontend
public import SQIR.ExtractionGateSet.Freshness
public import Mathlib.Data.List.FinRange

/-! # Raw symbolic operand mapping is linked to checked native semantics

The name-preserving map keeps every extraction constructor and real parameter. Its native
lowering is exactly the instructionwise native operand map. The raw-list transformation is
connected by lossless checking, including rejection when a user-supplied map aliases operands.
-/

@[expose] public section
namespace SQIR.Extraction
set_option backward.isDefEq.respectTransparency false

def natMap {m n : Nat} (f : Fin m ↪ Fin n) (q : Nat) : Nat :=
  if h : q < m then (f ⟨q,h⟩).val else 0

def Operands.map {m n k : Nat} (f : Fin m ↪ Fin n) (qs : Operands m k) : Operands n k where
  values := List.ofFn (fun i => (f (qs.at i)).val)
  length_eq := List.length_ofFn
  bounded := by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact (f (qs.at i)).isLt
  distinct := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    apply qs.at_injective
    apply f.injective
    exact Fin.ext hij

@[simp] theorem Operands.at_map {m n k : Nat} (f : Fin m ↪ Fin n)
    (qs : Operands m k) (i : Fin k) : (qs.map f).at i = f (qs.at i) := by
  apply Fin.ext
  simp [Operands.map,Operands.at]

theorem Operands.values_map {m n k : Nat} (f : Fin m ↪ Fin n) (qs : Operands m k) :
    (qs.map f).values = qs.values.map (natMap f) := by
  apply List.ext_getElem
  · simp [Operands.map,qs.length_eq]
  · intro i hi hj
    have hidx : i < qs.values.length := by simpa using hj
    have hqi : qs.values[i]'hidx < m := qs.bounded _ (List.getElem_mem hidx)
    simp only [Operands.map,List.getElem_ofFn,List.getElem_map,natMap]
    rw [dite_eq_left hqi]
    rfl

/-- Unlike native canonicalization, this map retains the fourteen original symbolic names. -/
def Checked.mapNamed {m n : Nat} (f : Fin m ↪ Fin n) : Checked m → Checked n
  | .skip => .skip
  | .seq a b => .seq (a.mapNamed f) (b.mapNamed f)
  | .app gate qs => .app gate (qs.map f)

theorem Checked.erase_mapNamed {m n : Nat} (f : Fin m ↪ Fin n) (c : Checked m) :
    (c.mapNamed f).erase = c.erase.mapQubits (natMap f) := by
  induction c with
  | skip => rfl
  | seq a b ih jh => simp only [mapNamed,erase,Source.mapQubits,ih,jh]
  | app gate qs => simp only [mapNamed,erase,Source.mapQubits,Operands.values_map]

/-- All optimized decomposition words commute with an injective coordinate rename literally. -/
theorem lowerApp_map {m n k : Nat} (f : Fin m ↪ Fin n) (g : Gate k) (qs : Operands m k) :
    lowerApp g (qs.map f) = NativeCircuit.map f (lowerApp g qs) := by
  cases g <;>
    simp only [lowerApp,Operands.at_map,NativeCircuit.map,NativeGate.map,
      Decompositions.CU1,Decompositions.CH,Decompositions.CCU1,Decompositions.CSWAP,
      Decompositions.C3X,Decompositions.C3XGates,Decompositions.C4X,Decompositions.RC3X,
      Decompositions.RC3XGates,Decompositions.C3SQRTX,Decompositions.CRTX,
      nativeToffoli,toffoliMiddle,Circuit.toNative,Circuit.dagger,Gate.dagger,
      List.map_append,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
      nativeGateOfGate]

/-- Name-preserving IR mapping and native canonical mapping have identical emitted instructions. -/
theorem Checked.lower_mapNamed {m n : Nat} (f : Fin m ↪ Fin n) (c : Checked m) :
    (c.mapNamed f).lower = NativeCircuit.map f c.lower := by
  induction c with
  | skip => rfl
  | seq a b ih jh => simp only [mapNamed,lower,ih,jh,NativeCircuit.map_append]
  | app gate qs => exact lowerApp_map f gate qs

/-- The public raw symbolic map is accepted as precisely the mapped checked source. -/
theorem Source.check_mapQubits {m n : Nat} (f : Fin m ↪ Fin n) {s : Source} {c : Checked m}
    (h : s.check m = some c) :
    (s.mapQubits (natMap f)).check n = some (c.mapNamed f) := by
  rw [←Source.erase_of_check h,←Checked.erase_mapNamed,Checked.check_erase]

/-- Full semantic bridge for raw symbolic permutation mapping, retaining every scalar phase. -/
theorem Source.denote_mapQubits {n : Nat} (e : Equiv.Perm (Fin n)) {s : Source} {c : Checked n}
    (h : s.check n = some c) :
    Source.denote n (s.mapQubits (natMap e.toEmbedding)) =
      some (Matrix.unitaryTransport (Register.relabel e).symm c.matrix) := by
  simp only [Source.denote,Source.check_mapQubits e.toEmbedding h,Option.map_some,
    Checked.matrix,Checked.lower_mapNamed,NativeCircuit.matrix_map_relabel]

end SQIR.Extraction
