/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Lowering

/-! # Operand-list freshness agrees with every emitted named decomposition -/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

@[simp] theorem namedGate_native_fresh {n : Nat} (q : Fin n) (g : Gate n) :
    (nativeGateOfGate g).Fresh q ↔ q ∉ g.support := by
  cases g <;> simp [nativeGateOfGate,NativeGate.Fresh,NativeGate.support,Gate.support]

theorem Circuit.toNative_fresh {n : Nat} (q : Fin n) (c : Circuit n) :
    c.toNative.Fresh q ↔ ∀ g ∈ c,q ∉ g.support := by
  induction c with
  | nil => simp [Circuit.toNative]
  | cons g tail ih =>
    simp only [Circuit.toNative,List.map_cons,NativeCircuit.fresh_cons,namedGate_native_fresh]
    simpa [Circuit.toNative] using
      (and_congr (Iff.rfl : (q ∉ g.support ↔ q ∉ g.support)) ih)

theorem Circuit.toNative_dagger_fresh {n : Nat} (q : Fin n) (c : Circuit n) :
    c.dagger.toNative.Fresh q ↔ c.toNative.Fresh q := by
  simp [toNative_fresh,Circuit.dagger,Gate.support_dagger]

namespace Decompositions

theorem C3SQRTX_fresh_iff {n : Nat} (a b c d q : Fin n) (h : [a,b,c,d].Nodup) :
    (C3SQRTX a b c d h).Fresh q ↔ q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d := by
  simp only [C3SQRTX,NativeCircuit.fresh_append,NativeCircuit.fresh_cons,
    NativeCircuit.fresh_nil,CRTX_fresh,NativeGate.fresh_cnot]
  tauto

theorem C4X_fresh_iff {n : Nat} (a b c d e q : Fin n) (h : [a,b,c,d,e].Nodup) :
    (C4X a b c d e h).Fresh q ↔ q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d ∧ q ≠ e := by
  have hinv (hh : [a,b,c,d].Nodup) :
      (RC3XGates a b c d hh).dagger.toNative.Fresh q ↔
        q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d := by
    rw [Circuit.toNative_dagger_fresh]
    exact RC3X_fresh_iff a b c d q hh
  simp only [C4X,NativeCircuit.fresh_append,CRTX_fresh,RC3X_fresh_iff,hinv,C3SQRTX_fresh_iff]
  tauto

end Decompositions
namespace Extraction

theorem Operands.unused_iff {n k : Nat} (qs : Operands n k) (q : Fin n) :
    (∀ i : Fin k,q ≠ qs.at i) ↔ q.val ∉ qs.values := by
  constructor
  · intro h hm
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    apply h (Fin.cast qs.length_eq i)
    apply Fin.ext
    have hc : Fin.cast qs.length_eq.symm (Fin.cast qs.length_eq i) = i := by
      apply Fin.ext; rfl
    simpa only [Operands.at,hc] using hi.symm
  · intro h i he
    apply h
    have hm := List.get_mem qs.values (Fin.cast qs.length_eq.symm i)
    have hv : q.val = qs.values.get (Fin.cast qs.length_eq.symm i) := congrArg Fin.val he
    rw [hv]
    exact hm

/-- No named decomposition introduces a spectator coordinate or loses its declared operands. -/
theorem lowerApp_fresh {n k : Nat} (g : Gate k) (qs : Operands n k) (q : Fin n) :
    (lowerApp g qs).Fresh q ↔ q.val ∉ qs.values := by
  rw [←qs.unused_iff q]
  cases g <;>
    simp only [lowerApp,NativeCircuit.fresh_cons,NativeCircuit.fresh_nil,
      Decompositions.CU1_fresh,
      Decompositions.CH_fresh,Decompositions.CCU1_fresh,Decompositions.CSWAP_fresh,
      Decompositions.C3X_fresh_iff,Decompositions.C4X_fresh_iff,
      nativeToffoli,toffoliMiddle,Circuit.toNative,List.map_append,List.map_cons,List.map_nil,
      NativeCircuit.fresh_append,nativeGateOfGate,NativeGate.Fresh,NativeGate.support,
      Finset.mem_singleton,Finset.mem_insert,not_or,Fin.forall_fin_succ,Fin.forall_fin_zero]
  all_goals tauto

/-- The source operand-list freshness test is exact for the emitted native program. -/
theorem Checked.fresh_erase_iff {n : Nat} (q : Fin n) (c : Checked n) :
    c.Fresh q ↔ c.erase.Fresh q.val := by
  induction c with
  | skip => simp [Fresh,lower,erase,Source.Fresh]
  | seq a b ih jh => simp only [Fresh,lower,NativeCircuit.fresh_append,erase,Source.Fresh,←ih,←jh]
  | app gate qs => exact lowerApp_fresh gate qs q

end Extraction
end SQIR
