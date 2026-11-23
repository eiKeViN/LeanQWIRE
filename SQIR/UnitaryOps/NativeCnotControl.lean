/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Native
public import SQIR.UnitaryOps.NativeToffoli
public import SQIR.Syntax.RegisterSplit
public import ForMathlib.LinearAlgebra.Matrix.UnitaryTransport

/-! # Native Toffoli is coherent control of an indexed CNOT -/

@[expose] public section
namespace SQIR

set_option backward.isDefEq.respectTransparency false

/-- Native controlled-CNOT synthesis adds a fresh first coordinate and emits fifteen gates. -/
theorem nativeCnotControl_matrix {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    NativeCircuit.matrix ((nativeToffoli (0 : Fin (n + 1)) c.succ t.succ
      (by exact (Fin.succ_ne_zero _).symm) (by exact (Fin.succ_ne_zero _).symm) (by simpa using hct)).toNative) =
      Matrix.unitaryTransport (Register.splitSucc n)
        (Qubit.booleanControllize (NativeGate.cnot c t hct).matrix) := by
  rw [Circuit.matrix_toNative, nativeToffoli_matrix]
  apply Subtype.ext
  ext a b
  simp only [Matrix.unitaryPerm_apply, Matrix.unitaryTransport_apply]
  have he : Register.splitSucc n
      ((Register.toffoli (0 : Fin (n + 1)) c.succ t.succ
        (by exact (Fin.succ_ne_zero _).symm) (by exact (Fin.succ_ne_zero _).symm) (by simpa using hct)).symm a) =
      (a 0, if a 0 then (Register.cnot c t hct).symm (fun q => a q.succ)
        else fun q => a q.succ) := by
    apply Prod.ext
    · simp [Register.splitSucc, Register.toffoli, (Fin.succ_ne_zero t).symm]
    · funext q
      cases hc : a 0 <;> by_cases hq : q = t <;>
        simp [Register.splitSucc, Register.toffoli, Register.cnot, hc, hq,
          Function.update_apply]
  have heq :
      ((Register.toffoli (0 : Fin (n + 1)) c.succ t.succ
        (by exact (Fin.succ_ne_zero _).symm) (by exact (Fin.succ_ne_zero _).symm) (by simpa using hct)).symm a = b) ↔
      ((a 0, if a 0 then (Register.cnot c t hct).symm (fun q => a q.succ)
        else fun q => a q.succ) = Register.splitSucc n b) := by
    rw [← he]
    exact (Register.splitSucc n).injective.eq_iff.symm
  simp only [heq]
  cases ha : a 0 <;> cases hb : b 0 <;>
    simp [Register.splitSucc, ha, hb, NativeGate.matrix, Matrix.unitaryPerm_apply, Matrix.one_apply]

end SQIR
