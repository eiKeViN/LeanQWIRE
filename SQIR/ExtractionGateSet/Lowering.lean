/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Syntax
public import SQIR.GateDecompositions.Basic
public import SQIR.GateDecompositions.MultiControlledSyntax
public import SQIR.UnitaryOps.ProgramControlAt
public import SQIR.UnitaryOps.Relabel

/-! # Named extraction gate set compiled to actual native instructions

All fourteen source gate families are represented by arity-indexed names and bounded, distinct
operand lists. Lowering uses their verified native decompositions. Inversion, coherent control,
register maps and decomposition passes emit the same concrete U3/CNOT language, retaining exact
real parameters. This mathematical IR does not claim a floating-point OCaml extraction runtime.
-/

@[expose] public section
namespace SQIR.Extraction
set_option backward.isDefEq.respectTransparency false

theorem Operands.ne {n k : Nat} (qs : Operands n k) (i j : Fin k) (hij : i ≠ j) :
    qs.at i ≠ qs.at j := fun h => hij (qs.at_injective h)

/-- Each named application expands into its concrete, source-optimized native circuit. -/
noncomputable def lowerApp {n : Nat} : {arity : Nat} → Gate arity →
    Operands n arity → NativeCircuit n
  | _, .x, qs => [.single (qs.at 0) Real.pi 0 Real.pi]
  | _, .h, qs => [.single (qs.at 0) (Real.pi/2) 0 Real.pi]
  | _, .u1 angle, qs => [.single (qs.at 0) 0 0 angle]
  | _, .u2 phi lam, qs => [.single (qs.at 0) (Real.pi/2) phi lam]
  | _, .u3 theta phi lam, qs => [.single (qs.at 0) theta phi lam]
  | _, .cx, qs => [.cnot (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))]
  | _, .cu1 angle, qs => Decompositions.CU1 angle (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))
  | _, .ch, qs => Decompositions.CH (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))
  | _, .swap, qs =>
      [.cnot (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide)),
       .cnot (qs.at 1) (qs.at 0) (qs.ne 1 0 (by decide)),
       .cnot (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))]
  | _, .ccx, qs =>
      (nativeToffoli (qs.at 0) (qs.at 1) (qs.at 2)
        (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide))).toNative
  | _, .ccu1 angle, qs => Decompositions.CCU1 angle (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide))
  | _, .cswap, qs => Decompositions.CSWAP (qs.at 0) (qs.at 1) (qs.at 2)
      (qs.ne 0 1 (by decide)) (qs.ne 0 2 (by decide)) (qs.ne 1 2 (by decide))
  | _, .c3x, qs => Decompositions.C3X (qs.at 0) (qs.at 1) (qs.at 2) (qs.at 3)
      (by simpa using (List.Nodup.map qs.at_injective (by decide :
        ([0,1,2,3] : List (Fin 4)).Nodup)))
  | _, .c4x, qs => Decompositions.C4X (qs.at 0) (qs.at 1) (qs.at 2) (qs.at 3) (qs.at 4)
      (by simpa using (List.Nodup.map qs.at_injective (by decide :
        ([0,1,2,3,4] : List (Fin 5)).Nodup)))

noncomputable def Checked.lower {n : Nat} : Checked n → NativeCircuit n
  | .skip => []
  | .seq a b => a.lower ++ b.lower
  | .app gate qs => lowerApp gate qs

/-- Source-style base translation contains ordinary U3/CNOT leaves only. -/
noncomputable def Checked.toBase {n : Nat} (c : Checked n) : UnitaryProgram n :=
  NativeCircuit.toProgram c.lower

noncomputable def Checked.matrix {n : Nat} (c : Checked n) := c.lower.matrix

@[simp] theorem Checked.matrix_seq {n : Nat} (a b : Checked n) :
    (Checked.seq a b).matrix = b.matrix * a.matrix := NativeCircuit.matrix_append _ _


@[simp] theorem Checked.toBase_matrix {n : Nat} (c : Checked n) :
    c.toBase.matrix = c.matrix := NativeCircuit.toProgram_matrix _

@[simp] theorem Checked.lower_toBase {n : Nat} (c : Checked n) : c.toBase.lower = c.lower :=
  NativeCircuit.lower_toProgram _

/-- Re-encode one concrete native instruction in the named extraction IR. -/
def Checked.ofNativeGate {n : Nat} : NativeGate n → Checked n
  | .single q theta phi lam => .app (.u3 theta phi lam)
      ⟨[q.val],rfl,by simp,by simp⟩
  | .cnot c t hct => .app .cx
      ⟨[c.val,t.val],rfl,by simp [c.isLt,t.isLt],by
        have h : c.val ≠ t.val := fun he => hct (Fin.ext he)
        simpa using h⟩

@[simp] theorem Checked.lower_ofNativeGate {n : Nat} (g : NativeGate n) :
    (Checked.ofNativeGate g).lower = [g] := by cases g <;> rfl

def Checked.ofNative {n : Nat} : NativeCircuit n → Checked n
  | [] => .skip
  | g :: tail => .seq (ofNativeGate g) (ofNative tail)

@[simp] theorem Checked.lower_ofNative {n : Nat} (c : NativeCircuit n) :
    (Checked.ofNative c).lower = c := by
  induction c with
  | nil => rfl
  | cons g tail ih => simp only [ofNative,lower,lower_ofNativeGate,List.singleton_append,ih]

/-- Exported native leaves are a fixed point of named-IR re-encoding and lowering. -/
@[simp] theorem Checked.matrix_ofNative {n : Nat} (c : NativeCircuit n) :
    (Checked.ofNative c).matrix = c.matrix := by simp only [matrix,lower_ofNative]

/-- Checked source denotation refuses malformed programs instead of assigning a dummy SKIP. -/
noncomputable def Source.toBase (n : Nat) (s : Source) : Option (UnitaryProgram n) :=
  (s.check n).map Checked.toBase

noncomputable def Source.denote (n : Nat) (s : Source) :=
  (s.check n).map Checked.matrix

@[simp] theorem Source.toBase_isSome_iff (n : Nat) (s : Source) :
    (s.toBase n).isSome = true ↔ s.WellTyped n := by simp [toBase]

/-- Inversion emits actual native adjoints rather than assuming named phases self-inverse. -/
noncomputable def Checked.invert {n : Nat} (c : Checked n) : Checked n :=
  .ofNative c.toBase.dagger.lower

theorem Checked.invert_matrix {n : Nat} (c : Checked n) : c.invert.matrix = c.matrix⁻¹ := by
  simp only [invert,matrix_ofNative,UnitaryProgram.lower_correct,
    UnitaryProgram.matrix_dagger,toBase_matrix]

theorem Checked.invert_left_inverse {n : Nat} (c : Checked n) :
    (Checked.seq c c.invert).matrix = 1 := by
  rw [matrix_seq,invert_matrix,inv_mul_cancel]

theorem Checked.invert_right_inverse {n : Nat} (c : Checked n) :
    (Checked.seq c.invert c).matrix = 1 := by
  rw [matrix_seq,invert_matrix,mul_inv_cancel]

/-- Freshness concerns exactly the emitted operand lists, independent of real angle comparison. -/
def Checked.Fresh {n : Nat} (q : Fin n) (c : Checked n) : Prop := c.lower.Fresh q

theorem native_inverse_fresh {n : Nat} (q : Fin n) (c : NativeCircuit n) :
    NativeCircuit.Fresh q (NativeCircuit.toProgram c).dagger.lower ↔ c.Fresh q := by
  induction c with
  | nil => simp [NativeCircuit.toProgram,UnitaryProgram.dagger,UnitaryProgram.lower]
  | cons g tail ih =>
    cases g <;> simp_all [NativeCircuit.toProgram,NativeGate.toProgram,UnitaryProgram.dagger,
      UnitaryProgram.lower,NativeCircuit.Fresh,
      NativeGate.Fresh,NativeGate.support,or_imp,forall_and,and_comm]

theorem Checked.invert_fresh {n : Nat} (q : Fin n) (c : Checked n) :
    c.invert.Fresh q ↔ c.Fresh q := by
  simp only [Fresh,invert,lower_ofNative,toBase,native_inverse_fresh]

/-- The first source decomposition stage expands CCU1 and C4X applications. -/
noncomputable def Checked.decomposeToVOQC1 {n : Nat} : Checked n → Checked n
  | .skip => .skip
  | .seq a b => .seq a.decomposeToVOQC1 b.decomposeToVOQC1
  | .app (.ccu1 a) qs => .ofNative (lowerApp (.ccu1 a) qs)
  | .app .c4x qs => .ofNative (lowerApp .c4x qs)
  | .app gate qs => .app gate qs

/-- The second source stage expands CH, CU1, CSWAP and C3X applications. -/
noncomputable def Checked.decomposeToVOQC2 {n : Nat} : Checked n → Checked n
  | .skip => .skip
  | .seq a b => .seq a.decomposeToVOQC2 b.decomposeToVOQC2
  | .app .ch qs => .ofNative (lowerApp .ch qs)
  | .app (.cu1 a) qs => .ofNative (lowerApp (.cu1 a) qs)
  | .app .cswap qs => .ofNative (lowerApp .cswap qs)
  | .app .c3x qs => .ofNative (lowerApp .c3x qs)
  | .app gate qs => .app gate qs

theorem Checked.lower_decomposeToVOQC1 {n : Nat} (c : Checked n) :
    c.decomposeToVOQC1.lower = c.lower := by
  induction c with
  | skip => rfl
  | seq a b ih jh => simp only [decomposeToVOQC1,lower,ih,jh]
  | app gate qs => cases gate <;> simp [decomposeToVOQC1,lower]

theorem Checked.lower_decomposeToVOQC2 {n : Nat} (c : Checked n) :
    c.decomposeToVOQC2.lower = c.lower := by
  induction c with
  | skip => rfl
  | seq a b ih jh => simp only [decomposeToVOQC2,lower,ih,jh]
  | app gate qs => cases gate <;> simp [decomposeToVOQC2,lower]

noncomputable def Checked.decomposeToVOQC {n : Nat} (c : Checked n) : Checked n :=
  c.decomposeToVOQC1.decomposeToVOQC2

theorem Checked.decomposeToVOQC_matrix {n : Nat} (c : Checked n) :
    c.decomposeToVOQC.matrix = c.matrix := by
  simp only [decomposeToVOQC,matrix,lower_decomposeToVOQC2,lower_decomposeToVOQC1]

/-- Renaming rewrites actual bounded native operands, preserving every real parameter. -/
noncomputable def Checked.mapQubits {m n : Nat} (f : Fin m ↪ Fin n) (c : Checked m) : Checked n :=
  .ofNative (NativeCircuit.map f c.lower)

@[simp] theorem Checked.lower_mapQubits {m n : Nat} (f : Fin m ↪ Fin n) (c : Checked m) :
    (c.mapQubits f).lower = NativeCircuit.map f c.lower := by simp only [mapQubits,lower_ofNative]

theorem Checked.mapQubits_matrix_relabel {n : Nat} (e : Equiv.Perm (Fin n)) (c : Checked n) :
    (c.mapQubits e.toEmbedding).matrix =
      Matrix.unitaryTransport (Register.relabel e).symm c.matrix := by
  simp only [matrix,lower_mapQubits,NativeCircuit.matrix_map_relabel]

/-- Arity-correct single-wire parallel repetition at positions 0 through n-1. -/
def nparSource (n : Nat) (g : Gate 1) : Source :=
  (List.range n).foldr (fun q tail => .seq (.app g [q]) tail) .skip

theorem nparSource_wellTyped (n : Nat) (g : Gate 1) : (nparSource n g).WellTyped n := by
  unfold nparSource
  have h (l : List Nat) (hl : ∀ q ∈ l,q < n) :
      (l.foldr (fun q tail => Source.seq (.app g [q]) tail) Source.skip).WellTyped n := by
    induction l with
    | nil => trivial
    | cons q tail ih =>
      exact ⟨⟨rfl,by simpa using hl q (List.mem_cons_self),by simp⟩,
        ih (fun r hr => hl r (List.mem_cons_of_mem q hr))⟩
  exact h _ (fun q hq => List.mem_range.mp hq)

end SQIR.Extraction
