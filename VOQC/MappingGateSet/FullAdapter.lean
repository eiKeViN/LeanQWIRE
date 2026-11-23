/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.FullGateSet.Basic
public import VOQC.SwapRoute.Pipeline
public import VOQC.MappingConstraints.Native

/-! # Full-gate input adapter for the checked mapping pipeline -/

@[expose] public section
namespace VOQC.Full
open SQIR
set_option backward.isDefEq.respectTransparency false

/-- Preserve actual native operands while retaining arbitrary U3 parameters as unary payloads. -/
def nativeToMappingGate {n : Nat} : NativeGate n → MapGate (Gate 1) n
  | .single q theta phi lam => .single (.u3 theta phi lam) q
  | .cnot c t h => .cx c t h

def nativeToMapping {n : Nat} (c : NativeCircuit n) : MapCircuit (Gate 1) n :=
  List.map nativeToMappingGate c

@[simp] theorem nativeToMappingGate_matrix {n : Nat} (g : NativeGate n) :
    (nativeToMappingGate g).matrix singleMatrix = g.matrix := by cases g <;> rfl

@[simp] theorem nativeToMapping_matrix {n : Nat} (c : NativeCircuit n) :
    (nativeToMapping c).matrix singleMatrix = c.matrix := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    simp only [nativeToMapping,List.map_cons,MapCircuit.matrix_cons,NativeCircuit.matrix_cons,
      nativeToMappingGate_matrix]
    rw [← ih]
    rfl

noncomputable def toMapping {n : Nat} (c : Circuit n) : MapCircuit (Gate 1) n :=
  nativeToMapping (lower c)

@[simp] theorem toMapping_matrix {n : Nat} (c : Circuit n) :
    (toMapping c).matrix singleMatrix = matrix c := nativeToMapping_matrix _

/-- Emit actual native instructions from a mapping-stage unary/CX/SWAP instruction. -/
noncomputable def mappingGateToNative {n : Nat} : MapGate (Gate 1) n → NativeCircuit n
  | .single u q => lowerApp u ⟨[q.val],rfl,by simp,by simp⟩
  | .cx a b hab => [.cnot a b hab]
  | .swap a b hab => [.cnot a b hab,.cnot b a hab.symm,.cnot a b hab]

@[simp] theorem mappingGateToNative_matrix {n : Nat} (g : MapGate (Gate 1) n) :
    (mappingGateToNative g).matrix = g.matrix singleMatrix := by
  cases g with
  | single u q =>
    apply Subtype.ext
    simpa [mappingGateToNative,intendedAppMatrix,MapGate.matrix,Extraction.Operands.at]
      using lowerApp_correct u (⟨[q.val],rfl,by simp,by simp⟩ : Operands n 1)
  | cx a b hab => simp [mappingGateToNative,NativeGate.matrix,MapGate.matrix]
  | swap a b hab =>
    simpa only [mappingGateToNative,NativeCircuit.matrix_cons,NativeCircuit.matrix_nil,
      one_mul,NativeGate.matrix,MapGate.matrix,mul_assoc] using
      (MapGate.swap_matrix singleMatrix a b hab).symm

noncomputable def mappingToNative {n : Nat} (c : MapCircuit (Gate 1) n) : NativeCircuit n :=
  c.flatMap mappingGateToNative

@[simp] theorem mappingToNative_matrix {n : Nat} (c : MapCircuit (Gate 1) n) :
    (mappingToNative c).matrix = c.matrix singleMatrix := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    simp only [mappingToNative,List.flatMap_cons,NativeCircuit.matrix_append,
      mappingGateToNative_matrix,MapCircuit.matrix_cons]
    rw [← ih]
    rfl

/-- Emission preserves every directed hardware constraint, including arbitrary unary payloads. -/
theorem mappingGateToNative_respects {n : Nat} (graph : ConnectivityGraph n)
    (g : MapGate (Gate 1) n) (h : directedGate graph g = true) :
    NativeRespects (fun a b => graph.edge a b = true) (mappingGateToNative g) := by
  cases g with
  | single u q =>
    cases u <;> simp [mappingGateToNative,lowerApp,toProgramApp,UnitaryProgram.lower,
      UnitaryProgram.X,UnitaryProgram.H,UnitaryProgram.Y,UnitaryProgram.Z,
      UnitaryProgram.S,UnitaryProgram.T,UnitaryProgram.Rx,UnitaryProgram.Ry,
      UnitaryProgram.Rz,UnitaryProgram.U1,UnitaryProgram.U2,UnitaryProgram.U3,NativeRespects]
  | cx a b hab => simpa [mappingGateToNative,NativeRespects,directedGate] using h
  | swap a b hab => simp [directedGate] at h

theorem mappingToNative_respects {n : Nat} (graph : ConnectivityGraph n)
    (c : MapCircuit (Gate 1) n) (h : RespectsDirected graph c) :
    NativeRespects (fun a b => graph.edge a b = true) (mappingToNative c) := by
  induction c with
  | nil => simp [mappingToNative,NativeRespects]
  | cons g tail ih =>
    have hg := mappingGateToNative_respects graph g (h g (by simp))
    have ht := ih (fun k hk => h k (List.mem_cons_of_mem g hk))
    simpa [mappingToNative,List.flatMap_cons,NativeRespects,or_imp,forall_and]
      using And.intro hg ht

/-- Route the actual lowered Full circuit, with the exact Full Hadamard payload. -/
noncomputable def mapToGraph {n : Nat} (graph : ConnectivityGraph n)
    (c : Circuit n) (lay : Layout n) : Option (Mapped (Gate 1) n) :=
  routeAndDecompose graph .h (toMapping c) lay

theorem mapToGraph_sound {n : Nat} (graph : ConnectivityGraph n) (c : Circuit n)
    (lay : Layout n) (out : Mapped (Gate 1) n) (h : mapToGraph graph c lay = some out) :
    out.gates.matrix singleMatrix * Layout.matrix lay = Layout.matrix out.layout * matrix c ∧
      RespectsDirected graph out.gates := by
  have hs := routeAndDecompose_sound singleMatrix .h rfl graph (toMapping c) lay out h
  simpa only [toMapping_matrix] using hs

/-- Independent Full-payload validation uses exact mathematical equality of real parameters. -/
noncomputable def validateMapping {n : Nat} (a b : MapCircuit (Gate 1) n)
    (inputA inputB : Layout n) : Option (Layout n × Layout n) :=
  checkSwapEquivalence matchGate a b inputA inputB

theorem validateMapping_sound {n : Nat} (a b : MapCircuit (Gate 1) n)
    (inputA inputB finalA finalB : Layout n)
    (h : validateMapping a b inputA inputB = some (finalA,finalB)) :
    (Layout.matrix finalA)⁻¹ * a.matrix singleMatrix * Layout.matrix inputA =
      (Layout.matrix finalB)⁻¹ * b.matrix singleMatrix * Layout.matrix inputB :=
  checkSwapEquivalence_sound singleMatrix matchGate
    (fun _ _ hm => singleMatrix_match hm) a b inputA inputB finalA finalB h

end VOQC.Full
