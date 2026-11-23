/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeToffoli
public import SQIR.UnitarySem.Native
public import SQIR.GateDecompositions.RotationXSyntax

/-! # Source-native higher controlled-gate decompositions

The C3X and relative-phase RC3X lists are the optimized source instruction sequences,
rather than expansions of a generic control wrapper. Their phase contracts are exact.
-/

@[expose] public section
namespace SQIR.Decompositions
set_option backward.isDefEq.respectTransparency false

theorem distinct4 {n : Nat} {a b c d : Fin n} (h : [a,b,c,d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simpa [List.nodup_cons, and_assoc] using h

theorem distinct5 {n : Nat} {a b c d e : Fin n} (h : [a,b,c,d,e].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  simpa [List.nodup_cons,and_assoc] using h

/-- The source's thirty-one native H/CNOT/π-eighth instructions for three-control X. -/
def C3XGates {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) : Circuit n := by
  let hs := distinct4 h
  let hab := hs.1
  let hac := hs.2.1
  let had := hs.2.2.1
  let hbc := hs.2.2.2.1
  let hbd := hs.2.2.2.2.1
  let hcd := hs.2.2.2.2.2
  exact [.h d, .phase (1/8) a, .phase (1/8) b, .phase (1/8) c, .phase (1/8) d,
    .cx a b hab, .phase (-(1/8)) b, .cx a b hab, .cx b c hbc, .phase (-(1/8)) c,
    .cx a c hac, .phase (1/8) c, .cx b c hbc, .phase (-(1/8)) c, .cx a c hac,
    .cx c d hcd, .phase (-(1/8)) d, .cx b d hbd, .phase (1/8) d, .cx c d hcd,
    .phase (-(1/8)) d, .cx a d had, .phase (1/8) d, .cx c d hcd, .phase (-(1/8)) d,
    .cx b d hbd, .phase (1/8) d, .cx c d hcd, .phase (-(1/8)) d, .cx a d had, .h d]

noncomputable def C3X {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    NativeCircuit n := (C3XGates a b c d h).toNative

/-- Source's optimized eighteen-instruction relative-phase three-control X. -/
def RC3XGates {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) : Circuit n := by
  let hs := distinct4 h
  let hab := hs.1
  let hac := hs.2.1
  let had := hs.2.2.1
  let hbc := hs.2.2.2.1
  let hbd := hs.2.2.2.2.1
  let hcd := hs.2.2.2.2.2
  exact [.h d, .phase (1/4) d, .cx c d hcd, .phase (-(1/4)) d, .h d,
    .cx a d had, .phase (1/4) d, .cx b d hbd, .phase (-(1/4)) d, .cx a d had,
    .phase (1/4) d, .cx b d hbd, .phase (-(1/4)) d, .h d, .phase (1/4) d,
    .cx c d hcd, .phase (-(1/4)) d, .h d]

noncomputable def RC3X {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    NativeCircuit n := (RC3XGates a b c d h).toNative

/-- Source relative phase measured as a rational coefficient of π on the input basis label. -/
def phase_func (a b c d : Bool) : ℚ :=
  if a && b then if c then if d then 0 else 1 else if d then 3/2 else 1/2 else 0

/-- The source four-wire controlled permutation fixes every spectator position. -/
def c3xPerm {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    Equiv.Perm (Register n) := by
  let hs := distinct4 h
  let hab := hs.1
  let hac := hs.2.1
  let had := hs.2.2.1
  let hbc := hs.2.2.2.1
  let hbd := hs.2.2.2.2.1
  let hcd := hs.2.2.2.2.2
  exact {
    toFun := fun x => Function.update x d (x d ^^ (x a && x b && x c))
    invFun := fun x => Function.update x d (x d ^^ (x a && x b && x c))
    left_inv := by
      intro x
      funext q
      by_cases hq : q = d
      · subst q; simp [had,hbd,hcd]
      · simp [Function.update_apply,hq]
    right_inv := by
      intro x
      funext q
      by_cases hq : q = d
      · subst q; simp [had,hbd,hcd]
      · simp [Function.update_apply,hq] }


/-- Seven controlled rotations and six control-parity CNOTs, exactly as the source. -/
noncomputable def C3SQRTX {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    NativeCircuit n := by
  let hs := distinct4 h
  let hab := hs.1
  let hac := hs.2.1
  let had := hs.2.2.1
  let hbc := hs.2.2.2.1
  let hbd := hs.2.2.2.2.1
  let hcd := hs.2.2.2.2.2
  exact CRTX (Real.pi/8) a d had ++ [.cnot a b hab] ++
    CRTX (-Real.pi/8) b d hbd ++ [.cnot a b hab] ++
    CRTX (Real.pi/8) b d hbd ++ [.cnot b c hbc] ++
    CRTX (-Real.pi/8) c d hcd ++ [.cnot a c hac] ++
    CRTX (Real.pi/8) c d hcd ++ [.cnot b c hbc] ++
    CRTX (-Real.pi/8) c d hcd ++ [.cnot a c hac] ++
    CRTX (Real.pi/8) c d hcd

/-- Source's optimized 105-instruction four-control X, retaining RC3X and its true adjoint. -/
noncomputable def C4X {n : Nat} (a b c d e : Fin n) (h : [a,b,c,d,e].Nodup) :
    NativeCircuit n := by
  let habcd : [a,b,c,d].Nodup := by simp_all [List.nodup_cons]
  let habce : [a,b,c,e].Nodup := by
    have hn := h
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn ⊢
    tauto
  let hde : d ≠ e := by intro he; simp [he] at h
  exact CRTX (Real.pi/2) d e hde ++ RC3X a b c d habcd ++
    CRTX (-Real.pi/2) d e hde ++ (RC3XGates a b c d habcd).dagger.toNative ++
    C3SQRTX a b c e habce

@[simp] theorem C3X_length {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    (C3X a b c d h).length = 31 := by rfl

@[simp] theorem RC3X_length {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    (RC3X a b c d h).length = 18 := by rfl

@[simp] theorem C3SQRTX_length {n : Nat} (a b c d : Fin n) (h : [a,b,c,d].Nodup) :
    (C3SQRTX a b c d h).length = 55 := by rfl

@[simp] theorem C4X_length {n : Nat} (a b c d e : Fin n) (h : [a,b,c,d,e].Nodup) :
    (C4X a b c d e h).length = 105 := by rfl

/-- The specified four-control permutation changes only its selected target. -/
def c4xPerm {n : Nat} (a b c d e : Fin n) (h : [a,b,c,d,e].Nodup) :
    Equiv.Perm (Register n) := by
  let hs := distinct5 h
  let hae := hs.2.2.2.1
  let hbe := hs.2.2.2.2.2.2.1
  let hce := hs.2.2.2.2.2.2.2.2.1
  let hde := hs.2.2.2.2.2.2.2.2.2
  exact {
    toFun := fun x => Function.update x e (x e ^^ (x a && x b && x c && x d))
    invFun := fun x => Function.update x e (x e ^^ (x a && x b && x c && x d))
    left_inv := by
      intro x
      funext q
      by_cases hq : q = e
      · subst q; simp [hae,hbe,hce,hde]
      · simp [Function.update_apply,hq]
    right_inv := by
      intro x
      funext q
      by_cases hq : q = e
      · subst q; simp [hae,hbe,hce,hde]
      · simp [Function.update_apply,hq] }

/-- The optimized word touches exactly its four explicitly listed coordinates. -/
theorem C3X_fresh_iff {n : Nat} (a b c d q : Fin n) (h : [a,b,c,d].Nodup) :
    (C3X a b c d h).Fresh q ↔ q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d := by
  simp only [C3X,C3XGates,Circuit.toNative,List.map_cons,List.map_nil,
    NativeCircuit.fresh_cons,NativeCircuit.fresh_nil,nativeGateOfGate,NativeGate.Fresh,
    NativeGate.support,Finset.mem_singleton,Finset.mem_insert,not_or]
  tauto

theorem RC3X_fresh_iff {n : Nat} (a b c d q : Fin n) (h : [a,b,c,d].Nodup) :
    (RC3X a b c d h).Fresh q ↔ q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d := by
  simp only [RC3X,RC3XGates,Circuit.toNative,List.map_cons,List.map_nil,
    NativeCircuit.fresh_cons,NativeCircuit.fresh_nil,nativeGateOfGate,NativeGate.Fresh,
    NativeGate.support,Finset.mem_singleton,Finset.mem_insert,not_or]
  tauto

end SQIR.Decompositions
