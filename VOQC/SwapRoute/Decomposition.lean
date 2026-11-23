/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingConstraints.Basic

/-! # Directed CNOT and SWAP decomposition

Reverse CNOTs use the source's exact five-instruction Hadamard conjugation. SWAPs use three
CNOTs when both directions exist, or seven native instructions on a one-direction edge. A missing
edge in both directions is rejected instead of being assumed available.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false
variable {U : Type}

/-- Reverse a CNOT direction coherently, retaining its exact global phase. -/
theorem reverseCx_matrix (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard = qubitUnitary Qubit.H) {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    MapCircuit.matrix eval [.single hadamard a,.single hadamard b,.cx b a hab.symm,
      .single hadamard a,.single hadamard b] = (MapGate.cx a b hab).matrix eval := by
  let Ha := (Gate.h a).matrix
  let Hb := (Gate.h b).matrix
  let C := (Gate.cx a b hab).matrix
  let D := (Gate.cx b a hab.symm).matrix
  have ha : Ha*Ha = 1 := Gate.matrix_mul_self (.h a) rfl
  have hcomm : Commute Ha Hb := Gate.matrix_commute _ _ (by simpa [Gate.support] using hab)
  have hd : Ha*C*Ha = Hb*D*Hb := Gate.hadamard_control_duality a b hab
  have he : Hb*Ha*D*Hb*Ha = C := by
    calc
      _ = (Ha*Hb)*D*Hb*Ha := by rw [hcomm.eq]
      _ = Ha*(Hb*D*Hb)*Ha := by simp only [mul_assoc]
      _ = Ha*(Ha*C*Ha)*Ha := by rw [← hd]
      _ = (Ha*Ha)*C*(Ha*Ha) := by simp only [mul_assoc]
      _ = C := by rw [ha];simp
  simpa only [MapCircuit.matrix_cons,MapCircuit.matrix_nil,one_mul,MapGate.matrix,hH,
    Ha,Hb,C,D,Gate.matrix,mul_assoc] using he

/-- Choose an available directed edge, inserting the four Hadamards only when necessary. -/
def orientCx {n : Nat} (graph : ConnectivityGraph n) (hadamard : U)
    (a b : Fin n) (hab : a ≠ b) : Option (MapCircuit U n) :=
  if graph.edge a b then some [.cx a b hab]
  else if graph.edge b a then
    some [.single hadamard a,.single hadamard b,.cx b a hab.symm,
      .single hadamard a,.single hadamard b]
  else none

theorem orientCx_sound (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard = qubitUnitary Qubit.H) {n : Nat} (graph : ConnectivityGraph n)
    (a b : Fin n) (hab : a ≠ b) (out : MapCircuit U n)
    (h : orientCx graph hadamard a b hab = some out) :
    out.matrix eval = (MapGate.cx a b hab).matrix eval ∧ RespectsDirected graph out := by
  unfold orientCx at h
  split_ifs at h with habEdge hbaEdge
  · cases h
    exact ⟨by simp,by simpa [RespectsDirected,directedGate] using habEdge⟩
  · cases h
    exact ⟨reverseCx_matrix eval hadamard hH a b hab,
      by simpa [RespectsDirected,directedGate] using hbaEdge⟩

/-- Decompose a single mapping gate with the source's orientation-sensitive SWAP strategy. -/
def decomposeMappingGate {n : Nat} (graph : ConnectivityGraph n) (hadamard : U) :
    MapGate U n → Option (MapCircuit U n)
  | g@(.single _ _) => some [g]
  | .cx a b hab => orientCx graph hadamard a b hab
  | .swap a b hab =>
      if graph.edge a b then do
        let x ← orientCx graph hadamard a b hab
        let y ← orientCx graph hadamard b a hab.symm
        pure (x++y++x)
      else if graph.edge b a then do
        let x ← orientCx graph hadamard b a hab.symm
        let y ← orientCx graph hadamard a b hab
        pure (x++y++x)
      else none

private theorem tripleCx_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (a b : Fin n) (hab : a ≠ b) (x y : MapCircuit U n)
    (hx : x.matrix eval = (MapGate.cx a b hab).matrix eval)
    (hy : y.matrix eval = (MapGate.cx b a hab.symm).matrix eval) :
    (x++y++x).matrix eval = (MapGate.swap a b hab).matrix eval := by
  simp only [MapCircuit.matrix_append,hx,hy]
  simpa only [mul_assoc] using (MapGate.swap_matrix eval a b hab).symm

theorem decomposeMappingGate_sound (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard = qubitUnitary Qubit.H) {n : Nat} (graph : ConnectivityGraph n)
    (g : MapGate U n) (out : MapCircuit U n)
    (h : decomposeMappingGate graph hadamard g = some out) :
    out.matrix eval = g.matrix eval ∧ RespectsDirected graph out := by
  cases g with
  | single u q =>
    simp only [decomposeMappingGate,Option.some.injEq] at h
    cases h
    exact ⟨by simp,by simp [RespectsDirected,directedGate]⟩
  | cx a b hab => exact orientCx_sound eval hadamard hH graph a b hab out h
  | swap a b hab =>
    simp only [decomposeMappingGate] at h
    split_ifs at h with habEdge hbaEdge
    all_goals cases hx : orientCx graph hadamard a b hab <;>
      simp only [hx,Option.bind_none,Option.bind_eq_bind,Option.bind_some] at h
    all_goals cases hy : orientCx graph hadamard b a hab.symm <;>
      try simp only [hy,Option.bind_none,Option.bind_some,Option.pure_def,Option.some.injEq] at h
    all_goals cases h
    all_goals have hxs := orientCx_sound eval hadamard hH graph _ _ _ _ hx
    all_goals have hys := orientCx_sound eval hadamard hH graph _ _ _ _ hy
    all_goals constructor
    all_goals first
      | exact tripleCx_sound eval a b hab _ _ hxs.1 hys.1
      | simpa only [MapGate.matrix,Equiv.swap_comm] using tripleCx_sound eval b a hab.symm _ _ hys.1 hxs.1
      | exact (respectsDirected_append _ _ _).mpr ⟨(respectsDirected_append _ _ _).mpr ⟨hxs.2,hys.2⟩,hxs.2⟩
      | exact (respectsDirected_append _ _ _).mpr ⟨(respectsDirected_append _ _ _).mpr ⟨hys.2,hxs.2⟩,hys.2⟩

/-- Convert every SWAP and every reversed CNOT, without changing the final layout. -/
def decomposeMapping {n : Nat} (graph : ConnectivityGraph n) (hadamard : U) :
    MapCircuit U n → Option (MapCircuit U n)
  | [] => some []
  | g::tail => do
      let a ← decomposeMappingGate graph hadamard g
      let b ← decomposeMapping graph hadamard tail
      pure (a++b)

theorem decomposeMapping_sound (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard = qubitUnitary Qubit.H) {n : Nat} (graph : ConnectivityGraph n)
    (input out : MapCircuit U n) (h : decomposeMapping graph hadamard input = some out) :
    out.matrix eval = input.matrix eval ∧ RespectsDirected graph out := by
  induction input generalizing out with
  | nil => simp only [decomposeMapping,Option.some.injEq] at h;cases h;exact ⟨rfl,by simp [RespectsDirected]⟩
  | cons g tail ih =>
    simp only [decomposeMapping] at h
    cases ha : decomposeMappingGate graph hadamard g with
    | none => simp [ha] at h
    | some a =>
      simp only [ha,Option.bind_eq_bind,Option.bind_some] at h
      cases hb : decomposeMapping graph hadamard tail with
      | none => simp [hb] at h
      | some b =>
        simp only [hb,Option.bind_some,Option.pure_def,Option.some.injEq] at h
        subst out
        have hga := decomposeMappingGate_sound eval hadamard hH graph g a ha
        have htb := ih b hb
        exact ⟨by simp only [MapCircuit.matrix_append,MapCircuit.matrix_cons,hga.1,htb.1],
          (respectsDirected_append _ _ _).mpr ⟨hga.2,htb.2⟩⟩

end VOQC
