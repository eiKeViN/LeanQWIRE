/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.SwapRoute.Pipeline

/-! # Total directed decomposition on valid undirected mapping circuits

The actual optional decomposer succeeds whenever every CX/SWAP is an undirected hardware edge.
The first-touch cleanup preserves that hypothesis, including rules which reverse CNOT operands.
Thus no additional search or external success certificate is required by the combined pass.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false
variable {U : Type}

theorem orientCx_isSome_iff {n} (graph : ConnectivityGraph n) (hadamard : U)
    (a b : Fin n) (hab : a ≠ b) :
    (orientCx graph hadamard a b hab).isSome=true ↔ graph.adjacent a b=true := by
  cases ha : graph.edge a b <;> cases hb : graph.edge b a <;>
    simp [orientCx,ConnectivityGraph.adjacent,ha,hb,hab]

theorem decomposeMappingGate_isSome_iff {n} (graph : ConnectivityGraph n) (hadamard : U)
    (g : MapGate U n) :
    (decomposeMappingGate graph hadamard g).isSome=true ↔ undirectedGate graph g=true := by
  cases g with
  | single => simp [decomposeMappingGate,undirectedGate]
  | cx a b hab => exact orientCx_isSome_iff graph hadamard a b hab
  | swap a b hab =>
    cases ha : graph.edge a b <;> cases hb : graph.edge b a <;>
      simp [decomposeMappingGate,orientCx,undirectedGate,ConnectivityGraph.adjacent,ha,hb,hab]

/-- An adjacent typed gate always produces a concrete directed native mapping word. -/
theorem decomposeMappingGate_exists {n} (graph : ConnectivityGraph n) (hadamard : U)
    (g : MapGate U n) (hu : undirectedGate graph g=true) :
    ∃ out,decomposeMappingGate graph hadamard g=some out := by
  have hs := (decomposeMappingGate_isSome_iff graph hadamard g).mpr hu
  cases h : decomposeMappingGate graph hadamard g with
  | none => simp [h] at hs
  | some out => exact ⟨out,rfl⟩

/-- Computed success applies to every circuit satisfying its underlying undirected constraints. -/
theorem decomposeMapping_exists {n} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeMapping graph hadamard input=some out := by
  induction input with
  | nil => exact ⟨[],rfl⟩
  | cons g tail ih =>
    obtain ⟨a,ha⟩ := decomposeMappingGate_exists graph hadamard g (hu g List.mem_cons_self)
    obtain ⟨b,hb⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem g hx))
    exact ⟨a++b,by simp [decomposeMapping,ha,hb]⟩

/-- Success and the exact semantic/directivity contracts are available without a success premise. -/
theorem decomposeMapping_total (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard=qubitUnitary Qubit.H) {n} (graph : ConnectivityGraph n)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeMapping graph hadamard input=some out ∧
      out.matrix eval=input.matrix eval ∧ RespectsDirected graph out := by
  obtain ⟨out,he⟩ := decomposeMapping_exists graph hadamard input hu
  exact ⟨out,he,decomposeMapping_sound eval hadamard hH graph input out he⟩

/-- Geometric success and directed output do not depend on the meaning of unary payloads. -/
theorem decomposeMapping_exists_directed {n} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeMapping graph hadamard input=some out ∧ RespectsDirected graph out := by
  obtain ⟨out,he⟩ := decomposeMapping_exists graph hadamard input hu
  exact ⟨out,he,(decomposeMapping_sound (fun _ => qubitUnitary Qubit.H) hadamard rfl
    graph input out he).2⟩

/-- Every local cancellation replaces gates by existing undirected edges or their reverses. -/
theorem pairCancel_respectsUndirected {n} (graph : ConnectivityGraph n)
    (g h : MapGate U n) (out : MapCircuit U n)
    (hg : undirectedGate graph g=true) (hh : undirectedGate graph h=true)
    (hc : pairCancel g h=some out) : RespectsUndirected graph out := by
  cases g with
  | single => simp [pairCancel] at hc
  | cx a b hab =>
    cases h with
    | single => simp [pairCancel] at hc
    | cx c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      cases hc
      simp [RespectsUndirected]
    | swap c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      cases hc
      have hab' : graph.adjacent a b=true := hg
      have hba : graph.adjacent b a=true := by rw [graph.adjacent_symm];exact hab'
      simp [RespectsUndirected,undirectedGate,hab',hba]
  | swap a b hab =>
    cases h with
    | single => simp [pairCancel] at hc
    | cx c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      cases hc
      have hcd' : graph.adjacent c d=true := hh
      have hdc : graph.adjacent d c=true := by rw [graph.adjacent_symm];exact hcd'
      simp [RespectsUndirected,undirectedGate,hcd',hdc]
    | swap c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      cases hc
      simp [RespectsUndirected]

/-- Cleanup is safe across the whole untouched prefix, not only for adjacent cancellation pairs. -/
theorem cancelHead_respectsUndirected {n} (graph : ConnectivityGraph n)
    (g : MapGate U n) (tail out : MapCircuit U n)
    (hg : undirectedGate graph g=true) (ht : RespectsUndirected graph tail)
    (h : cancelHead g tail=some out) : RespectsUndirected graph out := by
  unfold cancelHead at h
  cases hr : nextTouch g.support tail with
  | none => simp [hr,Option.bind_eq_bind] at h
  | some r =>
    simp only [hr,Option.bind_eq_bind,Option.bind_some] at h
    cases hp : pairCancel g r.gate with
    | none => simp [hp] at h
    | some replacement =>
      simp only [hp,Option.bind_some,Option.pure_def,Option.some.injEq] at h
      subst out
      have hscan := nextTouch_sound g.support tail r hr
      rw [hscan.1] at ht
      obtain ⟨hpre,hcons⟩ := (respectsUndirected_append graph r.before (r.gate::r.after)).mp ht
      have hh := hcons r.gate List.mem_cons_self
      have hpost : RespectsUndirected graph r.after :=
        fun a ha => hcons a (List.mem_cons_of_mem r.gate ha)
      have hrep := pairCancel_respectsUndirected graph g r.gate replacement hg hh hp
      exact (respectsUndirected_append graph _ _).mpr
        ⟨(respectsUndirected_append graph _ _).mpr ⟨hpre,hrep⟩,hpost⟩

 theorem cancelCnotsWithSwapsAux_respectsUndirected {n} (graph : ConnectivityGraph n)
    (fuel : Nat) (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    RespectsUndirected graph (cancelCnotsWithSwapsAux fuel input) := by
  induction fuel generalizing input with
  | zero => exact hu
  | succ fuel ih =>
    cases input with
    | nil => exact hu
    | cons g tail =>
      have hg := hu g List.mem_cons_self
      have ht : RespectsUndirected graph tail := fun a ha => hu a (List.mem_cons_of_mem g ha)
      simp only [cancelCnotsWithSwapsAux]
      cases hr : cancelHead g tail with
      | some out => exact ih out (cancelHead_respectsUndirected graph g tail out hg ht hr)
      | none =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hg
        · exact ih tail ht a ha

 theorem cancelCnotsWithSwaps_respectsUndirected {n} (graph : ConnectivityGraph n)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    RespectsUndirected graph (cancelCnotsWithSwaps input) :=
  cancelCnotsWithSwapsAux_respectsUndirected graph (mappingFuel input) input hu

/-- The actual cleanup-plus-directed-decomposition pipeline never fails on valid undirected input. -/
theorem decomposeSwapsAndCnots_exists {n} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeSwapsAndCnots graph hadamard input=some out :=
  decomposeMapping_exists graph hadamard (cancelCnotsWithSwaps input)
    (cancelCnotsWithSwaps_respectsUndirected graph input hu)

theorem decomposeSwapsAndCnots_exists_directed {n} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeSwapsAndCnots graph hadamard input=some out ∧ RespectsDirected graph out :=
  decomposeMapping_exists_directed graph hadamard (cancelCnotsWithSwaps input)
    (cancelCnotsWithSwaps_respectsUndirected graph input hu)

 theorem decomposeSwapsAndCnots_total (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard=qubitUnitary Qubit.H) {n} (graph : ConnectivityGraph n)
    (input : MapCircuit U n) (hu : RespectsUndirected graph input) :
    ∃ out,decomposeSwapsAndCnots graph hadamard input=some out ∧
      out.matrix eval=input.matrix eval ∧ RespectsDirected graph out := by
  obtain ⟨out,he⟩ := decomposeSwapsAndCnots_exists graph hadamard input hu
  exact ⟨out,he,decomposeSwapsAndCnots_sound eval hadamard hH graph input out he⟩

end VOQC
