/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Statistics
public import VOQC.GateSet.Embedding
public import VOQC.Main.Mapping
public import VOQC.SwapRoute.Totality

/-! # Widening logical Full circuits before placement on a larger machine

The checked cast preserves every literal operand and every named gate. Its matrix is the
original full operator tensored with the untouched physical spectator register.
-/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem cast_add {m : Nat} (c : Full.Circuit m) (k : Nat) :
    cast c (m+k) = some (GateList.mapQubits (Fin.castAddEmb k) c) := by
  rw [cast,← GateList.erase_map_left k c,checkList_erase]

theorem cast_isSome_of_le {m n : Nat} (c : Full.Circuit m) (hmn : m ≤ n) :
    (cast c n).isSome = true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [cast_add]
  rfl

theorem cast_lossless {m n : Nat} (c : Full.Circuit m) {out : Full.Circuit n}
    (h : cast c n = some out) : eraseList out = eraseList c := eraseList_of_checkList h

theorem cast_length {m n : Nat} (c : Full.Circuit m) {out : Full.Circuit n}
    (h : cast c n = some out) : out.length = c.length := by
  have he := congrArg List.length (cast_lossless c h)
  simpa only [eraseList,List.length_map] using he

/-- The actual Full cast has the exact right-spectator tensor semantics. -/
theorem cast_add_matrix {m : Nat} (c : Full.Circuit m) (k : Nat) {out : Full.Circuit (m+k)}
    (h : cast c (m+k) = some out) :
    Full.matrix out = Matrix.unitaryTransport (Register.splitAdd m k)
      (Matrix.unitaryTensor (Full.matrix c) 1) := by
  have ho : GateList.mapQubits (Fin.castAddEmb k) c = out :=
    Option.some.inj ((cast_add c k).symm.trans h)
  rw [← ho]
  exact Full.gateSet.matrix_map_left k c

/-- Left padding genuinely shifts every source operand and preserves the right tensor factor. -/
theorem map_left_padding_matrix {m : Nat} (c : Full.Circuit m) (k : Nat) :
    Full.matrix (GateList.mapQubits (Fin.natAddEmb k) c) =
      Matrix.unitaryTransport (Register.splitAdd k m) (Matrix.unitaryTensor 1 (Full.matrix c)) :=
  Full.gateSet.matrix_map_right k c

/-- Route a smaller logical input on a wider machine through the actual checked cast. -/
noncomputable def routeAndDecomposeWiden {m : Nat} (k : Nat)
    (graph : ConnectivityGraph (m+k)) (c : Full.Circuit m) (lay : Layout (m+k)) :
    Option (MappedCircuit (m+k)) :=
  (cast c (m+k)).bind (fun padded => routeAndDecompose graph padded lay)

theorem routeAndDecomposeWiden_eq {m : Nat} (k : Nat)
    (graph : ConnectivityGraph (m+k)) (c : Full.Circuit m) (lay : Layout (m+k)) :
    routeAndDecomposeWiden k graph c lay =
      routeAndDecompose graph (GateList.mapQubits (Fin.castAddEmb k) c) lay := by
  rw [routeAndDecomposeWiden,cast_add,Option.bind_some]

/-- Emitted physical instructions implement the original logical operator with untouched spectators. -/
theorem routeAndDecomposeWiden_correct {m : Nat} (k : Nat)
    (graph : ConnectivityGraph (m+k)) (c : Full.Circuit m) (lay : Layout (m+k))
    (out : MappedCircuit (m+k)) (h : routeAndDecomposeWiden k graph c lay = some out) :
    Full.matrix out.gates * Layout.matrix lay = Layout.matrix out.layout *
      Matrix.unitaryTransport (Register.splitAdd m k) (Matrix.unitaryTensor (Full.matrix c) 1) ∧
        FullRespects (fun a b => graph.edge a b = true) out.gates := by
  rw [routeAndDecomposeWiden_eq] at h
  have hs := routeAndDecompose_correct graph
    (GateList.mapQubits (Fin.castAddEmb k) c) lay out h
  simpa only [show Full.matrix (GateList.mapQubits (Fin.castAddEmb k) c) =
    Matrix.unitaryTransport (Register.splitAdd m k) (Matrix.unitaryTensor (Full.matrix c) 1) from
      Full.gateSet.matrix_map_left k c] using hs

/-- Every smaller logical input receives an actual physical result on connected wider hardware. -/
theorem routeAndDecomposeWiden_total {m : Nat} (k : Nat)
    (graph : ConnectivityGraph (m+k)) (hgraph : graph.toSimpleGraph.Preconnected)
    (c : Full.Circuit m) (lay : Layout (m+k)) :
    ∃ out : MappedCircuit (m+k), routeAndDecomposeWiden k graph c lay = some out ∧
      Full.matrix out.gates * Layout.matrix lay = Layout.matrix out.layout *
        Matrix.unitaryTransport (Register.splitAdd m k) (Matrix.unitaryTensor (Full.matrix c) 1) ∧
          FullRespects (fun a b => graph.edge a b = true) out.gates := by
  obtain ⟨r,hr⟩ := VOQC.routeAndDecompose_exists graph (Full.Gate.h : Full.Gate 1) hgraph
    (toMapping (GateList.mapQubits (Fin.castAddEmb k) c)) lay
  have ho : routeAndDecomposeWiden k graph c lay = some (emitMapped r) := by
    rw [routeAndDecomposeWiden_eq]
    simp only [routeAndDecompose,hr,Option.map_some]
  exact ⟨emitMapped r,ho,routeAndDecomposeWiden_correct k graph c lay (emitMapped r) ho⟩

end VOQC.Main
