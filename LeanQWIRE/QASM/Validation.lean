/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.QASM.Export
public import Mathlib.Data.List.Range

/-! # Wire-layout validation for the static OpenQASM exporter -/

@[expose] public section

namespace LeanQWIRE.QASM

/-- Physical indices in tensor order. -/
def portList : (w : Wire) → Ports w → List Nat
  | .unit, _ => []
  | .bit, i => [i]
  | .qubit, i => [i]
  | .tensor a b, p => portList a p.1 ++ portList b p.2

/-- Structural routing is a permutation of physical wires, in both directions. -/
theorem route_portList {a b : Wire} (e : WireIso a b) :
    (∀ p, List.Perm (portList b (route e p)) (portList a p)) ∧
      (∀ q, List.Perm (portList a (route.routeInverse e q)) (portList b q)) := by
  induction e with
  | id w => exact ⟨fun _ => .refl _, fun _ => .refl _⟩
  | symm e ih => exact ⟨ih.2, ih.1⟩
  | trans e f ihe ihf =>
    exact ⟨fun p => (ihf.1 _).trans (ihe.1 p), fun q => (ihe.2 _).trans (ihf.2 q)⟩
  | tensor e f ihe ihf =>
    exact ⟨fun p => (ihe.1 p.1).append (ihf.1 p.2),
      fun q => (ihe.2 q.1).append (ihf.2 q.2)⟩
  | swap a b => exact ⟨fun p => List.perm_append_comm, fun q => List.perm_append_comm⟩
  | assoc a b c =>
    constructor <;> intro p <;> simp only [route, route.routeInverse, portList, List.append_assoc] <;> exact .refl _
  | unitLeft a =>
    constructor <;> intro p <;> simp only [route, route.routeInverse, portList, List.nil_append] <;> exact .refl _
  | unitRight a =>
    constructor <;> intro p <;> simp only [route, route.routeInverse, portList, List.append_nil] <;> exact .refl _

/-- Emitting static instructions never allocates, duplicates, or loses a wire. -/
theorem Static.emit_portList {a b : Wire} (c : Static a b) (p : Ports a) :
    List.Perm (portList b (c.emit p).2) (portList a p) := by
  induction c with
  | id => exact .refl _
  | single => exact .refl _
  | cnot => exact .refl _
  | toffoli => exact .refl _
  | relabel e _ => exact (route_portList e).1 p
  | seq c d ihc ihd => exact (ihd _).trans (ihc p)
  | par c d ihc ihd => exact (ihc p.1).append (ihd p.2)

/-- A layout uses each allocated wire at most once, and every identifier is in range. -/
def Layout (n : Nat) {w : Wire} (p : Ports w) : Prop :=
  (portList w p).Nodup ∧ ∀ i ∈ portList w p, i < n

/-- A layout invariant transfers along permutations. -/
theorem layout_of_perm {n : Nat} {a b : Wire} {p : Ports a} {q : Ports b}
    (h : List.Perm (portList b q) (portList a p)) (hp : Layout n p) : Layout n q := by
  exact ⟨h.nodup_iff.mpr hp.1, fun i hi => hp.2 i (h.mem_iff.mp hi)⟩

/-- Flat instructions have bounded indices, and CNOT uses different control and target wires. -/
def Instruction.Valid (n : Nat) : Instruction → Prop
  | .single _ i => i < n
  | .cnot i j => i < n ∧ j < n ∧ i ≠ j
  | .ccx i j k => i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- Tensor layouts can be split without weakening their index bound. -/
theorem layout_left {n : Nat} {a b : Wire} {p : Ports a} {q : Ports b}
    (h : Layout n (w := .tensor a b) (p, q)) : Layout n p := by
  exact ⟨(List.nodup_append.mp h.1).1, fun i hi => h.2 i (List.mem_append_left _ hi)⟩

theorem layout_right {n : Nat} {a b : Wire} {p : Ports a} {q : Ports b}
    (h : Layout n (w := .tensor a b) (p, q)) : Layout n q := by
  exact ⟨(List.nodup_append.mp h.1).2.1, fun i hi => h.2 i (List.mem_append_right _ hi)⟩

/-- Every emitted instruction respects the register bounds and CNOT's distinct-wire condition. -/
theorem Static.emit_valid {a b : Wire} (c : Static a b) {n : Nat} (p : Ports a)
    (hp : Layout n p) : ∀ g ∈ (c.emit p).1, g.Valid n := by
  induction c with
  | id => simp [Static.emit]
  | single g =>
    simpa [Static.emit, Instruction.Valid] using hp.2 p (by simp [portList])
  | cnot =>
    rcases p with ⟨i, j⟩
    have hi : i < n := hp.2 i (by simp [portList])
    have hj : j < n := hp.2 j (by simp [portList])
    have hij : i ≠ j := by simpa [portList] using hp.1
    simpa [Static.emit, Instruction.Valid] using And.intro hi (And.intro hj hij)
  | toffoli =>
    rcases p with ⟨⟨i, j⟩, k⟩
    have hi : i < n := hp.2 i (by simp [portList])
    have hj : j < n := hp.2 j (by simp [portList])
    have hk : k < n := hp.2 k (by simp [portList])
    have distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k := by simpa [portList, and_assoc] using hp.1
    simpa [Static.emit, Instruction.Valid] using
      And.intro hi (And.intro hj (And.intro hk distinct))
  | relabel => simp [Static.emit]
  | seq c d ihc ihd =>
    have hq : Layout n (c.emit p).2 := layout_of_perm (c.emit_portList p) hp
    intro g hg
    simp only [Static.emit, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ihc p hp g hg
    · exact ihd _ hq g hg
  | par c d ihc ihd =>
    intro g hg
    simp only [Static.emit, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ihc p.1 (layout_left hp) g hg
    · exact ihd p.2 (layout_right hp) g hg

/-- The number of physical wires in an interface. -/
def width : Wire → Nat
  | .unit => 0
  | .bit => 1
  | .qubit => 1
  | .tensor a b => width a + width b

@[simp]
theorem allocate_end (w : Wire) (start : Nat) :
    (allocate w start).2 = start + width w := by
  induction w generalizing start with
  | unit => simp [allocate, width]
  | bit => rfl
  | qubit => rfl
  | tensor a b iha ihb => simp [allocate, width, iha, ihb, Nat.add_assoc]

/-- Allocation enumerates a consecutive range, in the same order as the interface. -/
theorem allocate_portList (w : Wire) (start : Nat) :
    portList w (allocate w start).1 = List.range' start (width w) := by
  induction w generalizing start with
  | unit => simp [portList, width]
  | bit => simp [allocate, portList, width, List.range'_succ]
  | qubit => simp [allocate, portList, width, List.range'_succ]
  | tensor a b iha ihb =>
    simp only [allocate, portList, width, iha, ihb, allocate_end]
    symm
    apply List.range'_eq_append_iff.mpr
    exact ⟨width a, Nat.le_add_right _ _, rfl, by simp⟩

/-- Initial allocation always gives a bounded, nonduplicating layout. -/
theorem allocate_layout (w : Wire) : Layout (allocate w 0).2 (allocate w 0).1 := by
  constructor
  · rw [allocate_portList]
    exact List.nodup_range'
  · intro i hi
    rw [allocate_portList] at hi
    have h := List.mem_range'_1.mp hi
    simpa using h.2

/-- Every instruction emitted from the public zero-based allocation is well formed. -/
theorem emitted_instructions_valid {a b : Wire} (c : Static a b) :
    ∀ g ∈ (c.emit (allocate a 0).1).1, g.Valid (allocate a 0).2 :=
  c.emit_valid _ (allocate_layout a)

/-- The exported logical outputs retain exactly the allocated physical wires. -/
theorem exported_output_layout {a b : Wire} (c : Static a b) :
    Layout (toOpenQASM c).qubits (toOpenQASM c).outputPorts :=
  layout_of_perm (c.emit_portList _) (allocate_layout a)

end LeanQWIRE.QASM
