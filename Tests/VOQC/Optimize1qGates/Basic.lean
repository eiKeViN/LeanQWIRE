/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Optimize1qGates.Basic

/-! # Genuine general-U3 merging across independent instructions and CNOT barriers -/

@[expose] public section
namespace VOQCTests.Optimize1qGates
open SQIR VOQC

noncomputable def interleaved (a b c d e f : ℝ) : NativeCircuit 5 :=
  [.single 4 a b c,.single 1 0 0 Real.pi,.cnot 0 2 (by decide),.single 4 d e f]

/-- The actual source search crosses both an independent U3 and an independent CNOT. -/
theorem merges_across_disjoint_gates (a b c d e f : ℝ) :
    (optimizeNative1qFuel 4 (interleaved a b c d e f)).length = 3 := by rfl

def touchingBarrier (a b c d e f : ℝ) : NativeCircuit 5 :=
  [.single 4 a b c,.cnot 4 2 (by decide),.single 4 d e f]

/-- A CNOT using the selected wire blocks the merge rather than permitting an unsafe rewrite. -/
theorem preserves_touching_barrier (a b c d e f : ℝ) :
    (optimizeNative1qFuel 3 (touchingBarrier a b c d e f)).length = 3 := by rfl

/-- The merged output has the full input channel on every matrix, including coherent states. -/
theorem coherent_channel (a b c d e f : ℝ) :
    (NativeCircuit.toProgram (optimizeNative1qFuel 4 (interleaved a b c d e f))).channel =
      (NativeCircuit.toProgram (interleaved a b c d e f)).channel :=
  (optimizeNative1qFuel_correct 4 _).channel_eq

theorem keeps_directed_CNOT_trace (a b c d e f : ℝ) :
    nativeCnotEdges (optimizeNative1qFuel 4 (interleaved a b c d e f)) = [(0,2)] := by
  rw [optimizeNative1qFuel_edges]
  rfl

theorem full_IBM_optimizer_sound (c : IBM.Circuit 5) :
    NativePhaseEquivalent (IBM.lower (IBM.optimize1q c)) (IBM.lower c) :=
  IBM.optimize1q_phaseEquivalent c

end VOQCTests.Optimize1qGates
