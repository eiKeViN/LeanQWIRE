/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Contexts.Gates.Control
public import QWIRE.Denotation.Soundness

/-! # The recursive QFT gate network

The first wire is the most significant input bit. The network applies H to that wire, then
controlled phases π/2, π/4, … with the remaining wires, and recurses on the tail. Final structural
reversal makes the output order explicit. This module establishes typing, absence of assertions,
and channel physicality of the actual network; no Fourier-matrix correspondence is claimed here.
-/

@[expose] public section

namespace QWIRE.Examples

/-- A right-associated register, including the empty register. -/
def qftWire : Nat → Wire
  | 0 => .unit
  | n + 1 => .tensor .qubit (qftWire n)

theorem qftWire_quantum : (n : Nat) → (qftWire n).IsQuantum
  | 0 => trivial
  | n + 1 => ⟨trivial, qftWire_quantum n⟩

/-- Swap the first two wires while preserving the untouched tail. -/
def swapHeads (n : Nat) : WireIso (.tensor .qubit (qftWire (n + 1)))
    (.tensor .qubit (qftWire (n + 1))) :=
  (WireIso.symm (.assoc .qubit .qubit (qftWire n))).trans
    ((WireIso.tensor (.swap .qubit .qubit) (.id (qftWire n))).trans
      (.assoc .qubit .qubit (qftWire n)))

/-- Controlled-phase cascade between the head and all tail wires. Offset zero starts at π/2.
The control/target orientation is immaterial for this diagonal two-qubit phase gate. -/
noncomputable def phaseCascade : (n offset : Nat) →
    Circuit (.tensor .qubit (qftWire n)) (.tensor .qubit (qftWire n))
  | 0, _ => .id _
  | n + 1, offset =>
    (Circuit.relabel (.symm (.assoc .qubit .qubit (qftWire n)))).seq
      (((Gates.controlledCircuit (w := .qubit) trivial
          (Gates.phase (Real.pi / (2 : ℝ) ^ (offset + 1)))).par (.id (qftWire n))).seq
        ((Circuit.relabel (.assoc .qubit .qubit (qftWire n))).seq
          ((Circuit.relabel (swapHeads n)).seq
            (((Circuit.id .qubit).par (phaseCascade n (offset + 1))).seq
              (.relabel (swapHeads n))))))

/-- Move a trailing wire into the right-associated register shape. -/
def snocIso : (n : Nat) → WireIso (.tensor (qftWire n) .qubit) (qftWire (n + 1))
  | 0 => (WireIso.unitLeft .qubit).trans (.symm (.unitRight .qubit))
  | n + 1 => (WireIso.assoc .qubit (qftWire n) .qubit).trans
      (.tensor (.id .qubit) (snocIso n))

/-- Reversal uses only structural wiring and retains each quantum wire exactly once. -/
def reverseIso : (n : Nat) → WireIso (qftWire n) (qftWire n)
  | 0 => .id .unit
  | n + 1 => (WireIso.tensor (.id .qubit) (reverseIso n)).trans
      ((WireIso.swap .qubit (qftWire n)).trans (snocIso n))

/-- The recursive QFT network before output reversal. -/
noncomputable def qftCore : (n : Nat) → Circuit (qftWire n) (qftWire n)
  | 0 => .id .unit
  | n + 1 => ((Gates.circuit Gates.H).par (.id (qftWire n))).seq
      ((phaseCascade n 0).seq ((Circuit.id .qubit).par (qftCore n)))

/-- The QFT gate network with explicit final wire reversal. -/
noncomputable def qft (n : Nat) : Circuit (qftWire n) (qftWire n) :=
  (qftCore n).seq (.relabel (reverseIso n))

theorem phaseCascade_assertionFree (n offset : Nat) : (phaseCascade n offset).AssertionFree := by
  induction n generalizing offset with
  | zero => trivial
  | succ n ih =>
    simpa [phaseCascade, Gates.controlledCircuit, Circuit.AssertionFree, Gate.AssertionFree] using
      ih (offset + 1)

theorem qftCore_assertionFree (n : Nat) : (qftCore n).AssertionFree := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simpa [qftCore, Gates.circuit, Circuit.AssertionFree, Gate.AssertionFree,
      phaseCascade_assertionFree] using ih

theorem qft_assertionFree (n : Nat) : (qft n).AssertionFree :=
  ⟨qftCore_assertionFree n, trivial⟩

/-- The network defines a completely positive map on all input states. -/
theorem qft_completelyPositive (n : Nat) (mode : Mode) :
    ((qft n).denote mode).IsCompletelyPositive :=
  Circuit.denote_isCompletelyPositive _ _

/-- Its safe semantics preserves trace; asserted semantics agrees because no assertions occur. -/
theorem qft_tracePreserving (n : Nat) :
    ((qft n).denote .safe).IsTracePreserving :=
  Circuit.denote_safe_isTracePreserving _

/-! ## Historical correspondence boundary

This reconstructs the conventional controlled-phase cascade with explicit output reversal.
The pinned Coq prototype gives identity for the first two `rotations` cases, so its two- and
three-qubit networks omit controlled phases. No equality to that historical network, or to the
discrete Fourier matrix, is asserted here.
-/

end QWIRE.Examples
