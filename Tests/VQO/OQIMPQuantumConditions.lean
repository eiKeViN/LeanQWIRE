/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OQIMP.VerifiedQuantumConditions

/-! Quantum source conditions: arbitrary dirty flags, clean restored carry,
actual checked lowering, both words and an unused spectator register. -/

namespace Tests.VQO.OQIMPQuantumConditions
open _root_.VQO VQO.OQIMP VQO.OQIMP.QuantumConditions VQO.OQIMP.ClassicalCorrespondence
open SQIR SQIR.Shor

private def sizes : Fin 4 → Nat := fun _ => 2
private def layout := OQASM.Layout.canonical sizes
private def fallback : OQASM.Pos sizes := ⟨0,⟨0,by decide⟩⟩
private def wire := wireOf layout fallback
private def vmap : (QVar × Nat) → Nat := fun p => match p.1 with
  | .g n => n
  | .l n => n
private def x : QVar × Nat := (.g 0,0)
private def y : QVar × Nat := (.g 1,0)
private def ltRaw := cltCircuitTwo 2 .qfta .nat vmap x y 2 0
private def eqRaw := ceqCircuitTwo 2 .classic .nat vmap x y 2 0

private theorem validYX : CLArith.ComparatorValid
    (sourceLayout wire 2 1 0 (2,1)) (wire (2,0)) := by decide
private theorem validXY : CLArith.ComparatorValid
    (sourceLayout wire 2 0 1 (2,1)) (wire (2,0)) := by decide

private def ltChecked : RZArith.Raw.Checked sizes (fun _ => .nor) ltRaw :=
  (ltRaw.check sizes (fun _ => .nor)).get (by decide)
private def eqChecked : RZArith.Raw.Checked sizes (fun _ => .nor) eqRaw :=
  (eqRaw.check sizes (fun _ => .nor)).get (by decide)

private def readX (s : Register (OQASM.width sizes)) :=
  CLArith.read (fun i : Fin 2 => wire (0,i.val)) s
private def readY (s : Register (OQASM.width sizes)) :=
  CLArith.read (fun i : Fin 2 => wire (1,i.val)) s

example (s : Register (OQASM.width sizes)) (hc : s (wire (2,1)) = false) :
    (mapCircuit wire ltRaw).eval s = Function.update s (wire (2,0))
      (s (wire (2,0)) ^^ decide (readX s < readY s)) :=
  cltCircuitTwo_mapped_eval wire 2 .qfta .nat vmap x y 2 0 (by decide) validYX s hc

example (s : Register (OQASM.width sizes)) (hc : s (wire (2,1)) = false) :
    (mapCircuit wire eqRaw).eval s = Function.update s (wire (2,0))
      (s (wire (2,0)) ^^ decide (readX s = readY s)) :=
  ceqCircuitTwo_mapped_eval wire 2 .classic .nat vmap x y 2 0 (by decide) validYX validXY s hc

-- The entire spectator register survives, rather than merely its interpreted number.
example (s : Register (OQASM.width sizes)) (hc : s (wire (2,1)) = false) (i : Fin 2) :
    (mapCircuit wire ltRaw).eval s (wire (3,i.val)) = s (wire (3,i.val)) := by
  apply cltCircuitTwo_mapped_frame wire 2 .qfta .nat vmap x y 2 0 (by decide) validYX s hc
  fin_cases i <;> decide
example (s : Register (OQASM.width sizes)) (hc : s (wire (2,1)) = false) :
    (mapCircuit wire eqRaw).eval s (wire (2,1)) = false := by
  exact (ceqCircuitTwo_mapped_frame wire 2 .classic .nat vmap x y 2 0 (by decide)
    validYX validXY s hc (wire (2,1)) (by decide)).trans hc

-- Actual native gates retain arbitrary per-coordinate phases, with no precision assumption.
example {k : Nat} (s : Register (OQASM.width sizes)) (hc : s (wire (2,1)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (ltChecked.compile layout).gates.realize.matrix.val.mulVec
      (OQASM.State.denote layout (OQASM.State.ofBits layout s phases)) =
      OQASM.State.denote layout (OQASM.State.ofBits layout
        (Function.update s (wire (2,0)) (s (wire (2,0)) ^^ decide (readX s < readY s))) phases) :=
  cltCircuitTwo_native layout fallback 2 .qfta .nat vmap x y 2 0 (by decide)
    ltChecked validYX s hc phases
example {k : Nat} (s : Register (OQASM.width sizes)) (hc : s (wire (2,1)) = false)
    (phases : OQASM.Pos sizes → OQASM.Phase k) :
    (eqChecked.compile layout).gates.realize.matrix.val.mulVec
      (OQASM.State.denote layout (OQASM.State.ofBits layout s phases)) =
      OQASM.State.denote layout (OQASM.State.ofBits layout
        (Function.update s (wire (2,0)) (s (wire (2,0)) ^^ decide (readX s = readY s))) phases) :=
  ceqCircuitTwo_native layout fallback 2 .classic .nat vmap x y 2 0 (by decide)
    eqChecked validYX validXY s hc phases

end Tests.VQO.OQIMPQuantumConditions
