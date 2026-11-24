/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Reversible
public import VQO.OQASM.Correctness

/-! # Actual OQASM compilation of reusable reversible arithmetic

The OQASM compiler receives the embedded source expression. Its actual emitted
native matrix is proved equal to the existing reversible compiler, rather than
substituting that compiler for the OQASM implementation.
-/

@[expose] public section
namespace VQO.OQASM.Reversible
open SQIR SQIR.Shor

variable {k r : Nat} {sizes : Fin r → Nat}

/-- Compile the embedded expression using the total source-typed OQASM interface. -/
def compile (L : Layout sizes) (c : SQIR.Shor.Reversible.Circuit (width sizes))
    (hc : c.Valid) : Compiled sizes :=
  (typed_ofCircuit L c hc).compile (wellFormed_ofCircuit L c) L

@[simp] theorem compile_eq (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) (hc : c.Valid) :
    Compiler.compile L (ofCircuit L c) = some (compile L c hc) :=
  (typed_ofCircuit L c hc).compile_eq (wellFormed_ofCircuit L c) L

@[simp] theorem compile_layout (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) (hc : c.Valid) :
    (compile L c hc).layoutOut = L := by
  rw [Compiler.compile_layout L _ _ (compile_eq L c hc), neutral_ofCircuit L c]
  rfl

/-- Source execution, the actual OQASM compiler and physical amplitudes commute. -/
theorem compile_sound (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) (hc : c.Valid)
    (x : Register (width sizes)) (phases : Pos sizes → Phase k) :
    (compile L c hc).gates.realize.matrix.val.mulVec (State.denote L (State.ofBits L x phases)) =
      State.denote L (State.ofBits L (c.eval x) phases) := by
  have henv : ModeEnv.WellFormed (fun _ : Fin r => Mode.nor) k sizes := by
    intro reg b h; cases h
  have h := (typed_ofCircuit L c hc).compile_sound (wellFormed_ofCircuit L c)
    (precise_ofCircuit L c) henv (State.ofBits L x phases)
    (State.ofBits_invariant L x phases) L
  change (compile L c hc).gates.realize.matrix.val.mulVec
      (State.denote L (State.ofBits L x phases)) =
    State.denote (compile L c hc).layoutOut
      ((ofCircuit L c).eval (State.ofBits L x phases)) at h
  simpa only [compile_layout, eval_ofCircuit] using h

/-- Actual emitted gates implement the computed classical basis permutation. -/
theorem compile_basis (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) (hc : c.Valid)
    (x : Register (width sizes)) :
    (compile L c hc).gates.realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single (c.eval x) 1 := by
  have h := compile_sound (k := 0) L c hc x (fun _ => 0)
  simpa [State.denote_ofBits] using h

/-- Equality of complete operators, for arbitrary inputs and coherent contexts. -/
theorem compile_matrix (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) (hc : c.Valid) :
    (compile L c hc).gates.realize.matrix = (c.compileSymbolic hc).realize.matrix := by
  apply Subtype.ext
  ext y x
  have h := (compile_basis L c hc x).trans
    (SQIR.Shor.Reversible.Circuit.compileSymbolic_basis c hc x).symm
  simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using congrFun h y

end VQO.OQASM.Reversible
