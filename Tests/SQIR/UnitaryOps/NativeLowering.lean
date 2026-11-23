/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeLowering

/-! # Actual native emission across nested structural operations

This fixture combines sequence, parallel composition, a nontrivial wire permutation and fresh
coherent control. Its emitted operands are stated independently of the semantic evaluator.
-/

@[expose] public section
namespace SQIRTests.NativeLowering
open SQIR

noncomputable def nested : UnitaryProgram 3 :=
  .controlled (.rename (Equiv.swap (0 : Fin 2) 1)
    (.seq (.par (.single (0 : Fin 1) (Real.pi / 3) (Real.pi / 5) (-Real.pi / 7))
      (.skip 1)) (.cnot 0 1 (by decide))))

def signature {n : Nat} : NativeGate n → String × List Nat
  | .single q _ _ _ => ("u3", [q.val])
  | .cnot c t _ => ("cx", [c.val, t.val])

/-- Six CU gates and fifteen Toffoli gates are really emitted; there is no opaque control leaf. -/
theorem nested_length : nested.lower.length = 21 := by
  decide +kernel

/-- The input wire permutation and fresh control survive all native lowering stages. -/
theorem nested_operands : List.map signature nested.lower =
    [("u3", [0]), ("u3", [2]), ("cx", [0, 2]), ("u3", [2]),
      ("cx", [0, 2]), ("u3", [2]),
      ("u3", [1]), ("cx", [2, 1]), ("u3", [1]), ("cx", [0, 1]),
      ("u3", [1]), ("cx", [2, 1]), ("u3", [1]), ("cx", [0, 1]),
      ("cx", [0, 2]), ("u3", [2]), ("cx", [0, 2]),
      ("u3", [0]), ("u3", [2]), ("u3", [1]), ("u3", [1])] := by
  decide +kernel

/-- The concrete emitted network has the whole structured program's exact operator. -/
theorem nested_matrix : NativeCircuit.matrix nested.lower = nested.matrix :=
  UnitaryProgram.lower_correct nested

end SQIRTests.NativeLowering
