/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OracleExample.Compilation

/-! Executable source examples are not promoted to universal compiler theorems.
The finite-word reference reuses Lean's `BitVec`; RFC vectors exercise the
32-bit reference while native amplitude checks use separately labelled small
circuits emitted by the actual OQIMP/OQASM pipeline.
-/

namespace VQOTests.OracleExamples
open VQO VQO.OQIMP VQO.OracleExample
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

example : sha256K.length = 64 := by decide
example : sha256Initial.length = 8 := by decide
example : sha256K[0]? = some 1116352408 ∧ sha256K[63]? = some 3329325298 := by decide
example : sha256Initial[0]? = some 3238371032 := by decide

/-- RFC 8439 §2.1.1 quarter-round test vector. -/
example : qrSpec (0x11111111 : Word) 0x01020304 0x9b8d6f43 0x01234567 =
    (0xea2a92f4,0xcb1cf8ce,0x4581472e,0x5881c4bb) := by decide

/-- This is only the finite-word specification; native tests do not claim a
full 512-qubit amplitude simulation. -/
example : (List.finRange 16).map (chachaSpec rfcInput) =
    (List.finRange 16).map rfcAfterRounds := by decide

example : (sinProg 8).functions.length = 1 := by decide
example : (cosProg 8 (natToBits 201)).globals = (sinProg 8).globals := by decide
example : (xN 8).locals.length = 6 := by decide
example : dmcVMap (.l 3,0) = 3 ∧ dmcVMap (.l 4,0) = 4 := by decide
example : varsForDMC 4 3 = (0,0) := by decide
example : varsForDMQ 4 3 = (0,0) := by decide
example : varsForDMQ 4 5 = (16,4) := by decide

end VQOTests.OracleExamples
