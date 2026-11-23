/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.NineQubitCode.Basic

/-! # Native source words and generalized Shor-code syndrome regressions -/

namespace SQIRTests.NineQubitCode
open SQIR SQIR.Examples.NineQubitCode

example : encode.lower.length = 11 := by rfl
example : decode.lower.length = 71 := by rfl
example : (circuit noError).lower.length = 82 := by rfl

/-- One error in every block is supported, beyond merely correcting one physical X. -/
def threeX : Error := ⟨0, [], fun _ => some 0⟩
example : outputBasis threeX false = ![false,true,true,false,true,true,false,true,true] := by decide
example : (circuit threeX).matrix.val.mulVec (ket (inputBasis true)) =
    ket ![true,true,true,false,true,true,false,true,true] := by
  simpa only [show outputBasis threeX true = ![true,true,true,false,true,true,false,true,true] by decide]
    using correct_basis threeX true

/-- Phase words may use distinct offsets and contain arbitrary repeated pairs. -/
def manyPhases : Error := ⟨1, [0,2,1,1,0], fun j => if j = 2 then some 1 else none⟩
example : phaseParity manyPhases.phases = true := by decide
example : outputBasis manyPhases false = ![false,false,false,true,false,false,false,true,false] := by decide
example : (circuit manyPhases).matrix.val.mulVec
    (ket (inputBasis false) + Complex.I • ket (inputBasis true)) =
      ket (outputBasis manyPhases false) + Complex.I • ket (outputBasis manyPhases true) := by
  simpa using correct manyPhases 1 Complex.I

/-- Two same-block Zs cancel on the encoding, even if their physical coordinates differ. -/
example : outputBasis (phaseBitError 0 [0,2] (fun _ => none)) true = inputBasis true := by decide

end SQIRTests.NineQubitCode
