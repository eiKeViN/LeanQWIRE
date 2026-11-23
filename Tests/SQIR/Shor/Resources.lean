/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Resources

/-! # Count actual synthesized instructions, including nontrivial control expansion -/
namespace SQIRTests.ShorResources
open SQIR

example : ((nativeToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).toNative).singleCount = 9 :=
  rfl
example : ((nativeToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).toNative).cnotCount = 6 :=
  rfl

example : (nativeCU (0 : Fin 2) 1 (by decide) (Real.pi/3) (Real.pi/7) (Real.pi/11)).singleCount = 4 := rfl
example : (nativeCU (0 : Fin 2) 1 (by decide) (Real.pi/3) (Real.pi/7) (Real.pi/11)).cnotCount = 2 := rfl

/-- A controlled native Toffoli is counted after its actual six/fifteen expansion. -/
example : (NativeCircuit.control
    (nativeToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).toNative).length = 144 := by
  rw [NativeCircuit.length_control]
  rfl

example : (Examples.QFT.inverse 4).lower.length = 40 := by decide

end SQIRTests.ShorResources
