/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.ExtrShor.SymbolicQPE
public meta import SQIR.Shor.ExtrShor.SymbolicQPE

/-! # Executable exact-angle QPE generation and edge-case resource checks -/
namespace SQIRTests.ShorSymbolicQPE
open SQIR.Shor

#guard (SymbolicQPE.fourier 0).length == 0
#guard (SymbolicQPE.fourier 1).length == 1
#guard (SymbolicQPE.fourier 2).length == 10
#guard (SymbolicQPE.fourier 3).length == 21
#guard (SymbolicQPE.fourier 4).length == 40
#guard (SymbolicQPE.inverseFourier 4).length == 40

def phasePowers : Fin 3 → SymbolicNative.Circuit 1 :=
  fun q => [.single 0 0 0 ((2/3 : ℚ)*2^(2-q.val))]

/- All numeric parameters remain rational: the target eigenphase is one third. -/
#guard phasePowers 0 == [.single 0 0 0 (8/3)]
#guard phasePowers 1 == [.single 0 0 0 (4/3)]
#guard phasePowers 2 == [.single 0 0 0 (2/3)]
#guard (SymbolicQPE.circuit phasePowers).length == 42
#guard (SymbolicQPE.circuit (m := 0) (n := 1) (fun q => Fin.elim0 q)).length == 0
#guard (SymbolicQPE.circuit (m := 3) (n := 0) (fun _ => [])).length == 24

end SQIRTests.ShorSymbolicQPE
