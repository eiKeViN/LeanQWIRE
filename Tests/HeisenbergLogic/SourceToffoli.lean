/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.SourceToffoli

/-! # Pinned source-order Toffoli regressions

The instruction-list regression retains the source tail order and every inverse-T alias.
The remaining results reuse the exact amplitude bridge and the six certified additive images.
-/

@[expose] public section

namespace HeisenbergLogicTests.SourceToffoli

open SQIR HeisenbergLogic HeisenbergLogic.Applications HeisenbergLogic.Symbolic

/-- In particular, the source T phases and final Hadamard precede its last control CNOTs. -/
theorem source_instruction_order :
    sourceToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) =
      [.h 2, .cx 1 2 (by decide), .z 2, Gate.S 2, Gate.T 2,
       .cx 0 2 (by decide), Gate.T 2, .cx 1 2 (by decide), .z 2, Gate.S 2, Gate.T 2,
       .cx 0 2 (by decide), Gate.T 1, Gate.T 2, .h 2, .cx 0 1 (by decide),
       Gate.T 0, .z 1, Gate.S 1, Gate.T 1, .cx 0 1 (by decide)] := rfl

/-- The bridge preserves exact amplitudes, including any scalar phase. -/
theorem source_matrix_exact :
    (sourceToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).matrix =
      Matrix.unitaryPerm (Register.toffoli (0 : Fin 3) 1 2
        (by decide) (by decide) (by decide)) :=
  sourceToffoli_matrix_perm 0 1 2 (by decide) (by decide) (by decide)

/-- The same source decomposition works with noncontiguous wires and untouched spectators. -/
theorem source_spectator_matrix_exact :
    (sourceToffoli (3 : Fin 7) 1 5 (by decide) (by decide) (by decide)).matrix =
      Matrix.unitaryPerm (Register.toffoli (3 : Fin 7) 1 5
        (by decide) (by decide) (by decide)) :=
  sourceToffoli_matrix_perm 3 1 5 (by decide) (by decide) (by decide)

/-- Every source X/Z generator has its complete exact additive image. -/
theorem all_six_source_images (q : Fin 3) (b : Bool) :
    Triple (sourceToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide))
      (Pauli.at q (if b then .x else .z)).val (toffoliImage q b).denote :=
  sourceToffoli_triple q b

end HeisenbergLogicTests.SourceToffoli
