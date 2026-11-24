/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.Domain
public import VQO.OQASM.Hadamard

/-! # Closed PQASM source-to-native semantic bridge

The implementation is the ordinary executable native lowerer, while the target
is the independently defined product interpretation of the source evaluator.
Every spectator and local scalar phase occurs in the exact vector equality.
-/

@[expose] public section
namespace VQO.PQASM
open SQIR SQIR.Shor

variable {k r : Nat} {sizes : Fin r → Nat}

namespace Ready

/-- Exact native lowering follows from local source-state shapes and precision.
No premise supplies correctness of a compiled body or an intermediate circuit. -/
theorem compile_correct {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : OQASM.Layout sizes) (out : Compiled sizes)
    (compiled : Compiler.compile L e = some out) :
    out.gates.realize.matrix.val.mulVec (OQASM.State.denote L s) =
      OQASM.State.denote out.layoutOut (e.eval s) := by
  induction ready generalizing L out with
  | oqasm ready => exact ready.compile_correct L out compiled
  | h precision normal =>
    cases Option.some.inj compiled
    obtain ⟨bit,phase,hp⟩ := normal
    exact OQASM.compile_hadamard_correct L _ _ bit phase hp precision
  | h_image precision image =>
    cases Option.some.inj compiled
    obtain ⟨bit,phase,hp⟩ := image
    exact OQASM.compile_hadamard_image_correct L _ _ bit phase hp precision
  | @seq a b s first second iha ihb =>
    obtain ⟨ca,ha⟩ := first.compile_exists L
    obtain ⟨cb,hb⟩ := second.compile_exists ca.layoutOut
    rw [Compiler.compile_seq L a b ca cb ha hb, Option.some.injEq] at compiled
    subst out
    rw [SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
      Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, iha L ca ha,
      ihb ca.layoutOut cb hb]
    rfl

/-- The genuine native adjoint recovers the input exactly on every certified
forward execution. This does not assume that arbitrary Phi values admit the
source's phase-discarding symbolic inverse. -/
theorem compile_dagger_correct {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : OQASM.Layout sizes) (out : Compiled sizes)
    (compiled : Compiler.compile L e = some out) :
    out.gates.dagger.realize.matrix.val.mulVec
      (OQASM.State.denote out.layoutOut (e.eval s)) = OQASM.State.denote L s := by
  rw [← ready.compile_correct L out compiled, SymbolicNative.Circuit.dagger_matrix,
    Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel,
    Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]

/-- Soundness of the actual total executable interface. -/
theorem compile_sound {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : OQASM.Layout sizes) :
    (ready.compile L).gates.realize.matrix.val.mulVec (OQASM.State.denote L s) =
      OQASM.State.denote (ready.compile L).layoutOut (e.eval s) :=
  ready.compile_correct L _ (ready.compile_eq L)

end Ready

namespace Domain

/-- Successful execution of the finite domain checker proves exact native semantics. -/
theorem compile_correct {e : Expr sizes} {s : State k sizes} (checked : check e s = true)
    (L : OQASM.Layout sizes) (out : Compiled sizes)
    (compiled : Compiler.compile L e = some out) :
    out.gates.realize.matrix.val.mulVec (OQASM.State.denote L s) =
      OQASM.State.denote out.layoutOut (e.eval s) :=
  (check_sound checked).compile_correct L out compiled

/-- Finite checking also proves that the lowerer returns an actual circuit. -/
theorem compile_exists {e : Expr sizes} {s : State k sizes} (checked : check e s = true)
    (L : OQASM.Layout sizes) : ∃ out, Compiler.compile L e = some out :=
  (check_sound checked).compile_exists L

end Domain
end VQO.PQASM
