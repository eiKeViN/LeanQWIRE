/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.Syntax
public import VQO.OQASM.Compiler

/-! # PQASM lowering to actual rational-angle native gates -/

@[expose] public section
namespace VQO.PQASM
open SQIR.Shor

variable {r : Nat} {sizes : Fin r → Nat}

abbrev Compiled {r : Nat} (sizes : Fin r → Nat) := OQASM.Compiled sizes

namespace Compiler

/-- Embedded expressions use the complete OQASM compiler; H emits one native U3.
Sequence passes the actual output placement to its second component. -/
def compile (L : OQASM.Layout sizes) : Expr sizes → Option (Compiled sizes)
  | .oqasm body => OQASM.Compiler.compile L body
  | .h p => some ⟨[SymbolicQPE.hadamard (L p)],L⟩
  | .seq first second =>
    match compile L first with
    | none => none
    | some a =>
      match compile a.layoutOut second with
      | none => none
      | some b => some ⟨a.gates ++ b.gates,b.layoutOut⟩

@[simp] theorem compile_oqasm (L : OQASM.Layout sizes) (body : OQASM.Expr sizes) :
    compile L (.oqasm body) = OQASM.Compiler.compile L body := rfl

@[simp] theorem compile_h (L : OQASM.Layout sizes) (p : Pos sizes) :
    compile L (.h p) = some ⟨[SymbolicQPE.hadamard (L p)],L⟩ := rfl

theorem compile_seq (L : OQASM.Layout sizes) (first second : Expr sizes)
    (a b : Compiled sizes) (ha : compile L first = some a)
    (hb : compile a.layoutOut second = some b) :
    compile L (.seq first second) = some ⟨a.gates ++ b.gates,b.layoutOut⟩ := by
  simp [compile, ha, hb]

/-- Every successful output retains a bijective physical placement. -/
theorem output_bijective (out : Compiled sizes) : Function.Bijective out.layoutOut :=
  out.layoutOut.bijective

@[simp] theorem output_inverse (out : Compiled sizes) (p : Pos sizes) :
    out.layoutOut.symm (out.layoutOut p) = p := out.layoutOut.symm_apply_apply p

end Compiler
end VQO.PQASM
