/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Raw
public import VQO.RZArith.RawCorrectness
public import VQO.OQASM.TypeCheck
public import VQO.OQASM.Correctness

/-! # Certificates for literal source recipes

Bounds elaboration and mode inference are independent executable checks. Their
accepted result carries exactly the hypotheses of the existing OQASM compiler
theorem. No arithmetic specification is inferred from compilation acceptance.
-/

@[expose] public section
namespace VQO.RZArith.Raw

structure Checked {r : Nat} (sizes : Fin r → Nat) (env : OQASM.ModeEnv r) (raw : Expr) where
  expr : OQASM.Expr sizes
  final : OQASM.ModeEnv r
  elaborated : raw.elaborate sizes = some expr
  typed : OQASM.Typed sizes env expr final
  wellFormed : expr.WellFormed

namespace Expr

/-- Reject invalid source bounds, modes, coherent controls and register widths. -/
def check {r : Nat} (sizes : Fin r → Nat) (env : OQASM.ModeEnv r) (raw : Expr) :
    Option (Checked sizes env raw) :=
  match he : raw.elaborate sizes with
  | none => none
  | some e =>
    match hm : e.inferMode env with
    | none => none
    | some final =>
      some ⟨e, final, he, OQASM.Expr.inferMode_sound hm, elaborate_wellFormed he⟩

end Expr

namespace Checked
variable {r : Nat} {sizes : Fin r → Nat} {env : OQASM.ModeEnv r} {raw : Expr}

/-- Total extraction of the actual executable OQASM compiler output. -/
def compile (c : Checked sizes env raw) (L : OQASM.Layout sizes) : OQASM.Compiled sizes :=
  c.typed.compile c.wellFormed L

/-- The certificate retrieves the ordinary compiler result without replacing it. -/
theorem compile_eq (c : Checked sizes env raw) (L : OQASM.Layout sizes) :
    OQASM.Compiler.compile L c.expr = some (c.compile L) :=
  c.typed.compile_eq c.wellFormed L

/-- Exact whole-vector native semantics, retaining phases and spectators. -/
theorem compile_sound {k : Nat} (c : Checked sizes env raw)
    (precise : c.expr.Precise k) (henv : env.WellFormed k sizes)
    (s : OQASM.State k sizes) (hs : OQASM.State.Invariant env s)
    (L : OQASM.Layout sizes) :
    (c.compile L).gates.realize.matrix.val.mulVec (OQASM.State.denote L s) =
      OQASM.State.denote (c.compile L).layoutOut (c.expr.eval s) :=
  c.typed.compile_sound c.wellFormed precise henv s hs L

end Checked
end VQO.RZArith.Raw
