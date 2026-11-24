/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Acceptance
public import VQO.OQASM.InvariantPreservation
public import VQO.OQASM.QFTSoundness
public import VQO.OQASM.Series

/-! # Complete OQASM compilation correctness

Every well-typed source instruction, including QFT, inverse QFT, coherent
control, series rotations and virtual layouts, executes according to the
independent symbolic evaluator. The theorem concerns the actual executable
native gate list, with exact complex amplitudes and every spectator retained.
-/

@[expose] public section
namespace VQO.OQASM
open SQIR SQIR.Shor

variable {k r : Nat} {sizes : Fin r → Nat}

namespace Typed

/-- Exact semantics of every successfully compiled typed source expression.
The premises describe source typing/precision and the initial symbolic state;
none assumes correctness of an implementation or an intermediate execution.
-/
theorem compile_correct {env final : ModeEnv r} {e : Expr sizes}
    (typed : Typed sizes env e final) (wf : e.WellFormed) (precise : e.Precise k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (L : Layout sizes) (result : Compiled sizes)
    (compiled : Compiler.compile L e = some result) :
    result.gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote result.layoutOut (e.eval s) := by
  induction typed generalizing L result s with
  | skip =>
    simp only [Compiler.compile, Option.some.injEq] at compiled
    subst result
    exact compile_skip_correct L s
  | @x env p mode =>
    simp only [Compiler.compile, Option.some.injEq] at compiled
    subst result
    obtain ⟨bit, phase, hp⟩ := State.rightMode_nor hs.1 p mode
    exact compile_x_correct L p s bit phase hp
  | @rz env q p mode =>
    simp only [Compiler.compile, Option.some.injEq] at compiled
    subst result
    exact compile_rz_correct L q p s (Nat.le_of_lt precise)
  | @rrz env q p mode =>
    simp only [Compiler.compile, Option.some.injEq] at compiled
    subst result
    exact compile_rrz_correct L q p s (Nat.le_of_lt precise)
  | @sr env q reg b mode bound =>
    have hcap : q+1 ≤ sizes reg := Nat.succ_le_of_lt wf
    simp only [Compiler.compile, dite_eq_left hcap, Option.some.injEq] at compiled
    subst result
    exact compile_sr_correct L reg q hcap s (Nat.le_of_lt precise)
  | @srr env q reg b mode bound =>
    have hcap : q+1 ≤ sizes reg := Nat.succ_le_of_lt wf
    simp only [Compiler.compile, dite_eq_left hcap, Option.some.injEq] at compiled
    subst result
    exact compile_srr_correct L reg q hcap s (Nat.le_of_lt precise)
  | lshift =>
    simp only [Compiler.compile, Option.some.injEq] at compiled
    subst result
    exact compile_lshift_correct L _ s
  | rshift =>
    simp only [Compiler.compile, Option.some.injEq] at compiled
    subst result
    exact compile_rshift_correct L _ s
  | rev =>
    simp only [Compiler.compile, Option.some.injEq] at compiled
    subst result
    exact compile_rev_correct L _ s
  | @qft env reg b mode bound =>
    simp only [Compiler.compile, dite_eq_left bound, Option.some.injEq] at compiled
    subst result
    exact compile_qft_correct L reg b bound precise s
      (fun i => State.rightMode_nor hs.1 ⟨reg,i⟩ mode)
  | @rqft env reg b mode bound =>
    simp only [Compiler.compile, dite_eq_left bound, Option.some.injEq] at compiled
    subst result
    obtain ⟨bits, hbits⟩ := hs.2 reg b mode
    exact compile_rqft_correct L reg b bound precise s
      (fun i => State.rightMode_phi hs.1 ⟨reg,i⟩ mode) bits hbits
  | @cu env p body mode fresh neutral bodyTyped ih =>
    obtain ⟨out, hout⟩ := bodyTyped.compile_exists wf L
    have hl : out.layoutOut = L := by
      rw [Compiler.compile_layout L body out hout, neutral]
      rfl
    have hf := Compiler.compile_fresh L body out hout p fresh
    have he : Compiler.compile L (.cu p body) =
        some ⟨out.gates.controlAt (L p) hf,L⟩ := by
      simp [Compiler.compile, hout, hl, hf]
    rw [he, Option.some.injEq] at compiled
    subst result
    obtain ⟨bit, phase, hp⟩ := State.rightMode_nor hs.1 p mode
    exact compile_cu_correct L p body out s bit phase hp hl hf
      (ih wf precise henv s hs L out hout)
  | @seq env middle final a b ta tb iha ihb =>
    obtain ⟨ca, ha⟩ := ta.compile_exists wf.1 L
    obtain ⟨cb, hb⟩ := tb.compile_exists wf.2 ca.layoutOut
    rw [Compiler.compile_seq L a b ca cb ha hb, Option.some.injEq] at compiled
    subst result
    exact compile_seq_correct L a b ca cb s
      (iha wf.1 precise.1 henv s hs L ca ha)
      (ihb wf.2 precise.2 (ta.output_wellFormed henv precise.1) (a.eval s)
        (ta.eval_invariant s henv precise.1 hs) ca.layoutOut cb hb)

/-- A total executable interface: source proofs discharge rejection checks;
the returned data is extracted from the ordinary executable compiler itself.
-/
def compile {env final : ModeEnv r} {e : Expr sizes}
    (typed : Typed sizes env e final) (wf : e.WellFormed) (L : Layout sizes) : Compiled sizes :=
  (Compiler.compile L e).get (by
    obtain ⟨out, ho⟩ := typed.compile_exists wf L
    simp [ho])

@[simp] theorem compile_eq {env final : ModeEnv r} {e : Expr sizes}
    (typed : Typed sizes env e final) (wf : e.WellFormed) (L : Layout sizes) :
    Compiler.compile L e = some (typed.compile wf L) :=
  (Option.some_get _).symm

/-- Closed source-to-native correctness for the actual total executable interface. -/
theorem compile_sound {env final : ModeEnv r} {e : Expr sizes}
    (typed : Typed sizes env e final) (wf : e.WellFormed) (precise : e.Precise k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (L : Layout sizes) :
    (typed.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (typed.compile wf L).layoutOut (e.eval s) :=
  typed.compile_correct wf precise henv s hs L _ (typed.compile_eq wf L)

end Typed
end VQO.OQASM
