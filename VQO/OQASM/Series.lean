/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Soundness

/-! # Physical correctness of source rotation series

The emitted rotations execute in increasing offset order. Distinct logical
coordinates make their sequential updates equal to the source's simultaneous
pointwise evaluator, including phase-basis values and all scalar phases.
-/

@[expose] public section
namespace VQO.OQASM
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

/-- Distinct point updates read their own original coordinate. -/
private theorem foldl_updates {α β : Type*} [DecidableEq α]
    (ps : List α) (hps : ps.Nodup) (op : α → β → β) (s : α → β) :
    ps.foldl (fun t p => Function.update t p (op p (t p))) s =
      fun p => if p ∈ ps then op p (s p) else s p := by
  induction ps generalizing s with
  | nil => funext p; simp
  | cons a ps ih =>
    rw [List.foldl_cons, ih hps.tail]
    funext p
    by_cases hpa : p = a
    · subst p
      simp [(List.nodup_cons.mp hps).1]
    · simp [hpa]

private def seriesPos (x : Fin r) (q : Nat) (h : q+1 ≤ sizes x)
    (i : Fin (q+1)) : Pos sizes := ⟨x, ⟨i.val, lt_of_lt_of_le i.isLt h⟩⟩

private theorem seriesPos_injective (x : Fin r) (q : Nat) (h : q+1 ≤ sizes x) :
    Function.Injective (seriesPos x q h) := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun p : Pos sizes => p.2.val) hij

private def seriesOp (q : Nat) (inverse : Bool) (p : Pos sizes) (v : Val k) : Val k :=
  if inverse then v.unrotate (q+1-p.2.val) else v.rotate (q+1-p.2.val)

private def seriesGate (L : Layout sizes) (q : Nat) (inverse : Bool) (p : Pos sizes) :
    SymbolicNative.Gate (width sizes) :=
  .single (L p) 0 0
    (if inverse then Compiler.reverseRotation (q+1-p.2.val)
      else Compiler.rotation (q+1-p.2.val))

/-- Each physical gate in the list implements its independent symbolic update. -/
private theorem seriesGate_correct (L : Layout sizes) (q : Nat) (inverse : Bool)
    (p : Pos sizes) (s : State k sizes) (hq : q+1 ≤ k) :
    ((SymbolicNative.Circuit.realize [seriesGate L q inverse p]).matrix).val.mulVec
        (State.denote L s) =
      State.denote L (Function.update s p (seriesOp q inverse p (s p))) := by
  cases inverse
  · simpa only [seriesGate, seriesOp, Bool.false_eq_true, ite_false, Expr.eval] using
      compile_rz_correct L (q+1-p.2.val) p s (by omega)
  · simpa only [seriesGate, seriesOp, ite_true, Expr.eval] using
      compile_rrz_correct L (q+1-p.2.val) p s (by omega)

private theorem seriesList_correct (L : Layout sizes) (q : Nat) (inverse : Bool)
    (ps : List (Pos sizes)) (s : State k sizes) (hq : q+1 ≤ k) :
    ((SymbolicNative.Circuit.realize (ps.map (seriesGate L q inverse))).matrix).val.mulVec
        (State.denote L s) =
      State.denote L (ps.foldl
        (fun t p => Function.update t p (seriesOp q inverse p (t p))) s) := by
  induction ps generalizing s with
  | nil => simp [NativeCircuit.matrix_nil]
  | cons p ps ih =>
    rw [List.map_cons, show seriesGate L q inverse p :: ps.map (seriesGate L q inverse) =
      [seriesGate L q inverse p] ++ ps.map (seriesGate L q inverse) from rfl,
      SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
      Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
      seriesGate_correct L q inverse p s hq, ih, List.foldl_cons]

private theorem series_positions_mem (x : Fin r) (q : Nat) (h : q+1 ≤ sizes x)
    (p : Pos sizes) :
    p ∈ (List.finRange (q+1)).map (seriesPos x q h) ↔ p.1 = x ∧ p.2.val ≤ q := by
  constructor
  · intro hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, by dsimp [seriesPos]; omega⟩
  · rintro ⟨hx, hp⟩
    refine List.mem_map.mpr ⟨⟨p.2.val, by omega⟩, List.mem_finRange _, ?_⟩
    rcases p with ⟨y, p⟩
    dsimp at hx
    subst y
    rfl

theorem compile_series_correct (L : Layout sizes) (x : Fin r) (q : Nat)
    (h : q+1 ≤ sizes x) (inverse : Bool) (s : State k sizes) (hq : q+1 ≤ k) :
    ((Compiler.series L x q h inverse).realize.matrix).val.mulVec (State.denote L s) =
      State.denote L ((if inverse then Expr.srr q x else Expr.sr q x).eval s) := by
  have hc : Compiler.series L x q h inverse =
      ((List.finRange (q+1)).map (seriesPos x q h)).map (seriesGate L q inverse) := by
    simp only [Compiler.series, List.map_map]
    rfl
  rw [hc, seriesList_correct L q inverse _ s hq,
    foldl_updates _ ((List.nodup_finRange _).map (seriesPos_injective x q h))]
  congr 1
  funext p
  simp only [series_positions_mem]
  cases inverse <;> rfl

theorem compile_sr_correct (L : Layout sizes) (x : Fin r) (q : Nat)
    (h : q+1 ≤ sizes x) (s : State k sizes) (hq : q+1 ≤ k) :
    ((Compiler.series L x q h false).realize.matrix).val.mulVec (State.denote L s) =
      State.denote L ((Expr.sr q x).eval s) :=
  compile_series_correct L x q h false s hq

theorem compile_srr_correct (L : Layout sizes) (x : Fin r) (q : Nat)
    (h : q+1 ≤ sizes x) (s : State k sizes) (hq : q+1 ≤ k) :
    ((Compiler.series L x q h true).realize.matrix).val.mulVec (State.denote L s) =
      State.denote L ((Expr.srr q x).eval s) :=
  compile_series_correct L x q h true s hq

end VQO.OQASM
