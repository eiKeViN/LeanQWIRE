/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OQASM.Correctness
import VQO.OQASM.Series
import VQO.OQASM.InvariantPreservation
import VQO.OQASM.Acceptance

/-! # Native lowering with finite phases, noncanonical layouts and virtual permutations -/

namespace VQOTests.OQASM.Compiler
open SQIR SQIR.Shor VQO.OQASM
set_option backward.isDefEq.respectTransparency false

private def sizes : Fin 2 → Nat := fun x => if x = 0 then 2 else 1
private def reg : Fin 2 := 0
private def other : Fin 2 := 1
private def first : Pos sizes := ⟨reg, ⟨0, by decide⟩⟩
private def second : Pos sizes := ⟨reg, ⟨1, by decide⟩⟩
private def control : Pos sizes := ⟨other, ⟨0, by decide⟩⟩

/-- The first logical target is physically placed after the separate control register. -/
private def placement : Layout sizes := (Layout.canonical sizes).trans
  (Equiv.swap (⟨0, by decide⟩ : Fin (width sizes)) ⟨2, by decide⟩)

example : (placement first).val = 2 := by decide
example : (placement second).val = 1 := by decide
example : (placement control).val = 0 := by decide

/-- A zero-length Fourier prefix emits only the two Hadamards on the register tail. -/
example : ((VQO.OQASM.Compiler.compile placement (.qft reg 0)).map fun c => c.gates) =
    some [.single (placement first) (1/2) 0 1, .single (placement second) (1/2) 0 1] := by
  norm_num [VQO.OQASM.Compiler.compile, VQO.OQASM.Compiler.qft, reg, sizes,
    SymbolicQPE.fourierCore, SymbolicQPE.hadamard, SymbolicNative.Circuit.map,
    first, second, List.finRange_succ]
  rfl

/-- The two-bit core retains its literal five-instruction controlled phase and has no reversal. -/
example : ((VQO.OQASM.Compiler.compile placement (.qft reg 2)).map fun c => c.gates) =
    some [.single (placement first) (1/2) 0 1,
      .single (placement second) 0 0 (1/4), .single (placement first) 0 0 (1/4),
      .cnot (placement second) (placement first) (by decide),
      .single (placement first) 0 0 (-1/4),
      .cnot (placement second) (placement first) (by decide),
      .single (placement second) (1/2) 0 1] := by
  norm_num [VQO.OQASM.Compiler.compile, VQO.OQASM.Compiler.qft, reg, sizes,
    SymbolicQPE.fourierCore, SymbolicQPE.rotations, SymbolicQPE.controlledPhase,
    SymbolicQPE.hadamard, SymbolicNative.Circuit.map, SymbolicNative.Circuit.cast,
    SymbolicNative.Gate.map, first, second, List.finRange_succ]

example : ((VQO.OQASM.Compiler.compile placement (.lshift reg)).map fun c => c.gates) =
    some [] := by decide

/-- A virtual left shift changes where subsequent logical operands are placed. -/
example : ((VQO.OQASM.Compiler.compile placement (.lshift reg)).map fun c =>
    (c.layoutOut first).val) = some 1 := by decide

example : ((VQO.OQASM.Compiler.compile placement
    (.seq (.lshift reg) (.x first))).map fun c => c.gates) =
    some [.single (placement second) 1 0 1] := by decide

/-- A self-controlled source body is rejected by the actual emitted-list freshness check. -/
example : (VQO.OQASM.Compiler.compile placement (.cu first (.x first))).isNone := by decide

/-- A body which leaves a virtual rotation outstanding is rejected under coherent control. -/
example : (VQO.OQASM.Compiler.compile placement (.cu control (.lshift reg))).isNone := by decide

/-- The inverse virtual rotation closes neutrality, and controlling an empty list emits no gates. -/
example : ((VQO.OQASM.Compiler.compile placement
    (.cu control (.seq (.lshift reg) (.rshift reg)))).map fun c => c.gates) =
    some [] := by decide

/-- A separate-register, layout-neutral controlled X emits its actual six-gate native expansion. -/
example : ((VQO.OQASM.Compiler.compile placement (.cu control (.x first))).map fun c =>
    c.gates.length) = some 6 := by decide

private def phases (p : Pos sizes) : Phase 4 := if p = first then 2 else if p = second then 3 else 5
private def source : State 4 sizes := fun p => .nor true (phases p)
private def afterQft : State 4 sizes := (Expr.qft reg 2).eval source
private def afterSeries : State 4 sizes := (Expr.sr 1 reg).eval afterQft

/-- Scalar and relative phases are both present, and the separate control is untouched. -/
example : afterQft first = .phi 2 12 := by decide
example : afterQft second = .phi 3 8 := by decide
example : afterQft control = .nor true 5 := by decide

/-- Adding one to the Fourier word 11 wraps both relative phases modulo one turn. -/
example : afterSeries first = .phi 2 0 := by decide
example : afterSeries second = .phi 3 0 := by decide
example : (Expr.rqft reg 2).eval afterSeries first = .nor false 2 := by decide
example : (Expr.rqft reg 2).eval afterSeries second = .nor false 3 := by decide
example : (Expr.rqft reg 2).eval afterSeries control = .nor true 5 := by decide

/-- The exact physical QFT bridge accepts the noncanonical placement and local scalar phases. -/
example : (VQO.OQASM.Compiler.qft placement reg 2 (by decide)).realize.matrix.val.mulVec
    (State.denote placement source) = State.denote placement afterQft := by
  exact compile_qft_correct placement reg 2 (by decide) (by decide) source
    (fun i => ⟨true, phases ⟨reg,i⟩, rfl⟩)

private theorem series_phi (i : Fin (sizes reg)) :
    ∃ phase relative, afterSeries ⟨reg,i⟩ = .phi phase relative := by
  fin_cases i <;> decide

private theorem series_relative (i : Fin (sizes reg)) :
    (afterSeries ⟨reg,i⟩).relative = qftPhase 2 (fun _ => false) i := by
  fin_cases i <;> decide

/-- The physical inverse recovers the wrapped Boolean word while retaining both scalar phases. -/
example : (VQO.OQASM.Compiler.qft placement reg 2 (by decide)).dagger.realize.matrix.val.mulVec
    (State.denote placement afterSeries) =
      State.denote placement ((Expr.rqft reg 2).eval afterSeries) := by
  exact compile_rqft_correct placement reg 2 (by decide) (by decide) afterSeries
    series_phi (fun _ => false) series_relative

/-- Native coherent control retains the control scalar and target relative phases. -/
example : ((VQO.OQASM.Compiler.series placement reg 1 (by decide) false).controlAt
    (placement control) (by decide)).realize.matrix.val.mulVec (State.denote placement afterQft) =
      State.denote placement ((Expr.cu control (.sr 1 reg)).eval afterQft) := by
  exact compile_cu_correct placement control (.sr 1 reg)
    ⟨VQO.OQASM.Compiler.series placement reg 1 (by decide) false, placement⟩
    afterQft true 5 (by decide) rfl (by decide)
    (compile_sr_correct placement reg 1 (by decide) afterQft (by decide))

private def program : Expr sizes := .seq (.qft reg 2) (.seq (.sr 1 reg) (.rqft reg 2))
private def norEnv : ModeEnv 2 := fun _ => .nor
private def phiEnv : ModeEnv 2 := Function.update norEnv reg (.phi 2)

private theorem program_typed : Typed sizes norEnv program norEnv := by
  have hout : Function.update phiEnv reg .nor = norEnv := by
    funext x
    by_cases h : x = reg <;> simp [phiEnv,norEnv,h]
  have hback := (Typed.rqft (sizes := sizes) (env := phiEnv) (x := reg) (b := 2)
    (by rfl) (by decide))
  rw [hout] at hback
  exact .seq (.qft rfl (by decide)) (.seq (.sr rfl (by decide)) hback)

private theorem source_invariant : State.Invariant norEnv source := by
  constructor
  · intro p; trivial
  · intro x b h; cases h

/-- Every source constructor in the Fourier arithmetic program is accepted by lowering. -/
example : ∃ out, VQO.OQASM.Compiler.compile placement program = some out :=
  program_typed.compile_exists (by simp [program, Expr.WellFormed, sizes, reg]) placement

/-- The complete structural source inverse restores bits, relative phases and scalar phases. -/
example : program.inverse.eval (program.eval source) = source := by
  apply program_typed.eval_inverse source
  · intro x b h; cases h
  · simp [program, Expr.Precise]
  · exact source_invariant

private theorem env_wellFormed : norEnv.WellFormed 4 sizes := by
  intro x b h
  cases h

private theorem program_wellFormed : program.WellFormed := by
  simp [program, Expr.WellFormed, sizes, reg]

private theorem program_precise : program.Precise 4 := by
  simp [program, Expr.Precise]

/-- The total executable interface emits sixteen actual native gates for Fourier addition. -/
example : (program_typed.compile program_wellFormed placement).gates.length = 16 := by decide

/-- Closed compiler correctness checks the entire Fourier arithmetic sequence,
including preservation of its intermediate Fourier invariant. -/
example : (program_typed.compile program_wellFormed placement).gates.realize.matrix.val.mulVec
    (State.denote placement source) = State.denote placement (program.eval source) := by
  have hL := VQO.OQASM.Compiler.compile_layout placement program
    (program_typed.compile program_wellFormed placement)
    (program_typed.compile_eq program_wellFormed placement)
  simp only [program, Expr.positionPerm, Equiv.refl_trans] at hL
  simpa only [hL] using program_typed.compile_sound program_wellFormed program_precise
    env_wellFormed source source_invariant placement

private theorem program_inverse_typed : Typed sizes norEnv program.inverse norEnv := by
  have hout : Function.update phiEnv reg .nor = norEnv := by
    funext x
    by_cases h : x = reg <;> simp [phiEnv,norEnv,h]
  have hback := (Typed.rqft (sizes := sizes) (env := phiEnv) (x := reg) (b := 2)
    (by rfl) (by decide))
  rw [hout] at hback
  exact .seq (.seq (.qft rfl (by decide)) (.srr rfl (by decide))) hback

private def complete : Expr sizes := .seq program program.inverse
private theorem complete_typed : Typed sizes norEnv complete norEnv :=
  .seq program_typed program_inverse_typed
private theorem complete_wellFormed : complete.WellFormed := by
  exact ⟨program_wellFormed, Expr.wellFormed_inverse program |>.mpr program_wellFormed⟩
private theorem complete_precise : complete.Precise 4 := by
  exact ⟨program_precise, Expr.precise_inverse program |>.mpr program_precise⟩

/-- Both source programs are lowered independently; their thirty-two emitted
gates restore every physical amplitude and each original local scalar phase. -/
example : (complete_typed.compile complete_wellFormed placement).gates.realize.matrix.val.mulVec
    (State.denote placement source) = State.denote placement source := by
  have hL := VQO.OQASM.Compiler.compile_layout placement complete
    (complete_typed.compile complete_wellFormed placement)
    (complete_typed.compile_eq complete_wellFormed placement)
  simp only [complete, program, Expr.inverse, Expr.positionPerm, Equiv.refl_trans] at hL
  have hc := complete_typed.compile_sound complete_wellFormed complete_precise
    env_wellFormed source source_invariant placement
  have hi : complete.eval source = source :=
    program_typed.eval_inverse source env_wellFormed program_precise source_invariant
  simpa only [hL,hi] using hc

example : (complete_typed.compile complete_wellFormed placement).gates.length = 32 := by decide

/-- Actual native inversion cancels every amplitude of the generated Fourier circuit. -/
example (ψ : Register (width sizes) → ℂ) :
    (SymbolicNative.Circuit.realize
      (VQO.OQASM.Compiler.qft placement reg 2 (by decide) ++
        (VQO.OQASM.Compiler.qft placement reg 2 (by decide)).dagger)).matrix.val.mulVec ψ = ψ := by
  rw [SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
    SymbolicNative.Circuit.dagger_matrix, inv_mul_cancel, Matrix.UnitaryGroup.one_val,
    Matrix.one_mulVec]

end VQOTests.OQASM.Compiler
