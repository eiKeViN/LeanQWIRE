/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Semantics
public import SQIR.Shor.ExtrShor.SymbolicQPE

/-! # Executable OQASM lowering to ordinary native gates

The output is an actual rational-angle U3/CNOT list, together with the updated
finite layout. Invalid prefixes and controlled bodies which move their layout
or touch the control are rejected by executable finite checks.
-/

@[expose] public section
namespace VQO.OQASM
set_option backward.isDefEq.respectTransparency false
open SQIR.Shor

variable {r : Nat} {sizes : Fin r → Nat}

/-- A physical circuit paired with the logical placement after execution. -/
structure Compiled (sizes : Fin r → Nat) where
  gates : SymbolicNative.Circuit (width sizes)
  layoutOut : Layout sizes

namespace Compiler

instance circuitFreshDecidable {n : Nat} (q : Fin n) (c : SymbolicNative.Circuit n) :
    Decidable (c.Fresh q) := by
  unfold SymbolicNative.Circuit.Fresh SymbolicNative.Gate.Fresh
  infer_instance

/-- Coefficient of pi for the source angle `2*pi/2^q`. -/
def rotation (q : Nat) : ℚ := 2 / 2^q

/-- Coefficient of pi for the source inverse angle `2*pi - 2*pi/2^q`. -/
def reverseRotation (q : Nat) : ℚ := 2 - rotation q

/-- Compile the first `q+1` source coordinates, in increasing source order. -/
def series (L : Layout sizes) (x : Fin r) (q : Nat) (h : q+1 ≤ sizes x)
    (inverse : Bool) : SymbolicNative.Circuit (width sizes) :=
  (List.finRange (q+1)).map fun i =>
    .single (L ⟨x, ⟨i.val, lt_of_lt_of_le i.isLt h⟩⟩) 0 0
      (if inverse then reverseRotation (q+1-i.val) else rotation (q+1-i.val))

/-- The unreversed Fourier core on the prefix, followed by H on the tail.
No final reversal is inserted: source QFT stores the unreversed phase order. -/
def qft (L : Layout sizes) (x : Fin r) (b : Nat) (h : b ≤ sizes x) :
    SymbolicNative.Circuit (width sizes) :=
  (SymbolicQPE.fourierCore b).map
      ⟨fun i => L ⟨x, ⟨i.val, lt_of_lt_of_le i.isLt h⟩⟩,
        fun i j he => by
          have hp := L.injective he
          have hi : (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin (sizes x)) =
              ⟨j.val, lt_of_lt_of_le j.isLt h⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp hp).2
          exact Fin.ext (congrArg (fun t : Fin (sizes x) => t.val) hi)⟩ ++
    (List.finRange (sizes x-b)).map (fun i =>
      SymbolicQPE.hadamard (L ⟨x, ⟨b+i.val, by omega⟩⟩))

/-- Native lowering is independent of source-state evaluation. -/
def compile (L : Layout sizes) : Expr sizes → Option (Compiled sizes)
  | .skip => some ⟨[],L⟩
  | .x p => some ⟨[.single (L p) 1 0 1],L⟩
  | .rz q p => some ⟨[.single (L p) 0 0 (rotation q)],L⟩
  | .rrz q p => some ⟨[.single (L p) 0 0 (reverseRotation q)],L⟩
  | .sr q x =>
    if h : q+1 ≤ sizes x then some ⟨series L x q h false,L⟩ else none
  | .srr q x =>
    if h : q+1 ≤ sizes x then some ⟨series L x q h true,L⟩ else none
  | .lshift x => some ⟨[],L.lshift x⟩
  | .rshift x => some ⟨[],L.rshift x⟩
  | .rev x => some ⟨[],L.rev x⟩
  | .qft x b =>
    if h : b ≤ sizes x then some ⟨qft L x b h,L⟩ else none
  | .rqft x b =>
    if h : b ≤ sizes x then some ⟨(qft L x b h).dagger,L⟩ else none
  | .cu p body =>
    match compile L body with
    | none => none
    | some out =>
      if _ : out.layoutOut = L then
        if h : out.gates.Fresh (L p) then
          some ⟨out.gates.controlAt (L p) h,L⟩
        else none
      else none
  | .seq first second =>
    match compile L first with
    | none => none
    | some a =>
      match compile a.layoutOut second with
      | none => none
      | some b => some ⟨a.gates ++ b.gates,b.layoutOut⟩

@[simp] theorem compile_skip (L : Layout sizes) : compile L .skip = some ⟨[],L⟩ := rfl
@[simp] theorem compile_x (L : Layout sizes) (p : Pos sizes) :
    compile L (.x p) = some ⟨[.single (L p) 1 0 1],L⟩ := rfl
@[simp] theorem compile_lshift (L : Layout sizes) (x : Fin r) :
    compile L (.lshift x) = some ⟨[],L.lshift x⟩ := rfl
@[simp] theorem compile_rshift (L : Layout sizes) (x : Fin r) :
    compile L (.rshift x) = some ⟨[],L.rshift x⟩ := rfl
@[simp] theorem compile_rev (L : Layout sizes) (x : Fin r) :
    compile L (.rev x) = some ⟨[],L.rev x⟩ := rfl

/-- Sequence compilation uses the layout produced by the first component. -/
theorem compile_seq (L : Layout sizes) (first second : Expr sizes)
    (a b : Compiled sizes) (ha : compile L first = some a)
    (hb : compile a.layoutOut second = some b) :
    compile L (.seq first second) = some ⟨a.gates ++ b.gates,b.layoutOut⟩ := by
  simp [compile, ha, hb]

/-- The output placement is exactly the independently specified virtual
source permutation, composed with the incoming placement. -/
theorem compile_layout (L : Layout sizes) (e : Expr sizes) (out : Compiled sizes)
    (h : compile L e = some out) : out.layoutOut = e.positionPerm.trans L := by
  induction e generalizing L out with
  | skip => cases Option.some.inj h; rfl
  | x p => cases Option.some.inj h; rfl
  | rz q p => cases Option.some.inj h; rfl
  | rrz q p => cases Option.some.inj h; rfl
  | lshift reg => cases Option.some.inj h; rfl
  | rshift reg => cases Option.some.inj h; rfl
  | rev reg => cases Option.some.inj h; rfl
  | sr q reg =>
    simp only [compile] at h
    split at h
    · cases Option.some.inj h; rfl
    · contradiction
  | srr q reg =>
    simp only [compile] at h
    split at h
    · cases Option.some.inj h; rfl
    · contradiction
  | qft reg b =>
    simp only [compile] at h
    split at h
    · cases Option.some.inj h; rfl
    · contradiction
  | rqft reg b =>
    simp only [compile] at h
    split at h
    · cases Option.some.inj h; rfl
    · contradiction
  | cu p body ih =>
    simp only [compile] at h
    cases hb : compile L body with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      split at h
      · split at h
        · cases Option.some.inj h; rfl
        · contradiction
      · contradiction
  | seq a b iha ihb =>
    simp only [compile] at h
    cases ha : compile L a with
    | none => simp [ha] at h
    | some aout =>
      simp only [ha] at h
      cases hb : compile aout.layoutOut b with
      | none => simp [hb] at h
      | some bout =>
        simp only [hb] at h
        cases Option.some.inj h
        change bout.layoutOut = (b.positionPerm.trans a.positionPerm).trans L
        rw [ihb _ _ hb, iha _ _ ha]
        rfl

/-- Every accepted output retains a bijective physical placement of every source bit. -/
theorem output_bijective (out : Compiled sizes) : Function.Bijective out.layoutOut :=
  out.layoutOut.bijective

/-- The explicit inverse layout round-trips every source coordinate. -/
@[simp] theorem output_inverse (out : Compiled sizes) (p : Pos sizes) :
    out.layoutOut.symm (out.layoutOut p) = p := out.layoutOut.symm_apply_apply p

/-- Native realization preserves the number of actually emitted instructions. -/
@[simp] theorem realize_length (out : Compiled sizes) :
    out.gates.realize.length = out.gates.length := SymbolicNative.Circuit.length_realize _

end Compiler
end VQO.OQASM
