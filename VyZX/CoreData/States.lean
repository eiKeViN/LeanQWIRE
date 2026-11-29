/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.ScalarGenerators
public import VyZX.CoreRules.SemanticComputations
public import VyZX.CoreRules.Structure

/-! # Basis and uniform states as ordinary ZX diagrams

The single-qubit states use the source's inverse-square-root scalar graph.
Computational basis states stack those actual graphs in register-coordinate order.
The uniform state is unnormalized: every computational-basis amplitude is one.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
namespace ZX
set_option backward.isDefEq.respectTransparency false

noncomputable def state0 : ZX 0 1 := scalarInvSqrt2.stack (ZX.xSpider 0 1 0)
noncomputable def state1 : ZX 0 1 := scalarInvSqrt2.stack (ZX.xSpider 0 1 Real.pi)
noncomputable def statePlus : ZX 0 1 := scalarInvSqrt2.stack (ZX.zSpider 0 1 0)
noncomputable def stateMinus : ZX 0 1 := scalarInvSqrt2.stack (ZX.zSpider 0 1 Real.pi)
noncomputable def stateBit (b : Bool) : ZX 0 1 := if b then state1 else state0

/-- The normalized Boolean computational-basis ket. -/
theorem denote_stateBit (b : Bool) (y : SQIR.Register 1) (x : SQIR.Register 0) :
    (stateBit b).denote y x = if y 0 = b then 1 else 0 := by
  have hs : ((SQIR.Register.splitAdd 0 1) y).2 0 = y 0 := by rfl
  cases b <;> cases hy : y 0 <;>
    simp [stateBit, state0, state1, denote_stack, tensor,
      denote_scalarInvSqrt2, denote_xSpider, xSpider_zero_one, hs, hy]
  all_goals field_simp
  all_goals linear_combination -sqrtTwo_sq

@[simp] theorem denote_state0 (y : SQIR.Register 1) (x : SQIR.Register 0) :
    state0.denote y x = if y 0 = false then 1 else 0 := denote_stateBit false y x

@[simp] theorem denote_state1 (y : SQIR.Register 1) (x : SQIR.Register 0) :
    state1.denote y x = if y 0 = true then 1 else 0 := denote_stateBit true y x

/-- The normalized plus state has constant amplitude 1/√2. -/
@[simp] theorem denote_statePlus (y : SQIR.Register 1) (x : SQIR.Register 0) :
    statePlus.denote y x = (Real.sqrt 2 : ℂ)⁻¹ := by
  simp [statePlus, denote_stack, tensor, denote_scalarInvSqrt2,
    denote_zSpider, zSpider_zero_one]

/-- The normalized minus state retains its negative |1⟩ amplitude. -/
@[simp] theorem denote_stateMinus (y : SQIR.Register 1) (x : SQIR.Register 0) :
    stateMinus.denote y x = if y 0 then -(Real.sqrt 2 : ℂ)⁻¹ else (Real.sqrt 2 : ℂ)⁻¹ := by
  have hs : ((SQIR.Register.splitAdd 0 1) y).2 0 = y 0 := by rfl
  cases hy : y 0 <;>
    simp [stateMinus, denote_stack, tensor, denote_scalarInvSqrt2,
      denote_zSpider, zSpider_zero_one, hs, hy]

/-- Stack the actual one-qubit basis-state graphs, keeping coordinate zero first. -/
noncomputable def basisState : {n : Nat} → SQIR.Register n → ZX 0 n
  | 0, _ => .empty
  | n + 1, x => ((stateBit (x 0)).stack (basisState (fun q => x q.succ))).cast
      rfl (Nat.add_comm 1 n)

@[simp] theorem basisState_zero (x : SQIR.Register 0) : basisState x = ZX.empty := rfl

/-- Source-style natural-number bit indexing, restricted to the live register. -/
noncomputable def bitsState (n : Nat) (f : Nat → Bool) : ZX 0 n :=
  basisState (fun q => f q.val)

/-- All-one amplitudes, without normalizing by the register dimension. -/
noncomputable def uniformState : (n : Nat) → ZX 0 n
  | 0 => .empty
  | n + 1 => ((ZX.zSpider 0 1 0).stack (uniformState n)).cast rfl (Nat.add_comm 1 n)

private theorem split_head (n : Nat) (y : SQIR.Register (n + 1)) :
    ((SQIR.Register.splitAdd 1 n (registerCast (Nat.add_comm 1 n) y)).1) 0 = y 0 := by
  simp only [splitAdd_fst_apply, registerCast_apply]
  congr 1

private theorem split_tail (n : Nat) (y : SQIR.Register (n + 1)) :
    (SQIR.Register.splitAdd 1 n (registerCast (Nat.add_comm 1 n) y)).2 =
      (fun q => y q.succ) := by
  funext q
  simp only [splitAdd_snd_apply, registerCast_apply]
  congr 1
  apply Fin.ext
  simp

/-- Every bitstring ket has exactly its indicated computational-basis amplitude. -/
@[simp] theorem denote_basisState {n : Nat} (b : SQIR.Register n)
    (y : SQIR.Register n) (x : SQIR.Register 0) :
    (basisState b).denote y x = if y = b then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [basisState, Matrix.one_apply, eq_iff_true_of_subsingleton]
  | succ n ih =>
      simp only [basisState, denote_cast, Matrix.submatrix_apply, denote_stack,
        tensor_apply, denote_stateBit, ih, split_head, split_tail]
      have h : (y 0 = b 0 ∧ (fun q : Fin n => y q.succ) = (fun q : Fin n => b q.succ)) ↔ y = b := by
        constructor
        · rintro ⟨hh, ht⟩
          funext q
          refine Fin.cases hh (fun i => congrFun ht i) q
        · intro h
          subst b
          exact ⟨rfl, rfl⟩
      split_ifs <;> simp_all

/-- The vacuum is included: the empty uniform diagram has its unique amplitude one. -/
@[simp] theorem denote_uniformState (n : Nat) (y : SQIR.Register n) (x : SQIR.Register 0) :
    (uniformState n).denote y x = 1 := by
  induction n generalizing x with
  | zero => simp [uniformState, Matrix.one_apply, eq_iff_true_of_subsingleton]
  | succ n ih =>
      simp [uniformState, denote_cast, denote_stack, tensor, zSpider_zero_one, ih]

end ZX
end VyZX
