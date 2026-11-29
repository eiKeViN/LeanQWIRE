/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.States
public import VyZX.CoreRules.GadgetRules

/-! # Normalized basis states, basis testing and splitting

These rules concern actual state diagrams and exact full matrices. Testing all
computational-basis kets suffices at every width, including the empty register.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
namespace ZX

/-- The source normalized bit ket is exact scaling of its red-spider preparation. -/
theorem stateBit_scale (b : Bool) :
    (stateBit b).denote =
      (ZX.scale (Real.sqrt 2 : ℂ)⁻¹ (ZX.xSpider 0 1 (if b then Real.pi else 0))).denote := by
  ext y x
  rw [denote_scale]
  cases b <;> cases hy : y 0 <;>
    simp [denote_stateBit, Matrix.smul_apply, denote_xSpider, xSpider_zero_one, hy]
  all_goals field_simp
  all_goals linear_combination sqrtTwo_sq

theorem state0_scale : state0.denote =
    (ZX.scale (Real.sqrt 2 : ℂ)⁻¹ (ZX.xSpider 0 1 0)).denote := stateBit_scale false

theorem state1_scale : state1.denote =
    (ZX.scale (Real.sqrt 2 : ℂ)⁻¹ (ZX.xSpider 0 1 Real.pi)).denote := stateBit_scale true

theorem statePlus_scale : statePlus.denote =
    (ZX.scale (Real.sqrt 2 : ℂ)⁻¹ (ZX.zSpider 0 1 0)).denote := by
  ext y x
  simp [Matrix.smul_apply, zSpider_zero_one]

theorem stateMinus_scale : stateMinus.denote =
    (ZX.scale (Real.sqrt 2 : ℂ)⁻¹ (ZX.zSpider 0 1 Real.pi)).denote := by
  ext y x
  cases hy : y 0 <;> simp [Matrix.smul_apply, zSpider_zero_one, hy]

/-- Preparing a basis state selects exactly its actual matrix column. -/
theorem compose_basisState {n m : Nat} (d : ZX n m) (b : SQIR.Register n)
    (y : SQIR.Register m) (x : SQIR.Register 0) :
    ((basisState b).compose d).denote y x = d.denote y b := by
  classical
  simp [denote_compose, Matrix.mul_apply, denote_basisState]

/-- Exact equality on every basis-state input is equality of the full linear maps. -/
theorem exact_of_basisStates {n m : Nat} (d e : ZX n m)
    (h : ∀ b, ((basisState b).compose d).denote = ((basisState b).compose e).denote) :
    d.denote = e.denote := by
  ext y b
  simpa only [compose_basisState] using
    congrArg (fun A => A y (constant 0 false)) (h b)

/-- A one-qubit basis state selects the corresponding Boolean column. -/
theorem compose_stateBit {m : Nat} (d : ZX 1 m) (b : Bool)
    (y : SQIR.Register m) (x : SQIR.Register 0) :
    ((stateBit b).compose d).denote y x = d.denote y (constant 1 b) := by
  cases b <;> simp [denote_compose, Matrix.mul_apply, sum_register_one,
    denote_stateBit, constant]

theorem exact_of_stateBits {m : Nat} (d e : ZX 1 m)
    (h : ∀ b, ((stateBit b).compose d).denote = ((stateBit b).compose e).denote) :
    d.denote = e.denote := by
  ext y x
  have hx : x = constant 1 (x 0) := (registerOneEquiv.left_inv x).symm
  rw [hx]
  simpa only [compose_stateBit] using
    congrArg (fun A => A y (constant 0 false)) (h (x 0))

theorem exact_of_state0_state1 {m : Nat} (d e : ZX 1 m)
    (h0 : (state0.compose d).denote = (state0.compose e).denote)
    (h1 : (state1.compose d).denote = (state1.compose e).denote) : d.denote = e.denote := by
  apply exact_of_stateBits d e
  intro b
  cases b
  · exact h0
  · exact h1

/-- A stack of basis diagrams denotes precisely the joined bitstring. -/
theorem basisState_stack {n m : Nat} (a : SQIR.Register n) (b : SQIR.Register m) :
    ((basisState a).stack (basisState b)).denote =
      (basisState ((SQIR.Register.splitAdd n m).symm (a, b))).denote := by
  classical
  ext y x
  simp only [denote_stack, tensor_apply, denote_basisState]
  have h : ((SQIR.Register.splitAdd n m y).1 = a ∧
      (SQIR.Register.splitAdd n m y).2 = b) ↔
        y = (SQIR.Register.splitAdd n m).symm (a, b) := by
    rw [← Prod.mk.injEq]
    exact (Equiv.eq_symm_apply (SQIR.Register.splitAdd n m)).symm
  split_ifs <;> simp_all

/-- Splitting a bitstring at any contiguous boundary preserves its actual ket. -/
theorem basisState_split {n m : Nat} (a : SQIR.Register (n + m)) :
    (basisState a).denote =
      ((basisState (SQIR.Register.splitAdd n m a).1).stack
        (basisState (SQIR.Register.splitAdd n m a).2)).denote := by
  rw [basisState_stack]
  simp

/-- Bit-indexed source states split with the source's natural-number offset. -/
theorem bitsState_split (n m : Nat) (f : Nat → Bool) :
    (bitsState (n + m) f).denote =
      ((bitsState n f).stack (bitsState m (fun i => f (n + i)))).denote := by
  rw [bitsState, basisState_split]
  congr 2

/-- Merge two independently specified bitstrings in their original coordinate order. -/
theorem bitsState_merge (n m : Nat) (f g : Nat → Bool) :
    ((bitsState n f).stack (bitsState m g)).denote =
      (bitsState (n + m) (fun i => if i < n then f i else g (i - n))).denote := by
  rw [bitsState, bitsState, basisState_stack, bitsState]
  apply congrArg (fun b : SQIR.Register (n + m) => (basisState b).denote)
  apply (SQIR.Register.splitAdd n m).injective
  apply Prod.ext <;> funext q
  · simp [splitAdd_fst_apply]
  · simp [splitAdd_snd_apply, Nat.not_lt.mpr (Nat.le_add_right n q.val)]

/-- Color exchange changes a computational-basis ket into its Hadamard basis ket. -/
theorem denote_stateBit_colorSwap (b : Bool) (y : SQIR.Register 1) (x : SQIR.Register 0) :
    (stateBit b).colorSwap.denote y x = hadamard (y 0) b := by
  rw [denote_colorSwap, hadamards_zero_matrix, Matrix.mul_one]
  cases b <;> simp [Matrix.mul_apply, sum_register_one, denote_stateBit,
    constant]

theorem state0_colorSwap : state0.colorSwap.denote = statePlus.denote := by
  ext y x
  change (stateBit false).colorSwap.denote y x = _
  rw [denote_stateBit_colorSwap, denote_statePlus]
  cases y 0 <;> simp [hadamard_entry]

theorem state1_colorSwap : state1.colorSwap.denote = stateMinus.denote := by
  ext y x
  change (stateBit true).colorSwap.denote y x = _
  rw [denote_stateBit_colorSwap, denote_stateMinus]
  cases y 0 <;> simp [hadamard_entry, neg_div]

theorem statePlus_colorSwap : statePlus.colorSwap.denote = state0.denote := by
  have h : Exact state0.colorSwap statePlus := state0_colorSwap
  simpa only [Exact, colorSwap_colorSwap] using h.colorSwap.symm

theorem stateMinus_colorSwap : stateMinus.colorSwap.denote = state1.denote := by
  have h : Exact state1.colorSwap stateMinus := state1_colorSwap
  simpa only [Exact, colorSwap_colorSwap] using h.colorSwap.symm

/-- Computational basis states and their transposes have the exact Kronecker inner product. -/
theorem stateBit_transpose_inner (b b' : Bool) :
    ((stateBit b).compose (stateBit b').transpose).denote =
      (if b = b' then (1 : ℂ) else 0) • (1 : Operator 0 0) := by
  ext y x
  cases b <;> cases b' <;>
    simp [denote_compose, denote_transpose, Matrix.transpose_apply, Matrix.mul_apply,
      sum_register_one, denote_stateBit, constant, Matrix.one_apply,
      eq_iff_true_of_subsingleton]

/-- The full-register version includes the vacuum basis state. -/
theorem basisState_transpose_inner {n : Nat} (a b : SQIR.Register n) :
    ((basisState a).compose (basisState b).transpose).denote =
      (if a = b then (1 : ℂ) else 0) • (1 : Operator 0 0) := by
  classical
  ext y x
  simp [denote_compose, denote_transpose, Matrix.transpose_apply, Matrix.mul_apply,
    denote_basisState, Matrix.one_apply, eq_iff_true_of_subsingleton, eq_comm]

private theorem denote_stateBit_basis (b : Bool) (y : SQIR.Register 1)
    (x : SQIR.Register 0) :
    (stateBit b).denote y x = if y = constant 1 b then 1 else 0 := by
  simp only [denote_stateBit, register_one_eq_constant_iff]

/-- Inserting one basis ket in front of an arbitrary spectator register selects its block. -/
theorem compose_headState {n m : Nat} (d : ZX (1 + n) m) (b : Bool)
    (y : SQIR.Register m) (x : SQIR.Register (0 + n)) :
    (((stateBit b).stack (wires n)).compose d).denote y x =
      d.denote y ((SQIR.Register.splitAdd 1 n).symm
        (constant 1 b, (SQIR.Register.splitAdd 0 n x).2)) := by
  classical
  simp only [denote_compose, Matrix.mul_apply]
  rw [← (SQIR.Register.splitAdd 1 n).symm.sum_comp]
  cases b <;>
    simp [Fintype.sum_prod_type, sum_register_one, denote_stack, tensor_apply,
      denote_stateBit_basis, denote_wires, Matrix.one_apply, constant]

/-- Source one-bit-step extensionality, retaining every spectator coordinate. -/
theorem exact_of_headStates {n m : Nat} (d e : ZX (1 + n) m)
    (h : ∀ b, (((stateBit b).stack (wires n)).compose d).denote =
      (((stateBit b).stack (wires n)).compose e).denote) : d.denote = e.denote := by
  ext y x
  let p := SQIR.Register.splitAdd 1 n x
  let t := (SQIR.Register.splitAdd 0 n).symm (constant 0 false, p.2)
  have hh := congrArg (fun A => A y t) (h (p.1 0))
  simp only [compose_headState] at hh
  have ht : (SQIR.Register.splitAdd 0 n t).2 = p.2 := by
    simp only [t, Equiv.apply_symm_apply]
  rw [ht] at hh
  have hp : constant 1 (p.1 0) = p.1 := registerOneEquiv.left_inv p.1
  rw [hp] at hh
  simpa only [p, Prod.mk.eta, Equiv.symm_apply_apply] using hh

end ZX
end VyZX
