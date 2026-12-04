/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Adapter.VyZX.Semantics
public import VyZX.DiagramRules.Universality
public import VyZX.CoreRules.CapCupRules
public import VyZX.CoreRules.SwapRules

/-!
# Concrete primitive denotation and quotation for native VyZX

Ordinary spider labels denote ordinary spiders. The one-wire Hadamard and nullary scalar
also use their canonical native graphs. The arity-polymorphic source interpretation extends
these two labels further; only those other arities use the already verified universal
matrix compiler. All results remain graphs in native VyZX's original constructor language.
-/

@[expose] public section

noncomputable section

namespace TensorLean.VyZXAdapter

open _root_.VyZX

/-- Canonical native primitives, with a verified universal fallback at other label arities. -/
def generator (g : Generator) (n m : ℕ) : ZX n m :=
  match g with
  | .z α => .zSpider n m α
  | .x α => .xSpider n m α
  | .hadamard =>
      if h : n = 1 ∧ m = 1 then ZX.box.cast h.1.symm h.2.symm
      else ZX.ofMatrix (matrixOfTensor (generatorTensor g n m))
  | .scalar c =>
      if h : n = 0 ∧ m = 0 then (ZX.ofConst c).cast h.1.symm h.2.symm
      else ZX.ofMatrix (matrixOfTensor (generatorTensor g n m))

theorem generator_denote (g : Generator) (n m : ℕ) :
    (generator g n m).denote = matrixOfTensor (generatorTensor g n m) := by
  cases g with
  | z α => rfl
  | x α => rfl
  | hadamard =>
      simp only [generator]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simpa only [ZX.cast_rfl, generatorTensor, matrix_semantics] using
          (congrArg matrixOfTensor hadamardTensor_one).symm
      · exact ZX.denote_ofMatrix _

  | scalar c =>
      simp only [generator]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        ext w v
        simp [generatorTensor, matrixOfTensor]
      · exact ZX.denote_ofMatrix _

theorem generator_semantics (g : Generator) (n m : ℕ) :
    semantics (generator g n m) = generatorTensor g n m :=
  congrArg tensorOfMatrix (generator_denote g n m)

theorem quote_generator (g : Generator) (n m : ℕ) :
    adapter.Quote interpretation (generator g n m) (.generator g n m) := by
  constructor
  intro v w _ _
  change (generator g n m).denote w v = _
  rw [generator_denote, eval_generator]
  rfl

theorem quote_wires (n : ℕ) :
    adapter.Quote interpretation (ZX.wires n) (.identity n) := by
  constructor
  intro v w _ _
  change (ZX.wires n).denote w v = Tensor.identity n v w
  rw [ZX.denote_wires]
  simp [Tensor.identity, Matrix.one_apply, eq_comm]

theorem quote_blockSwap (n m : ℕ) :
    adapter.Quote interpretation (ZX.blockSwap n m) (.swap n m) := by
  constructor
  intro v w _ _
  change (ZX.blockSwap n m).denote w v = Tensor.swap n m v w
  rw [ZX.denote_blockSwap]
  have h : (wireRegister (finAddFlip : Fin (n + m) ≃ Fin (m + n))).symm w =
      Tensor.append (Tensor.right w) (Tensor.left w) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [wireRegister, Tensor.append, Tensor.left, Tensor.right]
  simp [wireEquivalenceMatrix, Tensor.swap, h, eq_comm]

theorem quote_pairState (n : ℕ) :
    adapter.Quote interpretation (ZX.pairState n) (.cup n) := by
  constructor
  intro v w _ _
  change (ZX.pairState n).denote w v = Tensor.cup n v w
  rw [ZX.denote_pairState_apply]
  rfl

theorem quote_pairEffect (n : ℕ) :
    adapter.Quote interpretation (ZX.pairEffect n) (.cap n) := by
  constructor
  intro v w _ _
  change (ZX.pairEffect n).denote w v = Tensor.cap n v w
  rw [ZX.denote_pairEffect_apply]
  rfl

/-- Denote arbitrary typed finite wire equivalences by native synthesized wire graphs. -/
def permutation {n m : ℕ} (ports : Fin n ≃ Fin m) : ZX n m :=
  ZX.ofWireEquiv ports (by simpa using Fintype.card_congr ports)

theorem quote_permutation {n m : ℕ} (ports : Fin n ≃ Fin m) :
    adapter.Quote interpretation (permutation ports) (.permutation ports) := by
  constructor
  intro v w _ _
  change (permutation ports).denote w v = Tensor.permutation ports v w
  rw [permutation, ZX.denote_ofWireEquiv]
  change (if (wireRegister ports).symm w = v then (1 : ℂ) else 0) = _
  have h : (wireRegister ports).symm w = w ∘ ports := rfl
  simp only [h, Tensor.permutation, eq_comm]

/-- A complete native primitive bundle, with exact semantic certificates. -/
def primitives : DiagramAdapter.DenotationData adapter interpretation where
  identity := ZX.wires
  swap := ZX.blockSwap
  cup := ZX.pairState
  cap := ZX.pairEffect
  permutation := permutation
  generator := generator
  identity_correct := quote_wires
  swap_correct := quote_blockSwap
  cup_correct := quote_pairState
  cap_correct := quote_pairEffect
  permutation_correct := quote_permutation
  generator_correct := quote_generator

theorem quote_empty : adapter.Quote interpretation ZX.empty (.identity 0) := by
  constructor
  intro v w _ _
  simp [adapter, semantics, tensorOfMatrix, AProp.eval, Tensor.identity,
    Subsingleton.elim v w]

theorem quote_wire : adapter.Quote interpretation ZX.wire (.identity 1) := by
  constructor
  intro v w _ _
  simp [adapter, semantics, tensorOfMatrix, AProp.eval, Tensor.identity, Matrix.one_apply, eq_comm]

theorem quote_box : adapter.Quote interpretation ZX.box (.generator .hadamard 1 1) := by
  constructor
  rw [eval_generator, generatorTensor, hadamardTensor_one]
  exact Tensor.EqOn.refl _ _

theorem quote_zSpider (n m : ℕ) (α : ℝ) :
    adapter.Quote interpretation (ZX.zSpider n m α) (.generator (.z α) n m) := by
  constructor
  rw [eval_generator]
  exact Tensor.EqOn.refl _ _

theorem quote_xSpider (n m : ℕ) (α : ℝ) :
    adapter.Quote interpretation (ZX.xSpider n m α) (.generator (.x α) n m) := by
  constructor
  rw [eval_generator]
  exact Tensor.EqOn.refl _ _

theorem quote_cup : adapter.Quote interpretation ZX.cup (.cup 1) := by
  constructor
  intro v w _ _
  change (if w 0 = w 1 then (1 : ℂ) else 0) = Tensor.cup 1 v w
  simp [Tensor.cup, Tensor.identity, Tensor.left, Tensor.right, funext_iff]

theorem quote_cap : adapter.Quote interpretation ZX.cap (.cap 1) := by
  constructor
  intro v w _ _
  change (if v 0 = v 1 then (1 : ℂ) else 0) = Tensor.cap 1 v w
  simp [Tensor.cap, Tensor.identity, Tensor.left, Tensor.right, funext_iff]

theorem quote_swap : adapter.Quote interpretation ZX.swap (.swap 1 1) := by
  constructor
  intro v w hv hw
  change ZX.swap.denote w v = _
  rw [← ZX.blockSwap_one_one]
  exact (quote_blockSwap 1 1).correct v w hv hw

theorem quote_ofConst (c : ℂ) :
    adapter.Quote interpretation (ZX.ofConst c) (.generator (.scalar c) 0 0) := by
  constructor
  intro v w _ _
  change (ZX.ofConst c).denote w v = _
  rw [ZX.denote_ofConst_apply, eval_generator]
  rfl

theorem quote_cast {n m n' m' : ℕ} {d : ZX n m} {t : AProp Generator n m}
    (h : adapter.Quote interpretation d t) (hn : n = n') (hm : m = m') :
    adapter.Quote interpretation (d.cast hn hm) (t.cast hn hm) := by
  subst n'; subst m'; exact h

theorem quote_scale (c : ℂ) {n m : ℕ} {d : ZX n m} {t : AProp Generator n m}
    (h : adapter.Quote interpretation d t) :
    adapter.Quote interpretation (ZX.scale c d)
      ((AProp.stack (.generator (.scalar c) 0 0) t).cast (Nat.zero_add n) (Nat.zero_add m)) :=
  quote_cast ((quote_ofConst c).stack h) (Nat.zero_add n) (Nat.zero_add m)

/-- Multiplying a native graph by a scalar preserves the exact tensor amplitude. -/
theorem semantics_scale (c : ℂ) {n m : ℕ} (d : ZX n m) :
    semantics (ZX.scale c d) = c • semantics d := by
  unfold semantics
  rw [ZX.denote_scale]
  rfl

/-- Reify the ten native constructors; derived graph macros may use their separate quotes. -/
def reify : {n m : ℕ} → ZX n m → AProp Generator n m
  | _, _, .empty => .identity 0
  | _, _, .wire => .identity 1
  | _, _, .cup => .cup 1
  | _, _, .cap => .cap 1
  | _, _, .swap => .swap 1 1
  | _, _, .box => .generator .hadamard 1 1
  | _, _, .zSpider n m α => .generator (.z α) n m
  | _, _, .xSpider n m α => .generator (.x α) n m
  | _, _, .compose d e => .compose (reify d) (reify e)
  | _, _, .stack d e => .stack (reify d) (reify e)

/-- All native diagrams admit exact semantic quotation, by structural induction. -/
theorem quote {n m : ℕ} (d : ZX n m) : adapter.Quote interpretation d (reify d) := by
  induction d with
  | empty => exact quote_empty
  | wire => exact quote_wire
  | cup => exact quote_cup
  | cap => exact quote_cap
  | swap => exact quote_swap
  | box => exact quote_box
  | zSpider n m α => exact quote_zSpider n m α
  | xSpider n m α => exact quote_xSpider n m α
  | compose d e hd he => exact hd.compose he
  | stack d e hd he => exact hd.stack he

/-- The complete primitive compiler has the advertised tensor denotation. -/
theorem semantics_denote {n m : ℕ} (t : AProp Generator n m) :
    semantics (primitives.denote t) = AProp.eval boolDomain interpretation t :=
  (eqOn_iff_eq _ _).mp (primitives.denote_correct t).correct

/-- Native quotation followed by the independently certified compiler is an exact round trip. -/
theorem denote_reify_exact {n m : ℕ} (d : ZX n m) :
    ZX.Exact (primitives.denote (reify d)) d :=
  DiagramAdapter.equiv_of_quotes (primitives.denote_correct _) (quote d)
    (Tensor.EqOn.refl _ _)

end TensorLean.VyZXAdapter
