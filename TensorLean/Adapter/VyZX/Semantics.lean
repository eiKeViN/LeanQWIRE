/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Adapter
public import TensorLean.Adapter.VyZX.Indexing
public import VyZX.CoreData.Proportional
public import VyZX.CoreRules.SpiderRules
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exact reflective VyZX tensor semantics

The concrete client relation is exact amplitude equality, equivalent to source
`proportional_by_1`. The converse from client relation to tensor equality is proved here,
but is not required by the generic adapter interface. Labels retain the source's
arity-polymorphic Hadamard and scalar behavior.
-/

@[expose] public section

noncomputable section

namespace TensorLean.VyZXAdapter

/-- Native ZX denotation interpreted with input-first tensor arguments. -/
def semantics {n m : ℕ} (d : _root_.VyZX.ZX n m) : Tensor Bool ℂ n m :=
  tensorOfMatrix d.denote

@[simp] theorem matrix_semantics {n m : ℕ} (d : _root_.VyZX.ZX n m) :
    matrixOfTensor (semantics d) = d.denote := rfl

theorem semantics_compose {n m k : ℕ} (d : _root_.VyZX.ZX n m)
    (e : _root_.VyZX.ZX m k) :
    semantics (d.compose e) = Tensor.compose boolDomain (semantics d) (semantics e) :=
  tensorOfMatrix_mul _ _

theorem semantics_stack {n m p q : ℕ} (d : _root_.VyZX.ZX n m)
    (e : _root_.VyZX.ZX p q) : semantics (d.stack e) = Tensor.stack (semantics d) (semantics e) :=
  rfl

theorem semantics_transpose {n m : ℕ} (d : _root_.VyZX.ZX n m) :
    semantics d.transpose = (semantics d).transpose := by
  unfold semantics tensorOfMatrix
  rw [_root_.VyZX.ZX.denote_transpose]
  rfl

theorem semantics_cast {n m n' m' : ℕ} (d : _root_.VyZX.ZX n m)
    (hn : n = n') (hm : m = m') :
    semantics (d.cast hn hm) = fun v w => semantics d
      (v ∘ Fin.cast hn) (w ∘ Fin.cast hm) := by
  subst n'; subst m'; rfl

theorem exact_iff_semanticEq {n m : ℕ} (d e : _root_.VyZX.ZX n m) :
    _root_.VyZX.ZX.Exact d e ↔ Tensor.EqOn boolDomain (semantics d) (semantics e) :=
  (eqOn_iff_matrix_eq _ _).symm

/-- The exact, scalar-sensitive native client, with all required preservation and reflection. -/
def adapter : DiagramAdapter (R := ℂ) boolDomain _root_.VyZX.ZX where
  setoid _ _ :=
    { r := _root_.VyZX.ZX.Exact
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ }
  compose := _root_.VyZX.ZX.compose
  stack := _root_.VyZX.ZX.stack
  compose_congr := by
    intro n m k x x' y y' hx hy
    change y.denote * x.denote = y'.denote * x'.denote
    rw [hx, hy]
  stack_congr := by
    intro n m p q x x' y y' hx hy
    change _root_.VyZX.tensor x.denote y.denote = _root_.VyZX.tensor x'.denote y'.denote
    rw [hx, hy]
  interpret := semantics
  reflect h := (exact_iff_semanticEq _ _).mpr h
  interpret_compose d e := by rw [semantics_compose]; exact Tensor.EqOn.refl _ _
  interpret_stack d e := Tensor.EqOn.refl _ _

@[simp] theorem adapter_rel {n m : ℕ} (d e : _root_.VyZX.ZX n m) :
    adapter.Rel d e ↔ _root_.VyZX.ZX.Exact d e := Iff.rfl

/-- Explicit labels replacing the source option/sum encoding without dropping its cases. -/
inductive Generator where
  | hadamard
  | z (phase : ℝ)
  | x (phase : ℝ)
  | scalar (value : ℂ)

/-- The source Hadamard is bent to every arity whose total number of ports is two. -/
def hadamardTensor (n m : ℕ) : Tensor Bool ℂ n m := fun v w =>
  if h : n + m = 2 then
    _root_.VyZX.hadamard
      (Tensor.append v w (Fin.cast h.symm (0 : Fin 2)))
      (Tensor.append v w (Fin.cast h.symm (1 : Fin 2)))
  else 0

@[simp] theorem hadamardTensor_of_ne {n m : ℕ} (h : n + m ≠ 2) :
    hadamardTensor n m = 0 := by ext v w; simp [hadamardTensor, h]

theorem hadamardTensor_one :
    hadamardTensor 1 1 = semantics _root_.VyZX.ZX.box := by
  ext v w
  change _root_.VyZX.hadamard (v 0) (w 0) = _root_.VyZX.hadamards 1 w v
  rw [_root_.VyZX.hadamards_one]
  exact _root_.VyZX.hadamard_symm _ _

/-- Arity-polymorphic generator semantics. Scalars are constant at every arity. -/
def generatorTensor : Generator → (n m : ℕ) → Tensor Bool ℂ n m
  | .hadamard, n, m => hadamardTensor n m
  | .z α, n, m => tensorOfMatrix (_root_.VyZX.zSpiderMatrix n m α)
  | .x α, n, m => tensorOfMatrix (_root_.VyZX.xSpiderMatrix n m α)
  | .scalar c, _, _ => fun _ _ => c

/-- Ordered-list interpretation used by graph and APROP semantics. -/
def interpretation (g : Generator) (xs ys : List Bool) : ℂ :=
  generatorTensor g xs.length ys.length xs.get ys.get

theorem generatorTensor_cast (g : Generator) {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (v : Boundary Bool n) (w : Boundary Bool m) :
    generatorTensor g n m v w = generatorTensor g n' m'
      (v ∘ Fin.cast hn.symm) (w ∘ Fin.cast hm.symm) := by
  subst n'; subst m'; rfl

@[simp] theorem interpretation_ofFn (g : Generator) {n m : ℕ}
    (v : Boundary Bool n) (w : Boundary Bool m) :
    interpretation g (List.ofFn v) (List.ofFn w) = generatorTensor g n m v w := by
  unfold interpretation
  rw [generatorTensor_cast g List.length_ofFn List.length_ofFn]
  congr 1 <;> funext i <;> simp

@[simp] theorem eval_generator (g : Generator) (n m : ℕ) :
    AProp.eval boolDomain interpretation (.generator g n m) = generatorTensor g n m := by
  ext v w
  exact interpretation_ofFn g v w

/-- Native phase equality is precisely the source integer-period relation modulo 2π. -/
theorem phase_eq_iff (α β : ℝ) :
    _root_.VyZX.phase α = _root_.VyZX.phase β ↔
      ∃ k : ℤ, α = β + (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨k, ?_⟩
    simpa [_root_.VyZX.phase] using congrArg Complex.im hk
  · rintro ⟨k, rfl⟩
    exact _root_.VyZX.phase_int_two_pi β k

/-- A semantic key retains colors and scalars while quotienting angles by their period. -/
def Generator.key : Generator → Option ((Bool × ℂ) ⊕ ℂ)
  | .hadamard => none
  | .z α => some (.inl (false, _root_.VyZX.phase α))
  | .x α => some (.inl (true, _root_.VyZX.phase α))
  | .scalar c => some (.inr c)

def generatorSetoid : Setoid Generator where
  r g h := g.key = h.key
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem generatorTensor_congr {g h : Generator} (related : generatorSetoid.r g h)
    (n m : ℕ) : generatorTensor g n m = generatorTensor h n m := by
  change g.key = h.key at related
  cases g <;> cases h <;> simp [Generator.key] at related
  all_goals try subst_vars
  all_goals try rfl
  · exact congrArg tensorOfMatrix (_root_.VyZX.zSpider_phase_congr n m related)
  · exact congrArg tensorOfMatrix (_root_.VyZX.xSpider_phase_congr n m related)

theorem interpretation_congr {g h : Generator} (related : generatorSetoid.r g h)
    (xs ys : List Bool) : interpretation g xs ys = interpretation h xs ys :=
  congrFun (congrFun (generatorTensor_congr related xs.length ys.length) xs.get) ys.get

end TensorLean.VyZXAdapter
