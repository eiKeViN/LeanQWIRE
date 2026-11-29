/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ControlizerContracts
public import VyZX.CoreRules.Equivalence

/-! # Boundary and permutation transport for exact controlizers -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ZX

theorem IsControlized.cast {n m n' m' : Nat} {d : ZX n m} {c : ZX 1 (n+m)}
    (h : IsControlized d c) (hn : n=n') (hm : m=m') :
    IsControlized (d.cast hn hm) (c.cast rfl (congrArg₂ (·+·) hn hm)) := by
  apply (isControlized_cast _ _ hn hm).mpr
  simpa only [cast_cast, cast_rfl] using h

theorem IsControlized.of_exact {n m : Nat} {d d' : ZX n m} {c : ZX 1 (n+m)}
    (h : IsControlized d c) (hd : Exact d d') : IsControlized d' c :=
  (isControlized_congr hd (Exact.refl c)).mp h

/-- Applying a permutation to just the process outputs preserves the uniform branch. -/
theorem IsControlized.post_permutation {n m : Nat} {d : ZX n m} {c : ZX 1 (n+m)}
    (h : IsControlized d c) (p : ZX m m) (e : Equiv.Perm (Fin m))
    (hp : p.denote = wireEquivalenceMatrix e) :
    IsControlized (d.compose p) (c.compose ((wires n).stack p)) := by
  rcases h with ⟨h₀,h₁⟩
  constructor
  · change (state0.compose (c.compose ((wires n).stack p))).denote = _
    simp only [denote_compose, denote_stack, denote_wires, Matrix.mul_assoc]
    rw [show c.denote * state0.denote = (uniformState (n+m)).denote from h₀]
    ext y x
    rw [Matrix.mul_apply, ← (Register.splitAdd n m).symm.sum_comp]
    simp [Fintype.sum_prod_type, tensor_apply, denote_uniformState, Matrix.one_apply,
      hp, wireEquivalenceMatrix, mul_ite]
  · change (state1.compose (c.compose ((wires n).stack p))).denote = _
    simp only [denote_compose, denote_stack, denote_wires, Matrix.mul_assoc]
    rw [show c.denote * state1.denote =
      (scale ((Real.sqrt 2 : ℂ)^(n+m)) d.procToState).denote from h₁]
    rw [denote_scale, denote_scale, denote_procToState, denote_procToState,
      denote_compose, Matrix.mul_smul]
    congr 1
    simpa only [Matrix.transpose_one, Matrix.mul_one] using
      tensor_mul_vectorize p.denote d.denote (1 : Operator n n)

end ZX
end VyZX
