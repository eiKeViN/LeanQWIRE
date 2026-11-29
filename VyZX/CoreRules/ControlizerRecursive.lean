/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ControlizerBase

/-! # Recursive controlizers for all spiders and all ZX diagrams

The recursion follows spider growth and the source graph grammar. Both columns
retain their exact normalization, including nullary spiders and empty boundaries.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
namespace ZX
set_option backward.isDefEq.respectTransparency false

private theorem cast_red {n m n' m' : Nat} (α : ℝ) (hn : n=n') (hm : m=m') :
    (xSpider n m α).cast hn hm = xSpider n' m' α := by subst n'; subst m'; rfl

/-- The source's input-growing recursion, including its one-leg base. -/
theorem xSuccZeroControlizer_correct (r : Nat) (β : ℝ) :
    IsControlized (xSpider (r+1) 0 β) (xSuccZeroControlizer r β) := by
  induction r with
  | zero => exact xOneZeroControlizer_correct β
  | succ r ih =>
    have hi : IsControlized (xSpider (1+r) 0 β)
        ((xSuccZeroControlizer r β).cast rfl (by omega)) := by
      simpa only [cast_red] using ih.cast (show r+1=1+r by omega) rfl
    have ht := stackControlizer_correct (xSpider 2 1 0) (wires r)
      xTwoOneControlizer (nWireControlizer r) xTwoOneControlizer_correct
      (nWireControlizer_correct r)
    have hc := composeControlizer_correct
      ((xSpider 2 1 0).stack (wires r)) (xSpider (1+r) 0 β)
      (stackControlizer xTwoOneControlizer (nWireControlizer r))
      ((xSuccZeroControlizer r β).cast rfl (by omega)) ht hi
    have hg := hc.of_exact (x_grow_top_left r 0 β)
    simpa only [cast_red, xSuccZeroControlizer] using
      hg.cast (show 2+r=(r+1)+1 by omega) rfl

/-- The source's output-growing recursion, with arbitrary real spider phase. -/
theorem xZeroSuccControlizer_correct (r : Nat) (β : ℝ) :
    IsControlized (xSpider 0 (r+1) β) (xZeroSuccControlizer r β) := by
  induction r with
  | zero => exact xZeroOneControlizer_correct β
  | succ r ih =>
    have ht := stackControlizer_correct (xSpider 1 2 0) (wires r)
      xOneTwoControlizer (nWireControlizer r) xOneTwoControlizer_correct
      (nWireControlizer_correct r)
    have ht' := ht.cast (show 1+r=r+1 by omega) (show 2+r=r+2 by omega)
    have hc := composeControlizer_correct (xSpider 0 (r+1) β)
      (((xSpider 1 2 0).stack (wires r)).cast (by omega) (by omega))
      (xZeroSuccControlizer r β)
      ((stackControlizer xOneTwoControlizer (nWireControlizer r)).cast rfl (by omega)) ih ht'
    apply hc.of_exact
    have hg := (x_grow_top_right 0 r β).cast rfl (show 2+r=r+2 by omega)
    rw [← cast_compose (xSpider 0 (1+r) β) ((xSpider 1 2 0).stack (wires r))
      rfl (show 1+r=r+1 by omega) (show 2+r=r+2 by omega)] at hg
    simpa only [cast_red] using hg

/-- The nullary state is obtained by composing the two one-leg seeds. -/
theorem xStateControlizer_correct (r : Nat) (β : ℝ) :
    IsControlized (xSpider 0 r β)
      ((xStateControlizer r β).cast rfl (Nat.zero_add r).symm) := by
  cases r with
  | zero =>
    have h := composeControlizer_correct (xSpider 0 1 β) (xSpider 1 0 0)
      (xZeroOneControlizer β) (xOneZeroControlizer 0)
      (xZeroOneControlizer_correct β) (xOneZeroControlizer_correct 0)
    apply h.of_exact
    simpa only [add_zero] using x_absolute_fusion 0 1 0 (by omega) β 0
  | succ r =>
    simpa only [xStateControlizer, cast_cast, cast_rfl] using
      xZeroSuccControlizer_correct r β

/-- Every rectangular red spider has the prescribed controlled Choi columns. -/
theorem xControlizer_correct (n m : Nat) (β : ℝ) :
    IsControlized (xSpider n m β) (xControlizer n m β) := by
  let h := Nat.zero_add (n+m)
  have hs : Exact (xSpider 0 (n+m) β).procToState
      ((xSpider 0 (n+m) β).cast rfl h.symm) := by
    simpa only [cast_cast, cast_rfl] using
      (procToState_state (xSpider 0 (n+m) β)).cast rfl h.symm
  have hp : Exact (xSpider n m β).procToState (xSpider 0 (n+m) β) :=
    xSpider_procToState n m β
  apply isControlized_of_eq_procToState (xSpider 0 (n+m) β) (xSpider n m β) h
    ((xStateControlizer (n+m) β).cast rfl h.symm) (xControlizer n m β)
    (hs.trans (hp.cast rfl h.symm).symm) (Exact.refl _)
  exact xStateControlizer_correct (n+m) β

/-- The green compiler inserts the source Hadamard controlizers on both boundaries. -/
theorem zControlizer_correct (n m : Nat) (β : ℝ) :
    IsControlized (zSpider n m β) (zControlizer n m β) := by
  have hn := nStack1Controlizer_correct box boxControlizer boxControlizer_correct n
  have hm := nStack1Controlizer_correct box boxControlizer boxControlizer_correct m
  have hx := xControlizer_correct n m β
  have hi := composeControlizer_correct (box.nStack1 n) (xSpider n m β)
    (nStack1Controlizer boxControlizer n) (xControlizer n m β) hn hx
  have ho := composeControlizer_correct ((box.nStack1 n).compose (xSpider n m β))
    (box.nStack1 m)
    (composeControlizer (nStack1Controlizer boxControlizer n) (xControlizer n m β))
    (nStack1Controlizer boxControlizer m) hi hm
  exact ho.of_exact (zSpider_to_xSpider n m β).symm

/-- Structural correctness of the actual recursive compiler on the original grammar. -/
theorem controlizer_correct {n m : Nat} (d : ZX n m) : IsControlized d (controlizer d) := by
  induction d with
  | empty => exact emptyControlizer_correct
  | cup => exact cupControlizer_correct
  | cap => exact capControlizer_correct
  | swap => exact swapControlizer_correct
  | wire => exact wireControlizer_correct
  | box => exact boxControlizer_correct
  | xSpider n m β => exact xControlizer_correct n m β
  | zSpider n m β => exact zControlizer_correct n m β
  | stack d e hd he => exact stackControlizer_correct d e _ _ hd he
  | compose d e hd he => exact composeControlizer_correct d e _ _ hd he

theorem controlizer_state_zero {n m : Nat} (d : ZX n m) :
    Exact (state0.compose (controlizer d)) (uniformState (n+m)) :=
  (controlizer_correct d).1

theorem controlizer_state_one {n m : Nat} (d : ZX n m) :
    Exact (state1.compose (controlizer d))
      (scale ((Real.sqrt 2 : ℂ)^(n+m)) d.procToState) :=
  (controlizer_correct d).2

/-- The inverse-normalized source decoding equation holds for every graph. -/
theorem controlizer_decode {n m : Nat} (d : ZX n m) :
    Exact d (scale ((Real.sqrt 2 : ℂ)⁻¹^(n+m))
      ((state1.compose (controlizer d)).stateToProc)) :=
  ((isControlized_iff_source d (controlizer d)).mp (controlizer_correct d)).2

/-- Exact process equality induces exact controlizer equality, with no projective quotient. -/
theorem controlizer_congr {n m : Nat} {d e : ZX n m} (h : Exact d e) :
    Exact (controlizer d) (controlizer e) := by
  apply exact_of_state0_state1
  · exact (controlizer_state_zero d).trans (controlizer_state_zero e).symm
  · exact (controlizer_state_one d).trans
      ((h.procToState.scale _).trans (controlizer_state_one e).symm)

end ZX
end VyZX
