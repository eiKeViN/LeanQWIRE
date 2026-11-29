/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ControlizerComposition
public import VyZX.CoreRules.ControlizerTransport
public import VyZX.CoreRules.ControlizerSeeds
public import VyZX.CoreRules.SpiderRulesDerived
public import VyZX.CoreRules.SpiderGeometry
public import VyZX.CoreRules.SpiderStatesDuality
public import VyZX.CoreRules.RepeatRules
public import VyZX.CoreRules.Equivalence

/-! # Correctness of the recursive controlizer compiler -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ZX

private theorem cast_xSpider {n m n' m' : Nat} (α : ℝ) (hn : n=n') (hm : m=m') :
    (xSpider n m α).cast hn hm = xSpider n' m' α := by subst n'; subst m'; rfl

theorem wireControlizer_correct : IsControlized wire wireControlizer := by
  exact (composeControlizer_correct box box boxControlizer boxControlizer
    boxControlizer_correct boxControlizer_correct).of_exact box_compose

private theorem wire_choi_cup : Exact wire.procToState cup := by
  ext y x
  simp [denote_procToState_apply, cupMatrix, Matrix.one_apply, funext_iff,
    Fin.forall_fin_succ, eq_comm]
  rfl

theorem cupControlizer_correct : IsControlized cup cupcapControlizer := by
  apply isControlized_of_eq_procToState wire cup (by decide)
    wireControlizer cupcapControlizer _ (Exact.refl _) wireControlizer_correct
  simpa only [cast_rfl] using wire_choi_cup.trans (procToState_state cup).symm

theorem capControlizer_correct : IsControlized cap cupcapControlizer := by
  apply isControlized_of_eq_procToState wire cap (by decide)
    wireControlizer cupcapControlizer _ (Exact.refl _) wireControlizer_correct
  simpa only [cast_rfl] using wire_choi_cup.trans (procToState_effect cap).symm

theorem swapControlizer_correct : IsControlized swap swapControlizer := by
  have h := (stackControlizer_correct wire wire wireControlizer wireControlizer
    wireControlizer_correct wireControlizer_correct).post_permutation swap swapWires (by rfl)
  apply h.of_exact
  simp only [Exact, denote_compose, denote_stack, denote_wire, tensor_one, Matrix.mul_one]

theorem nStackControlizer_correct {n m : Nat} (d : ZX n m) (c : ZX 1 (n+m))
    (h : IsControlized d c) (r : Nat) : IsControlized (d.nStack r) (nStackControlizer c r) := by
  induction r with
  | zero =>
      simpa only [nStack_zero, nStackControlizer] using
        emptyControlizer_correct.cast (Nat.zero_mul n).symm (Nat.zero_mul m).symm
  | succ r ih =>
      simpa only [nStack_succ, nStackControlizer] using
        (stackControlizer_correct d (d.nStack r) c (nStackControlizer c r) h ih).cast
          (repeatWidth r n) (repeatWidth r m)

theorem nStack1Controlizer_correct (d : ZX 1 1) (c : ZX 1 (1+1))
    (h : IsControlized d c) (r : Nat) : IsControlized (d.nStack1 r) (nStack1Controlizer c r) := by
  induction r with
  | zero => exact emptyControlizer_correct
  | succ r ih =>
      simpa only [nStack1_succ, nStack1Controlizer] using
        (stackControlizer_correct d (d.nStack1 r) c (nStack1Controlizer c r) h ih).cast
          (Nat.add_comm 1 r) (Nat.add_comm 1 r)

theorem nWireControlizer_correct (n : Nat) : IsControlized (wires n) (nWireControlizer n) := by
  exact (nStack1Controlizer_correct wire wireControlizer wireControlizer_correct n).of_exact
    (by simp only [Exact, denote_nStack1_wire, denote_wires])

theorem xTwoOneControlizer_correct : IsControlized (xSpider 2 1 0) xTwoOneControlizer := by
  apply isControlized_of_eq_procToState (xSpider 1 2 0) (xSpider 2 1 0) (by decide)
    xOneTwoControlizer xTwoOneControlizer _ (Exact.refl _) xOneTwoControlizer_correct
  simp only [Exact, cast_rfl, xSpider_procToState]

theorem xZeroOneControlizer_correct (β : ℝ) :
    IsControlized (xSpider 0 1 β) (xZeroOneControlizer β) := by
  apply isControlized_of_eq_procToState (xSpider 1 0 β) (xSpider 0 1 β) (by decide)
    (xOneZeroControlizer β) (xZeroOneControlizer β) _ (Exact.refl _) (xOneZeroControlizer_correct β)
  simp only [Exact, cast_rfl, xSpider_procToState]

end ZX
end VyZX
