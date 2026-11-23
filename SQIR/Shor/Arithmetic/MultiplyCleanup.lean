/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.SwapWords
public import SQIR.Shor.Arithmetic.ModularInverse

/-! # Clean modular multiplication from actual multiply-accumulate circuits

The first circuit computes Cx into a zero accumulator. Physical pairwise SWAPs
exchange the live words. The structural inverse of multiplication by the
Euclidean inverse then removes the original x without measuring or discarding it.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

def computeSwapUncompute (n : Nat) (forward backward : Reversible.Circuit (total n)) :
    Reversible.Circuit (total n) :=
  .seq forward (.seq (swapData n) backward.inverse)

theorem valid_computeSwapUncompute (n : Nat) (forward backward : Reversible.Circuit (total n))
    (hf : forward.Valid) (hb : backward.Valid) : (computeSwapUncompute n forward backward).Valid :=
  ⟨hf,valid_swapData n,(Reversible.Circuit.valid_inverse backward).mpr hb⟩

@[simp] theorem nativeBound_computeSwapUncompute (n : Nat)
    (forward backward : Reversible.Circuit (total n)) :
    (computeSwapUncompute n forward backward).nativeBound =
      forward.nativeBound+3*n+backward.nativeBound := by
  simp only [computeSwapUncompute,Reversible.Circuit.nativeBound,
    nativeBound_swapData,Reversible.Circuit.nativeBound_inverse]
  omega

/-- Clean scratch is obtained by proved structural inversion of actual gates. -/
theorem eval_computeSwapUncompute {n N C x : Nat}
    (hN : 1<N) (hwidth : N<2^n) (hC : C.Coprime N) (hx : x<N)
    (forward backward : Reversible.Circuit (total n)) (hback : backward.Valid)
    (hforward : ∀ t, t<N → forward.eval (halfState n t 0)=halfState n t ((C*t)%N))
    (hbackward : ∀ t, t<N → backward.eval (halfState n t 0)=
      halfState n t ((inverseMod C N*t)%N)) :
    (computeSwapUncompute n forward backward).eval (halfState n x 0)=
      halfState n ((C*x)%N) 0 := by
  let y := (C*x)%N
  have hy : y<N := Nat.mod_lt _ (by omega)
  have hcleanup : backward.eval (halfState n y 0)=halfState n y x := by
    rw [hbackward y hy]
    rw [inverseMod_mul_mod_cancel hN hC hx]
  change backward.inverse.eval ((swapData n).eval (forward.eval (halfState n x 0)))=_
  rw [hforward x hx,eval_swapData_halfState (hx.trans hwidth) (hy.trans hwidth)]
  rw [←hcleanup,Reversible.Circuit.eval_inverse backward hback]

end SQIR.Shor.Arithmetic.Modular
