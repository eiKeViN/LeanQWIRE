/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.RoutingGrowth

/-! # Source routing clients in fresh contexts -/

@[expose] public section
namespace VyZXTests
open VyZX

theorem arbitrary_phase_swap_pullthrough (α : ℝ) :
    (((ZX.zSpider 1 1 α).stack ZX.wire).compose ZX.swap).denote =
      (ZX.swap.compose (ZX.wire.stack (ZX.zSpider 1 1 α))).denote :=
  ZX.swap_pullthrough _ _

theorem actual_three_wire_braid :
    (((ZX.headSwap 1).compose ZX.swap.liftTail).compose (ZX.headSwap 1)).denote =
      ((ZX.swap.liftTail.compose (ZX.headSwap 1)).compose ZX.swap.liftTail).denote :=
  ZX.swap_braid

theorem zero_width_routing_transpose :
    (ZX.topToBottom 0).transpose.denote = (ZX.bottomToTop 0).denote :=
  ZX.topToBottom_transpose 0

theorem two_wire_outer_transpose :
    (ZX.outerSwap 2).transpose.denote = (ZX.outerSwap 2).denote :=
  ZX.outerSwap_transpose 2

theorem three_wire_reversal_transpose :
    (ZX.reverseWires 3).transpose.denote = (ZX.reverseWires 3).denote :=
  ZX.reverseWires_transpose 3

/-- A source graph growth equation follows from the public forward-map equation. -/
theorem source_routing_growth_client (n : Nat) :
    (ZX.topToBottom (n + 2)).denote =
      ((ZX.headSwap n).compose (ZX.topToBottom (n + 1)).liftTail).denote := by
  rw [ZX.denote_topToBottom, ZX.denote_compose,
    ZX.denote_liftTail _ _ (ZX.denote_topToBottom (n + 1)),
    ZX.denote_headSwap, ← wirePermutationMatrix_mul]
  congr 1
  rw [finRotate_grow_left, mul_inv_rev]
  rfl

theorem source_two_wire_growth :
    (ZX.topToBottom 2).denote =
      ((ZX.headSwap 0).compose (ZX.topToBottom 1).liftTail).denote :=
  source_routing_growth_client 0

theorem source_three_wire_growth :
    (ZX.topToBottom 3).denote =
      ((ZX.headSwap 1).compose (ZX.topToBottom 2).liftTail).denote :=
  source_routing_growth_client 1

end VyZXTests
