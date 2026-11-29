/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderRulesCrossing
public import VyZX.CoreRules.SpiderBending
public import VyZX.CoreRules.Equivalence

/-! # Partial compact wrapping and self-loop removal for spiders

A single wire can bend across any spider boundary, including empty boundaries.
Arithmetic witnesses expose every transport used by the actual compact graphs.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem cast_zSpider {n m n' m' : Nat} (α : ℝ) (hn : n = n') (hm : m = m') :
    (ZX.zSpider n m α).cast hn hm = ZX.zSpider n' m' α := by
  subst n'; subst m'; rfl

private theorem cap_top_constant (m : Nat) (b : Bool) (y : Register (0 + m)) :
    tensor capMatrix (1 : Operator m m) y (constant (2 + m) b) =
      if y = constant (0 + m) b then 1 else 0 := by
  classical
  have hcap (x : Register 0) : capMatrix x (constant 2 b) = 1 := by
    simp [capMatrix, cupMatrix, constant]
  change capMatrix (Register.splitAdd 0 m y).1 (constant 2 b) *
    (1 : Operator m m) (Register.splitAdd 0 m y).2 (constant m b) = _
  rw [hcap, one_mul, Matrix.one_apply]
  simp only [constant_split_iff, eq_iff_true_of_subsingleton, true_and]

/-- Cap absorption at the top boundary, retaining the literal empty output block. -/
theorem zSpider_cap_top (n m : Nat) (α : ℝ) :
    tensor capMatrix (1 : Operator m m) * zSpiderMatrix n (2 + m) α =
      zSpiderMatrix n (0 + m) α := by
  classical
  ext y x
  rw [mul_zSpiderMatrix, cap_top_constant, cap_top_constant]
  simp only [zSpiderMatrix]
  split_ifs <;> simp_all

namespace ZX

/-- Move one input leg over the top edge to become an output leg. -/
theorem zSpider_wrap_over_top_right (n m : Nat) (α : ℝ)
    (hn : 0 + n = n) (h : 1 + (1 + n) = 2 + n) :
    Exact (((cup.stack (wires n)).compose
      (((wire.stack (zSpider (1 + n) m α))).cast h rfl)).cast hn rfl)
      (zSpider n (1 + m) α) := by
  have hc : zSpiderMatrix 0 (1 + 1) 0 = cupMatrix := z_zero_cup
  have hf := z_crossing_fusion 1 1 n 0 m (by omega) 0 α h
  have hr : Exact ((cup.stack (wires n)).compose
      ((wire.stack (zSpider (1 + n) m α)).cast h rfl))
      (zSpider (0 + n) (1 + m) α) := by
    simpa only [Exact, denote_compose, denote_cast, denote_stack, denote_wires,
      denote_wire, denote_zSpider, denote_cup, hc, zero_add] using hf
  simpa only [cast_zSpider] using hr.cast hn rfl

/-- The cap version is the transpose of the single-wire cup wrap. -/
theorem zSpider_wrap_over_top_left (n m : Nat) (α : ℝ)
    (hm : 0 + m = m) (h : 1 + (1 + m) = 2 + m) :
    Exact ((((wire.stack (zSpider n (1 + m) α)).cast rfl h).compose
      (cap.stack (wires m))).cast rfl hm) (zSpider (1 + n) m α) := by
  have hf := (zSpider_wrap_over_top_right m n α hm h).transpose
  simpa only [Exact, denote_transpose, denote_cast, Matrix.transpose_submatrix,
    denote_compose, denote_stack, denote_wire, denote_wires, denote_zSpider,
    denote_cap, denote_cup, Matrix.transpose_mul, tensor_transpose,
    Matrix.transpose_one, zSpiderMatrix_transpose, cupMatrix_transpose] using hf

/-- Move one input leg under the bottom edge, with its trailing wire retained. -/
theorem zSpider_wrap_under_bot_left (n m : Nat) (α : ℝ)
    (hn : n + 0 = n) (h : n + (1 + 1) = (n + 1) + 1) :
    Exact ((((wires n).stack cup).cast rfl h |>.compose
      ((zSpider (n + 1) m α).stack wire)).cast hn rfl)
      (zSpider n (m + 1) α) := by
  have hc : zSpiderMatrix 0 (1 + 1) 0 = cupMatrix := z_zero_cup
  have hf := z_crossing_fusion_reverse n 1 1 0 m (by omega) 0 α h
  have hr : Exact ((((wires n).stack cup).cast rfl h).compose
      ((zSpider (n + 1) m α).stack wire)) (zSpider (n + 0) (m + 1) α) := by
    simpa only [Exact, denote_compose, denote_cast, denote_stack, denote_wires,
      denote_wire, denote_zSpider, denote_cup, hc, add_zero] using hf
  simpa only [cast_zSpider] using hr.cast hn rfl

/-- The trailing cap wrap is the transpose of the trailing cup wrap. -/
theorem zSpider_wrap_under_bot_right (n m : Nat) (α : ℝ)
    (hm : m + 0 = m) (h : m + (1 + 1) = (m + 1) + 1) :
    Exact ((((zSpider n (m + 1) α).stack wire).compose
      (((wires m).stack cap).cast h rfl)).cast rfl hm)
      (zSpider (n + 1) m α) := by
  have hf := (zSpider_wrap_under_bot_left m n α hm h).transpose
  simpa only [Exact, denote_transpose, denote_cast, Matrix.transpose_submatrix,
    denote_compose, denote_stack, denote_wire, denote_wires, denote_zSpider,
    denote_cap, denote_cup, Matrix.transpose_mul, tensor_transpose,
    Matrix.transpose_one, zSpiderMatrix_transpose, cupMatrix_transpose] using hf

/-- Closing a wire around a spider removes that internal loop with no scalar factor. -/
theorem zSpider_self_loop (n m : Nat) (α : ℝ)
    (hn : 0 + n = n) (hi : 1 + (1 + n) = 2 + n)
    (hm : 1 + (1 + m) = 2 + m) (ho : 0 + m = m) :
    Exact (((((cup.stack (wires n)).compose
      ((wire.stack (zSpider (1 + n) (1 + m) α)).cast hi rfl)).cast hn hm).compose
      (cap.stack (wires m))).cast rfl ho) (zSpider n m α) := by
  have hw := zSpider_wrap_over_top_right n (1 + m) α hn hi
  have hw' : Exact (((cup.stack (wires n)).compose
      ((wire.stack (zSpider (1 + n) (1 + m) α)).cast hi rfl)).cast hn hm)
      (zSpider n (2 + m) α) := by
    simpa only [cast_cast, cast_zSpider] using hw.cast rfl hm
  have hc : Exact ((zSpider n (2 + m) α).compose (cap.stack (wires m)))
      (zSpider n (0 + m) α) := by
    simpa only [Exact, denote_compose, denote_stack, denote_cap, denote_wires,
      denote_zSpider] using zSpider_cap_top n m α
  have hh := (hw'.compose (Exact.refl (cap.stack (wires m)))).trans hc
  simpa only [cast_zSpider] using hh.cast rfl ho

theorem xSpider_wrap_over_top_right (n m : Nat) (α : ℝ)
    (hn : 0 + n = n) (h : 1 + (1 + n) = 2 + n) :
    Exact (((cup.stack (wires n)).compose
      (((wire.stack (xSpider (1 + n) m α))).cast h rfl)).cast hn rfl)
      (xSpider n (1 + m) α) := by
  simpa only [colorSwap, colorSwap_cast, wires_colorSwap] using
    (zSpider_wrap_over_top_right n m α hn h).colorSwap

theorem xSpider_wrap_over_top_left (n m : Nat) (α : ℝ)
    (hm : 0 + m = m) (h : 1 + (1 + m) = 2 + m) :
    Exact ((((wire.stack (xSpider n (1 + m) α)).cast rfl h).compose
      (cap.stack (wires m))).cast rfl hm) (xSpider (1 + n) m α) := by
  simpa only [colorSwap, colorSwap_cast, wires_colorSwap] using
    (zSpider_wrap_over_top_left n m α hm h).colorSwap

theorem xSpider_wrap_under_bot_left (n m : Nat) (α : ℝ)
    (hn : n + 0 = n) (h : n + (1 + 1) = (n + 1) + 1) :
    Exact ((((wires n).stack cup).cast rfl h |>.compose
      ((xSpider (n + 1) m α).stack wire)).cast hn rfl)
      (xSpider n (m + 1) α) := by
  simpa only [colorSwap, colorSwap_cast, wires_colorSwap] using
    (zSpider_wrap_under_bot_left n m α hn h).colorSwap

theorem xSpider_wrap_under_bot_right (n m : Nat) (α : ℝ)
    (hm : m + 0 = m) (h : m + (1 + 1) = (m + 1) + 1) :
    Exact ((((xSpider n (m + 1) α).stack wire).compose
      (((wires m).stack cap).cast h rfl)).cast rfl hm)
      (xSpider (n + 1) m α) := by
  simpa only [colorSwap, colorSwap_cast, wires_colorSwap] using
    (zSpider_wrap_under_bot_right n m α hm h).colorSwap

theorem xSpider_self_loop (n m : Nat) (α : ℝ)
    (hn : 0 + n = n) (hi : 1 + (1 + n) = 2 + n)
    (hm : 1 + (1 + m) = 2 + m) (ho : 0 + m = m) :
    Exact (((((cup.stack (wires n)).compose
      ((wire.stack (xSpider (1 + n) (1 + m) α)).cast hi rfl)).cast hn hm).compose
      (cap.stack (wires m))).cast rfl ho) (xSpider n m α) := by
  simpa only [colorSwap, colorSwap_cast, wires_colorSwap] using
    (zSpider_self_loop n m α hn hi hm ho).colorSwap

end ZX
end VyZX
