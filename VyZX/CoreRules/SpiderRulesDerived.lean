/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderRules

/-! # Graph forms of spider splitting, growth and phase rotation

Every equation holds for arbitrary external widths, including empty boundaries.
Red equations are obtained by the semantic color-exchange operation.
-/
@[expose] public section
namespace VyZX.ZX

/-- Fuse a spider with a larger spider while keeping right-hand spectator wires. -/
theorem z_dominated_top_right (n k q m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact (((zSpider n k α).stack (wires q)).compose (zSpider (k + q) m β))
      (zSpider (n + q) m (α + β)) := by
  simpa only [Exact, denote_compose, denote_stack, denote_zSpider, denote_wires] using
    zSpider_dominated_right n k q m hk α β

theorem z_dominated_bot_right (q n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact (((wires q).stack (zSpider n k α)).compose (zSpider (q + k) m β))
      (zSpider (q + n) m (α + β)) := by
  simpa only [Exact, denote_compose, denote_stack, denote_zSpider, denote_wires] using
    zSpider_dominated_left q n k m hk α β

theorem z_dominated_top_left (n k q m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact ((zSpider m (k + q) β).compose ((zSpider k n α).stack (wires q)))
      (zSpider m (n + q) (α + β)) := by
  simpa only [Exact, denote_transpose, denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, zSpiderMatrix_transpose] using
    (z_dominated_top_right n k q m hk α β).transpose

theorem z_dominated_bot_left (q n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact ((zSpider m (q + k) β).compose ((wires q).stack (zSpider k n α)))
      (zSpider m (q + n) (α + β)) := by
  simpa only [Exact, denote_transpose, denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, zSpiderMatrix_transpose] using
    (z_dominated_bot_right q n k m hk α β).transpose

theorem z_add_right (n m o : Nat) (α β γ : ℝ) :
    Exact ((zSpider n 2 β).compose ((zSpider 1 m α).stack (zSpider 1 o γ)))
      (zSpider n (m + o) (α + β + γ)) := zSpider_add_right n m o α β γ

theorem z_add_left (n m o : Nat) (α β γ : ℝ) :
    Exact (((zSpider n 1 α).stack (zSpider m 1 γ)).compose (zSpider 2 o β))
      (zSpider (n + m) o (α + β + γ)) := zSpider_add_left n m o α β γ

theorem z_add_right_zero (n m o : Nat) (α : ℝ) :
    Exact ((zSpider n 2 α).compose ((zSpider 1 m 0).stack (zSpider 1 o 0)))
      (zSpider n (m + o) α) := by simpa using z_add_right n m o 0 α 0

theorem z_add_left_zero (n m o : Nat) (α : ℝ) :
    Exact (((zSpider n 1 0).stack (zSpider m 1 0)).compose (zSpider 2 o α))
      (zSpider (n + m) o α) := by simpa using z_add_left n m o 0 α 0

theorem z_grow_top_left (n m : Nat) (α : ℝ) :
    Exact (((zSpider 2 1 0).stack (wires n)).compose (zSpider (1 + n) m α))
      (zSpider (2 + n) m α) := by
  simpa using z_dominated_top_right 2 1 n m (by omega) 0 α

theorem z_grow_top_right (n m : Nat) (α : ℝ) :
    Exact ((zSpider n (1 + m) α).compose ((zSpider 1 2 0).stack (wires m)))
      (zSpider n (2 + m) α) := by
  simpa only [Exact, denote_transpose, denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, zSpiderMatrix_transpose] using (z_grow_top_left m n α).transpose

theorem z_grow_bot_left (q n m : Nat) (α : ℝ) :
    Exact (((wires q).stack (zSpider n 1 0)).compose (zSpider (q + 1) m α))
      (zSpider (q + n) m α) := by
  simpa using z_dominated_bot_right q n 1 m (by omega) 0 α

theorem z_grow_bot_right (n m q : Nat) (α : ℝ) :
    Exact ((zSpider n (q + 1) α).compose ((wires q).stack (zSpider 1 m 0)))
      (zSpider n (q + m) α) := by
  simpa only [Exact, denote_transpose, denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, zSpiderMatrix_transpose] using (z_grow_bot_left q m n α).transpose

theorem z_rot_left (n m : Nat) (α β : ℝ) :
    Exact (((zSpider 1 1 α).stack (wires n)).compose (zSpider (1 + n) m β))
      (zSpider (1 + n) m (α + β)) :=
  z_dominated_top_right 1 1 n m (by omega) α β

theorem z_rot_right (n m : Nat) (α β : ℝ) :
    Exact ((zSpider n (1 + m) α).compose ((zSpider 1 1 β).stack (wires m)))
      (zSpider n (1 + m) (α + β)) := by
  simpa only [Exact, denote_transpose, denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, zSpiderMatrix_transpose, add_comm β α] using (z_rot_left m n β α).transpose

theorem z_rot_passthrough (α β : ℝ) :
    Exact (((zSpider 1 1 α).stack (wires 1)).compose (zSpider 2 1 β))
      ((zSpider 2 1 β).compose (zSpider 1 1 α)) := by
  exact (z_rot_left 1 1 α β).trans (by simpa [add_comm] using
    (z_absolute_fusion 2 1 1 (by omega) β α).symm)

theorem z_appendix_left (n m : Nat) (α β : ℝ) :
    Exact (((zSpider 0 1 α).stack (wires n)).compose (zSpider (1 + n) m β))
      (zSpider (0 + n) m (α + β)) :=
  z_dominated_top_right 0 1 n m (by omega) α β

theorem z_appendix_right (n m : Nat) (α β : ℝ) :
    Exact ((zSpider n (1 + m) β).compose ((zSpider 1 0 α).stack (wires m)))
      (zSpider n (0 + m) (α + β)) := by
  simpa only [Exact, denote_transpose, denote_compose, denote_stack, denote_zSpider, denote_wires, Matrix.transpose_mul, tensor_transpose, Matrix.transpose_one, zSpiderMatrix_transpose] using (z_appendix_left m n α β).transpose

theorem x_dominated_top_right (n k q m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact (((xSpider n k α).stack (wires q)).compose (xSpider (k + q) m β))
      (xSpider (n + q) m (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_dominated_top_right n k q m hk α β).colorSwap

theorem x_dominated_bot_right (q n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact (((wires q).stack (xSpider n k α)).compose (xSpider (q + k) m β))
      (xSpider (q + n) m (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_dominated_bot_right q n k m hk α β).colorSwap

theorem x_dominated_top_left (n k q m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact ((xSpider m (k + q) β).compose ((xSpider k n α).stack (wires q)))
      (xSpider m (n + q) (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_dominated_top_left n k q m hk α β).colorSwap

theorem x_dominated_bot_left (q n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact ((xSpider m (q + k) β).compose ((wires q).stack (xSpider k n α)))
      (xSpider m (q + n) (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_dominated_bot_left q n k m hk α β).colorSwap

theorem x_add_right (n m o : Nat) (α β γ : ℝ) :
    Exact ((xSpider n 2 β).compose ((xSpider 1 m α).stack (xSpider 1 o γ)))
      (xSpider n (m + o) (α + β + γ)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_add_right n m o α β γ).colorSwap

theorem x_add_left (n m o : Nat) (α β γ : ℝ) :
    Exact (((xSpider n 1 α).stack (xSpider m 1 γ)).compose (xSpider 2 o β))
      (xSpider (n + m) o (α + β + γ)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_add_left n m o α β γ).colorSwap

theorem x_add_right_zero (n m o : Nat) (α : ℝ) :
    Exact ((xSpider n 2 α).compose ((xSpider 1 m 0).stack (xSpider 1 o 0)))
      (xSpider n (m + o) α) := by
  simpa only [colorSwap, wires_colorSwap] using (z_add_right_zero n m o α).colorSwap

theorem x_add_left_zero (n m o : Nat) (α : ℝ) :
    Exact (((xSpider n 1 0).stack (xSpider m 1 0)).compose (xSpider 2 o α))
      (xSpider (n + m) o α) := by
  simpa only [colorSwap, wires_colorSwap] using (z_add_left_zero n m o α).colorSwap

theorem x_grow_top_left (n m : Nat) (α : ℝ) :
    Exact (((xSpider 2 1 0).stack (wires n)).compose (xSpider (1 + n) m α))
      (xSpider (2 + n) m α) := by
  simpa only [colorSwap, wires_colorSwap] using (z_grow_top_left n m α).colorSwap

theorem x_grow_top_right (n m : Nat) (α : ℝ) :
    Exact ((xSpider n (1 + m) α).compose ((xSpider 1 2 0).stack (wires m)))
      (xSpider n (2 + m) α) := by
  simpa only [colorSwap, wires_colorSwap] using (z_grow_top_right n m α).colorSwap

theorem x_grow_bot_left (q n m : Nat) (α : ℝ) :
    Exact (((wires q).stack (xSpider n 1 0)).compose (xSpider (q + 1) m α))
      (xSpider (q + n) m α) := by
  simpa only [colorSwap, wires_colorSwap] using (z_grow_bot_left q n m α).colorSwap

theorem x_grow_bot_right (n m q : Nat) (α : ℝ) :
    Exact ((xSpider n (q + 1) α).compose ((wires q).stack (xSpider 1 m 0)))
      (xSpider n (q + m) α) := by
  simpa only [colorSwap, wires_colorSwap] using (z_grow_bot_right n m q α).colorSwap

theorem x_rot_left (n m : Nat) (α β : ℝ) :
    Exact (((xSpider 1 1 α).stack (wires n)).compose (xSpider (1 + n) m β))
      (xSpider (1 + n) m (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_rot_left n m α β).colorSwap

theorem x_rot_right (n m : Nat) (α β : ℝ) :
    Exact ((xSpider n (1 + m) α).compose ((xSpider 1 1 β).stack (wires m)))
      (xSpider n (1 + m) (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_rot_right n m α β).colorSwap

theorem x_rot_passthrough (α β : ℝ) :
    Exact (((xSpider 1 1 α).stack (wires 1)).compose (xSpider 2 1 β))
      ((xSpider 2 1 β).compose (xSpider 1 1 α)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_rot_passthrough α β).colorSwap

theorem x_appendix_left (n m : Nat) (α β : ℝ) :
    Exact (((xSpider 0 1 α).stack (wires n)).compose (xSpider (1 + n) m β))
      (xSpider (0 + n) m (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_appendix_left n m α β).colorSwap

theorem x_appendix_right (n m : Nat) (α β : ℝ) :
    Exact ((xSpider n (1 + m) β).compose ((xSpider 1 0 α).stack (wires m)))
      (xSpider n (0 + m) (α + β)) := by
  simpa only [colorSwap, wires_colorSwap] using (z_appendix_right n m α β).colorSwap

end VyZX.ZX
