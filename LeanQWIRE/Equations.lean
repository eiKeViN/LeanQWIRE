/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Ancilla

/-! # Compositional circuit equations

All equations hold on arbitrary matrices. Classical-input restrictions are unnecessary for this
algebraic API, and tensor factors retain their explicit association.
-/

@[expose] public section

namespace LeanQWIRE.Circuit

variable {a b c d e f : Wire} (mode : Mode)

@[simp] theorem id_seq (x : Circuit a b) : (seq (.id a) x).denote mode = x.denote mode := rfl
@[simp] theorem seq_id (x : Circuit a b) : (seq x (.id b)).denote mode = x.denote mode := rfl

theorem seq_assoc (x : Circuit a b) (y : Circuit b c) (z : Circuit c d) :
    (seq (seq x y) z).denote mode = (seq x (seq y z)).denote mode := rfl

theorem seq_congr {x x' : Circuit a b} {y y' : Circuit b c}
    (hx : x.Equiv mode x') (hy : y.Equiv mode y') : (seq x y).Equiv mode (seq x' y') := by
  simp only [Equiv, denote] at hx hy ⊢
  rw [hx, hy]

theorem par_congr {x x' : Circuit a b} {y y' : Circuit c d}
    (hx : x.Equiv mode x') (hy : y.Equiv mode y') : (par x y).Equiv mode (par x' y') := by
  simp only [Equiv, denote] at hx hy ⊢
  rw [hx, hy]

theorem lift_congr {x x' y y' : Circuit a b}
    (hx : x.Equiv mode x') (hy : y.Equiv mode y') : (lift x y).Equiv mode (lift x' y') := by
  simp only [Equiv, denote] at hx hy ⊢
  rw [hx, hy]

/-- Independent tensor computations commute with sequential composition. -/
theorem par_seq (x : Circuit a b) (y : Circuit b c) (z : Circuit d e) (t : Circuit e f) :
    (seq (par x z) (par y t)).denote mode = (par (seq x y) (seq z t)).denote mode := by
  exact (MatrixMap.kron_comp_distrib (x.denote mode) (y.denote mode)
    (z.denote mode) (t.denote mode)).symm

@[simp] theorem par_id (a b : Wire) :
    (par (.id a) (.id b)).denote mode = (id (.tensor a b)).denote mode :=
  MatrixMap.kron_id_id

theorem relabel_trans (e : WireIso a b) (f : WireIso b c) :
    (seq (.relabel e) (.relabel f)).denote mode = (relabel (e.trans f)).denote mode := by
  ext ρ i j
  rfl

@[simp] theorem relabel_inverse (e : WireIso a b) :
    (seq (.relabel e) (.relabel e.symm)).denote mode = (id a).denote mode := by
  ext ρ i j
  simp [denote, WireIso.basis, MatrixMap.submatrix]

/-- Dynamic branches can each carry a valid cleanup certificate. -/
theorem ValidAncilla.lift {x y : Circuit a b} (hx : x.ValidAncilla) (hy : y.ValidAncilla) :
    (lift x y).ValidAncilla := by
  simp only [ValidAncilla, denote] at hx hy ⊢
  rw [hx, hy]

/-- Forgetting a measured qubit is exactly a safe qubit assertion. -/
theorem measure_discard (value : Bool) :
    (seq (.gate .measure) (.gate .discard)).denote mode =
      (gate (.assert value)).denote .safe := MatrixMap.traceToUnit_comp_measureBasis

end LeanQWIRE.Circuit
