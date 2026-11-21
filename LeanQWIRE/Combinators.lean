/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Equations

/-! # Sequential and parallel circuit repetition

These are the generic counterparts of QWIRE's `inSeqMany` and `inParMany`. Tensor powers retain
their terminal unit factor, and every parallel copy has its own linear resources.
-/

@[expose] public section

namespace LeanQWIRE

/-- Right-associated tensor power, including the empty unit register. -/
def Wire.tensorPow (w : Wire) : ℕ → Wire
  | 0 => .unit
  | n + 1 => .tensor w (w.tensorPow n)

theorem Wire.tensorPow_isQuantum {w : Wire} (hw : w.IsQuantum) (n : ℕ) :
    (w.tensorPow n).IsQuantum := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hw, ih⟩

/-- Apply an endomorphism sequentially `n` times. -/
def Circuit.inSeqMany {w : Wire} (c : Circuit w w) : ℕ → Circuit w w
  | 0 => .id w
  | n + 1 => .seq c (inSeqMany c n)

/-- Apply `n` copies to disjoint tensor factors. -/
def Circuit.inParMany {a b : Wire} (c : Circuit a b) :
    (n : ℕ) → Circuit (a.tensorPow n) (b.tensorPow n)
  | 0 => .id .unit
  | n + 1 => .par c (inParMany c n)

theorem Circuit.inSeqMany_denote {w : Wire} (c : Circuit w w) (n : ℕ) (mode : Mode) :
    (c.inSeqMany n).denote mode = (c.denote mode) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [inSeqMany, denote, ih, pow_succ]
    rfl

theorem Circuit.inSeqMany_assertionFree {w : Wire} {c : Circuit w w}
    (h : c.AssertionFree) (n : ℕ) : (c.inSeqMany n).AssertionFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h, ih⟩

theorem Circuit.inParMany_assertionFree {a b : Wire} {c : Circuit a b}
    (h : c.AssertionFree) (n : ℕ) : (c.inParMany n).AssertionFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h, ih⟩

theorem Circuit.ValidAncilla.inSeqMany {w : Wire} {c : Circuit w w}
    (h : c.ValidAncilla) (n : ℕ) : (c.inSeqMany n).ValidAncilla := by
  induction n with
  | zero => rfl
  | succ n ih => exact h.seq ih

theorem Circuit.ValidAncilla.inParMany {a b : Wire} {c : Circuit a b}
    (h : c.ValidAncilla) (n : ℕ) : (c.inParMany n).ValidAncilla := by
  induction n with
  | zero => rfl
  | succ n ih => exact h.par ih

/-- Parallel repetition respects sequential composition on arbitrary, correlated inputs. -/
theorem Circuit.inParMany_seq {a b c : Wire} (f : Circuit a b) (g : Circuit b c)
    (n : ℕ) (mode : Mode) :
    ((f.seq g).inParMany n).denote mode =
      ((f.inParMany n).seq (g.inParMany n)).denote mode := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [inParMany, denote] at ih ⊢
    rw [ih, MatrixMap.kron_comp_distrib]
    rfl

/-- Consume every wire in a block by dynamic lifting. Quantum wires are measured first.
The remaining linear context is passed to the selected continuation exactly once. -/
def Circuit.liftMany : (w rest output : Wire) →
    (w.Basis → Circuit rest output) → Circuit (.tensor w rest) output
  | .unit, rest, _, f => .seq (.relabel (.unitLeft rest)) (f ())
  | .bit, _, _, f => .lift (f false) (f true)
  | .qubit, rest, _, f => .seq (.par (.gate .measure) (.id rest)) (.lift (f false) (f true))
  | .tensor a b, rest, output, f =>
      .seq (.relabel (.assoc a b rest))
        (liftMany a (.tensor b rest) output (fun x => liftMany b rest output (fun y => f (x, y))))

theorem Circuit.liftMany_assertionFree (w rest output : Wire)
    (f : w.Basis → Circuit rest output) (h : ∀ x, (f x).AssertionFree) :
    (liftMany w rest output f).AssertionFree := by
  induction w generalizing rest with
  | unit => exact ⟨trivial, h ()⟩
  | bit => exact ⟨h false, h true⟩
  | qubit => exact ⟨⟨trivial, trivial⟩, h false, h true⟩
  | tensor a b iha ihb => exact ⟨trivial, iha _ _ (fun x => ihb _ _ (fun y => h (x, y)))⟩

theorem Circuit.liftMany_valid (w rest output : Wire)
    (f : w.Basis → Circuit rest output) (h : ∀ x, (f x).ValidAncilla) :
    (liftMany w rest output f).ValidAncilla := by
  induction w generalizing rest with
  | unit => exact (validAncilla_of_assertionFree (.relabel (.unitLeft rest)) trivial).seq (h ())
  | bit => exact (h false).lift (h true)
  | qubit => exact (validAncilla_of_assertionFree
      (.par (.gate .measure) (.id rest)) ⟨trivial, trivial⟩).seq ((h false).lift (h true))
  | tensor a b iha ihb =>
    exact (validAncilla_of_assertionFree (.relabel (.assoc a b rest)) trivial).seq
      (iha _ _ (fun x => ihb _ _ (fun y => h (x, y))))

/-- Every branch is weighted by its original diagonal block; no branch is renormalized. -/
theorem Circuit.liftMany_denote (w rest output : Wire)
    (f : w.Basis → Circuit rest output) (mode : Mode) :
    (liftMany w rest output f).denote mode =
      ∑ x : w.Basis, ((f x).denote mode).comp
        (MatrixMap.submatrix ℂ (fun r : rest.Basis => (x, r))) := by
  induction w generalizing rest with
  | unit =>
    simp only [liftMany, denote, Fintype.sum_unique]
    rfl
  | bit => simp [liftMany, denote, add_comm]
  | qubit =>
    have hm (value : Bool) :
        (MatrixMap.submatrix ℂ (fun r : rest.Basis => (value, r))).comp
          (MatrixMap.measureBasis.kron (LinearMap.id : MatrixMap rest.Basis rest.Basis ℂ)) =
        MatrixMap.submatrix ℂ (fun r : rest.Basis => (value, r)) := by
      ext ρ i j
      cases value <;>
        simp [MatrixMap.kron_def, MatrixMap.submatrix, MatrixMap.measureBasis_apply,
          Matrix.single, ite_and]
    simp only [liftMany, denote, Gate.denote, LinearMap.add_comp, LinearMap.comp_assoc,
      hm, Fintype.sum_bool]
    exact add_comm _ _
  | tensor a b iha ihb =>
    simp only [liftMany, denote, iha, ihb, Fintype.sum_prod_type]
    ext ρ i j
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, Matrix.sum_apply]
    rfl

end LeanQWIRE
