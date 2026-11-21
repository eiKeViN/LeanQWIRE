/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Gate

/-! # Typed block circuits

Sequential and parallel composition consume entire input blocks exactly once. `lift` consumes a
classical bit and selects a continuation while retaining the remaining input block.
-/

@[expose] public section

namespace LeanQWIRE

/-- A typed circuit core with explicit tensor structure and classical dynamic lifting. -/
inductive Circuit : Wire → Wire → Type where
  | id (w : Wire) : Circuit w w
  | relabel {a b : Wire} (e : WireIso a b) : Circuit a b
  | gate {a b : Wire} (g : Gate a b) : Circuit a b
  | seq {a b c : Wire} (first : Circuit a b) (second : Circuit b c) : Circuit a c
  | par {a b c d : Wire} (left : Circuit a b) (right : Circuit c d) :
      Circuit (.tensor a c) (.tensor b d)
  | lift {a b : Wire} (zero one : Circuit a b) : Circuit (.tensor .bit a) b

/-- Circuit semantics sums unnormalized branch outputs. -/
noncomputable def Circuit.denote (mode : Mode) : {a b : Wire} → Circuit a b →
    MatrixMap a.Basis b.Basis ℂ
  | _, _, .id _ => LinearMap.id
  | _, _, .relabel e => MatrixMap.submatrix ℂ e.basis.symm
  | _, _, .gate g => g.denote mode
  | _, _, .seq c d => (d.denote mode).comp (c.denote mode)
  | _, _, .par c d => (c.denote mode).kron (d.denote mode)
  | _, _, .lift c d =>
    (c.denote mode).comp (MatrixMap.submatrix ℂ (fun x => (false, x))) +
    (d.denote mode).comp (MatrixMap.submatrix ℂ (fun x => (true, x)))

/-- Semantic equality of circuits, for a specified assertion interpretation. -/
def Circuit.Equiv (mode : Mode) {a b : Wire} (c d : Circuit a b) : Prop :=
  c.denote mode = d.denote mode

noncomputable def Circuit.semanticSetoid (mode : Mode) (a b : Wire) : Setoid (Circuit a b) where
  r := Circuit.Equiv mode
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- A syntactic certificate that no ancilla assertions occur. -/
def Circuit.AssertionFree : {a b : Wire} → Circuit a b → Prop
  | _, _, .id _ => True
  | _, _, .relabel _ => True
  | _, _, .gate g => g.AssertionFree
  | _, _, .seq c d => c.AssertionFree ∧ d.AssertionFree
  | _, _, .par c d => c.AssertionFree ∧ d.AssertionFree
  | _, _, .lift c d => c.AssertionFree ∧ d.AssertionFree

end LeanQWIRE
