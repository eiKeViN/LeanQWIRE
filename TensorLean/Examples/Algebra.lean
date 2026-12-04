/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Theory
public import TensorLean.Tensor.Monoidal
import TensorLean.Tactic

/-!
# Typed algebraic example helpers

The source Frobenius and Hopf examples share the same tensor-product monoid and comonoid
constructions. These lemmas establish their structural rearrangements once, for arbitrary
generator labels and a supplied generated scalar theory. The assumed algebraic equations
are explicit premises; no extra equations are inserted into a signature.
-/

@[expose] public section

namespace TensorLean.Examples.Algebra

open TensorLean

variable {G A : Type*} [DecidableEq A]

/-- A typed structural identity, used while elaborating compound arities. -/
def wire (n : ℕ) : AProp G n n := .identity n
/-- A typed structural swap. -/
def crossing (n m : ℕ) : AProp G (n + m) (m + n) := .swap n m

/-- A one-wire multiplication occurrence. -/
def mul (g : G) : AProp G 2 1 := .generator g 2 1

/-- A one-wire unit occurrence. -/
def unit (g : G) : AProp G 0 1 := .generator g 0 1

/-- A one-wire comultiplication occurrence. -/
def comul (g : G) : AProp G 1 2 := .generator g 1 2

/-- A one-wire counit occurrence. -/
def counit (g : G) : AProp G 1 0 := .generator g 1 0

/-- Cross the middle two wires before applying two independent multiplications. -/
def mul2 (g : G) : AProp G 4 2 :=
  .compose (.stack (.stack (wire 1) (crossing 1 1)) (wire 1))
    (.stack (mul g) (mul g))

/-- Two independent units. -/
def unit2 (g : G) : AProp G 0 2 := .stack (unit g) (unit g)

/-- Apply two comultiplications and cross their middle two outputs. -/
def comul2 (g : G) : AProp G 2 4 :=
  .compose (.stack (comul g) (comul g))
    (.stack (.stack (wire 1) (crossing 1 1)) (wire 1))

/-- Two independent counits. -/
def counit2 (g : G) : AProp G 2 0 := .stack (counit g) (counit g)

/-- Group three pairs into the first and second coordinates of each pair. -/
def groupPairs : AProp G 6 6 :=
  .permutation (((Equiv.swap (1 : Fin 6) 2).trans (Equiv.swap 3 4)).trans (Equiv.swap 2 3))

/-- Undo the grouping of three pairs. -/
def ungroupPairs : AProp G 6 6 :=
  .permutation (((Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 3 4)).trans (Equiv.swap 1 2))

section Structural

variable {R : Type*} [CommSemiring R] (d : Domain A) (hd : d.WellFormed)
  (I : G → List A → List A → R)
include hd

/-- Right-associated doubled multiplication groups into two independent components. -/
theorem mul2_right_coherence (g : G) : AProp.SemanticEq d I
    (.compose (AProp.stack (n := 2) (m := 2) (p := 4) (q := 2) (wire 2) (mul2 g)) (mul2 g))
    (.compose groupPairs (.stack
      (.compose (AProp.stack (n := 1) (m := 1) (p := 2) (q := 1) (wire 1) (mul g)) (mul g))
      (.compose (AProp.stack (n := 1) (m := 1) (p := 2) (q := 1) (wire 1) (mul g)) (mul g)))) := by
  tensor_smc

/-- Right-associated doubled comultiplication groups into two independent components. -/
theorem comul2_right_coherence (g : G) : AProp.SemanticEq d I
    (.compose (comul2 g) (.stack (wire 2) (comul2 g)))
    (.compose (.stack (.compose (comul g) (.stack (wire 1) (comul g)))
      (.compose (comul g) (.stack (wire 1) (comul g)))) ungroupPairs) := by
  tensor_smc

end Structural

variable (d : Domain A) (hd : d.WellFormed) (sig : Theory.Signature G)

/-- Associativity of sequential syntax holds in every generated scalar theory. -/
theorem comp_assoc {n m k p : ℕ} (f : AProp G n m) (g : AProp G m k)
    (h : AProp G k p) :
    Theory.Equivalent d sig (.compose (.compose f g) h) (.compose f (.compose g h)) := by
  apply (Theory.equivalent_iff_semanticEq d sig _ _).mpr
  intro v w _ _
  exact congrFun (congrFun (Tensor.compose_assoc d
    (AProp.eval d (Theory.interpretation d sig) f)
    (AProp.eval d (Theory.interpretation d sig) g)
    (AProp.eval d (Theory.interpretation d sig) h)) v) w

include hd

/-- The typed identity removes a left sequential unit on supported boundaries. -/
theorem id_comp {n m : ℕ} (f : AProp G n m) :
    Theory.Equivalent d sig (.compose (wire n) f) f := by
  apply (Theory.equivalent_iff_semanticEq d sig _ _).mpr
  exact Tensor.identity_comp d hd (AProp.eval d (Theory.interpretation d sig) f)

/-- The typed identity removes a right sequential unit on supported boundaries. -/
theorem comp_id {n m : ℕ} (f : AProp G n m) :
    Theory.Equivalent d sig (.compose f (wire m)) f := by
  apply (Theory.equivalent_iff_semanticEq d sig _ _).mpr
  exact Tensor.comp_identity d hd (AProp.eval d (Theory.interpretation d sig) f)

/-- Sequential composition distributes over two independent tensor components. -/
theorem compose_stack {n m p q k l : ℕ}
    (f : AProp G n m) (g : AProp G p q) (f' : AProp G m k) (g' : AProp G q l) :
    Theory.Equivalent d sig (.compose (.stack f g) (.stack f' g'))
      (.stack (.compose f f') (.compose g g')) := by
  apply (Theory.equivalent_iff_semanticEq d sig _ _).mpr
  intro v w _ _
  exact congrFun (congrFun (Tensor.compose_stack d hd
    (AProp.eval d (Theory.interpretation d sig) f)
    (AProp.eval d (Theory.interpretation d sig) g)
    (AProp.eval d (Theory.interpretation d sig) f')
    (AProp.eval d (Theory.interpretation d sig) g')) v) w

omit hd

/-- Stacked identity diagrams equal the identity of the concatenated object. -/
theorem stack_id (n m : ℕ) :
    Theory.Equivalent d sig (.stack (wire n) (wire m)) (wire (n + m)) := by
  apply (Theory.equivalent_iff_semanticEq d sig _ _).mpr
  intro v w _ _
  exact congrFun (congrFun (Tensor.stack_identity n m) v) w

include hd

/-- Tensor-product multiplication inherits associativity from the original multiplication. -/
theorem mul2_assoc (g : G)
    (associative : Theory.Equivalent d sig
      (.compose (.stack (mul g) (wire 1)) (mul g))
      (.compose (AProp.stack (n := 1) (m := 1) (p := 2) (q := 1) (wire 1) (mul g)) (mul g))) :
    Theory.Equivalent d sig
      (.compose (.stack (mul2 g) (wire 2)) (mul2 g))
      (.compose (AProp.stack (n := 2) (m := 2) (p := 4) (q := 2) (wire 2) (mul2 g)) (mul2 g)) := by
  let first : AProp G 3 1 := .compose (.stack (mul g) (wire 1)) (mul g)
  let second : AProp G 3 1 := .compose (AProp.stack (n := 1) (m := 1) (p := 2) (q := 1) (wire 1) (mul g)) (mul g)
  apply Theory.Equivalent.trans (s := .compose groupPairs (.stack first first))
  · tensor_smc
  apply Theory.Equivalent.trans (s := .compose groupPairs (.stack second second))
  · exact (Theory.Equivalent.refl groupPairs).compose (associative.stack associative)
  · apply (Theory.equivalent_iff_semanticEq d sig _ _).mpr
    exact (mul2_right_coherence d hd (Theory.interpretation d sig) g).symm

/-- Two independent units satisfy the left unit law for tensor-product multiplication. -/
theorem unit2_left (gm gu : G)
    (unital : Theory.Equivalent d sig
      (.compose (.stack (unit gu) (wire 1)) (mul gm)) (wire 1)) :
    Theory.Equivalent d sig
      (.compose (.stack (unit2 gu) (wire 2)) (mul2 gm)) (wire 2) := by
  apply Theory.Equivalent.trans (s := .stack _ _)
    (hsu := (unital.stack unital).trans (stack_id d sig 1 1))
  tensor_smc

/-- Two independent units satisfy the right unit law for tensor-product multiplication. -/
theorem unit2_right (gm gu : G)
    (unital : Theory.Equivalent d sig
      (.compose (.stack (wire 1) (unit gu)) (mul gm)) (wire 1)) :
    Theory.Equivalent d sig
      (.compose (.stack (wire 2) (unit2 gu)) (mul2 gm)) (wire 2) := by
  apply Theory.Equivalent.trans (s := .stack _ _)
    (hsu := (unital.stack unital).trans (stack_id d sig 1 1))
  tensor_smc

/-- Tensor-product comultiplication inherits coassociativity. -/
theorem comul2_assoc (g : G)
    (coassociative : Theory.Equivalent d sig
      (.compose (comul g) (.stack (comul g) (wire 1)))
      (.compose (comul g) (.stack (wire 1) (comul g)))) :
    Theory.Equivalent d sig
      (.compose (comul2 g) (.stack (comul2 g) (wire 2)))
      (.compose (comul2 g) (.stack (wire 2) (comul2 g))) := by
  let first : AProp G 1 3 := .compose (comul g) (.stack (comul g) (wire 1))
  let second : AProp G 1 3 := .compose (comul g) (.stack (wire 1) (comul g))
  apply Theory.Equivalent.trans (s := .compose (.stack first first) ungroupPairs)
  · tensor_smc
  apply Theory.Equivalent.trans (s := .compose (.stack second second) ungroupPairs)
  · exact (coassociative.stack coassociative).compose (Theory.Equivalent.refl ungroupPairs)
  · apply (Theory.equivalent_iff_semanticEq d sig _ _).mpr
    exact (comul2_right_coherence d hd (Theory.interpretation d sig) g).symm

/-- Two independent counits satisfy the left counit law. -/
theorem counit2_left (gn gv : G)
    (counital : Theory.Equivalent d sig
      (.compose (comul gn) (.stack (counit gv) (wire 1))) (wire 1)) :
    Theory.Equivalent d sig
      (.compose (comul2 gn) (.stack (counit2 gv) (wire 2))) (wire 2) := by
  apply Theory.Equivalent.trans (s := .stack _ _)
    (hsu := (counital.stack counital).trans (stack_id d sig 1 1))
  tensor_smc

/-- Two independent counits satisfy the right counit law. -/
theorem counit2_right (gn gv : G)
    (counital : Theory.Equivalent d sig
      (.compose (comul gn) (.stack (wire 1) (counit gv))) (wire 1)) :
    Theory.Equivalent d sig
      (.compose (comul2 gn) (.stack (wire 2) (counit2 gv))) (wire 2) := by
  apply Theory.Equivalent.trans (s := .stack _ _)
    (hsu := (counital.stack counital).trans (stack_id d sig 1 1))
  tensor_smc

end TensorLean.Examples.Algebra
