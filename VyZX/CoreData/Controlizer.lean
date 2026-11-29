/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Choi
public import VyZX.CoreData.States
public import VyZX.CoreData.Gadgets
public import VyZX.CoreData.Triangle

/-! # Controlizers as recursive graphs in the ten-constructor ZX language

A controlizer has a prescribed uniform zero column. Its one column is the input-first
Choi state multiplied by `sqrt 2` to the total boundary width. Neither column is an
extra syntax constructor. Composition contracts compact pairs and corrects the
internal width by `(1/2)^m`; stacking synthesizes the four-block wire shuffle.

The finite Hadamard and red-spider seeds follow the source graphs. Empty uses the
semantically identical zero-phase green effect. Cup/cap reuse the compiled wire
controlizer, since their Choi vectors agree; swap follows from two wire controlizers
and an output-only swap. These adapters retain both exact columns.
-/
@[expose] public section
namespace VyZX.ZX

/-- The prescribed zero branch of a controlled state. -/
def IsControlledState {n : Nat} (c : ZX 1 n) : Prop :=
  Exact (state0.compose c) (uniformState n)

/-- A scalar controlled effect has exactly the two values `1` and `z`. -/
def IsControlledScalar (z : ℂ) (c : ZX 1 0) : Prop :=
  Exact (state0.compose c) empty ∧ Exact (state1.compose c) (scale z empty)

/-- Both exact columns, including the source's essential total-width normalization. -/
def IsControlized {n m : Nat} (d : ZX n m) (c : ZX 1 (n+m)) : Prop :=
  IsControlledState c ∧
    Exact (state1.compose c) (scale ((Real.sqrt 2 : ℂ)^(n+m)) d.procToState)

/-- Connect the middle two state blocks with an actual compact effect. -/
def controlizerContraction (n m k : Nat) : ZX ((n+m)+(m+k)) (n+k) :=
  (((wires n).stack (pairEffect m)).stack (wires k)).cast (by omega) (by omega)

noncomputable def composeControlizer {n m k : Nat}
    (c₀ : ZX 1 (n+m)) (c₁ : ZX 1 (m+k)) : ZX 1 (n+k) :=
  scale ((1/2 : ℂ)^m)
    (((zSpider 1 2 0).compose (c₀.stack c₁)).compose (controlizerContraction n m k))

noncomputable def stackControlizer {n m k l : Nat}
    (c₀ : ZX 1 (n+m)) (c₁ : ZX 1 (k+l)) : ZX 1 ((n+k)+(m+l)) :=
  ((zSpider 1 2 0).compose (c₀.stack c₁)).compose
    (ofWireEquiv (pairShuffleEquiv n m k l) (by omega))

noncomputable def controlledHalf : ZX 1 0 :=
  scalarHalf.stack (triangle.compose (zSpider 1 0 0))

noncomputable def halfControlizer : ZX 1 (0+0) :=
  (scalarInvSqrt2.stack scalarInvSqrt2).stack (triangle.compose (zSpider 1 0 0))

noncomputable def twoControlizer : ZX 1 (0+0) :=
  triangleLeft.compose (zSpider 1 0 0)

noncomputable def emptyControlizer : ZX 1 (0+0) := zSpider 1 0 0

noncomputable def boxControlizer : ZX 1 (1+1) :=
  (zSpider 1 2 0).compose
    (((((xSpider 1 2 Real.pi).compose
      ((zSpider 1 0 (-(Real.pi/4))).stack (zSpider 1 0 (Real.pi/4)))).compose
        (zSpider 0 0 0)).stack
      (((xSpider 1 2 Real.pi).compose
        ((((triangleLeft.compose (zSpider 1 2 0)).compose
          (wire.stack triangleLeft)).stack wire))).compose
            (wire.stack ((zSpider 2 1 0).compose box)))))

noncomputable def wireControlizer : ZX 1 (1+1) :=
  composeControlizer boxControlizer boxControlizer

noncomputable def cupcapControlizer : ZX 1 2 := wireControlizer

noncomputable def swapControlizer : ZX 1 (2+2) :=
  (stackControlizer wireControlizer wireControlizer).compose ((wires 2).stack swap)

noncomputable def xOneZeroControlizer (β : ℝ) : ZX 1 (1+0) :=
  (zSpider 1 2 0).compose
    ((triangleLeft.compose (zSpider 1 0 0)).stack
      (((xSpider 1 1 Real.pi).compose triangleLeft).compose (xSpider 1 1 β)))

noncomputable def xOneTwoControlizer : ZX 1 (1+2) :=
  (zSpider 1 2 0).compose
    (((triangleLeft.compose (zSpider 1 0 0)).compose (zSpider 0 0 0)).stack
      (triangle.compose (xSpider 1 3 Real.pi)))

noncomputable def nStackControlizer {n m : Nat} (c : ZX 1 (n+m)) :
    (r : Nat) → ZX 1 (r*n+r*m)
  | 0 => emptyControlizer.cast rfl
      (congrArg₂ (·+·) (Nat.zero_mul n).symm (Nat.zero_mul m).symm)
  | r+1 => (stackControlizer c (nStackControlizer c r)).cast rfl
      (by simp only [Nat.succ_mul]; omega)

noncomputable def nStack1Controlizer (c : ZX 1 (1+1)) : (r : Nat) → ZX 1 (r+r)
  | 0 => emptyControlizer
  | r+1 => (stackControlizer c (nStack1Controlizer c r)).cast rfl (by omega)

noncomputable def nWireControlizer (n : Nat) : ZX 1 (n+n) :=
  nStack1Controlizer wireControlizer n

noncomputable def xTwoOneControlizer : ZX 1 (2+1) := xOneTwoControlizer
noncomputable def xZeroOneControlizer (β : ℝ) : ZX 1 (0+1) := xOneZeroControlizer β

noncomputable def xSuccZeroControlizer : (r : Nat) → ℝ → ZX 1 ((r+1)+0)
  | 0, β => xOneZeroControlizer β
  | r+1, β => (composeControlizer (n:=2+r) (m:=1+r) (k:=0)
      (stackControlizer xTwoOneControlizer (nWireControlizer r))
      ((xSuccZeroControlizer r β).cast rfl (by omega))).cast rfl (by omega)

noncomputable def xZeroSuccControlizer : (r : Nat) → ℝ → ZX 1 (0+(r+1))
  | 0, β => xZeroOneControlizer β
  | r+1, β => composeControlizer (n:=0) (m:=r+1) (k:=r+2)
      (xZeroSuccControlizer r β)
      ((stackControlizer xOneTwoControlizer (nWireControlizer r)).cast rfl (by omega))

noncomputable def xStateControlizer : (r : Nat) → ℝ → ZX 1 r
  | 0, β => composeControlizer (n:=0) (m:=1) (k:=0)
      (xZeroOneControlizer β) (xOneZeroControlizer 0)
  | r+1, β => (xZeroSuccControlizer r β).cast rfl (by omega)

noncomputable def xControlizer (n m : Nat) (β : ℝ) : ZX 1 (n+m) :=
  xStateControlizer (n+m) β

noncomputable def zControlizer (n m : Nat) (β : ℝ) : ZX 1 (n+m) :=
  composeControlizer (n:=n) (m:=m) (k:=m)
    (composeControlizer (n:=n) (m:=n) (k:=m)
      (nStack1Controlizer boxControlizer n) (xControlizer n m β))
    (nStack1Controlizer boxControlizer m)

/-- Structural recursion on the actual source grammar, including arbitrary real-angle spiders. -/
noncomputable def controlizer {n m : Nat} : (d : ZX n m) → ZX 1 (n+m)
  | .empty => emptyControlizer
  | .cup => cupcapControlizer
  | .cap => cupcapControlizer
  | .swap => swapControlizer
  | .wire => wireControlizer
  | .box => boxControlizer
  | .xSpider n m β => xControlizer n m β
  | .zSpider n m β => zControlizer n m β
  | .stack d e => stackControlizer (controlizer d) (controlizer e)
  | .compose d e => composeControlizer (controlizer d) (controlizer e)

end VyZX.ZX
