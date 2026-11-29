/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.ScalarGenerators
public import VyZX.CoreRules.Structure
public import SQIR.UnitarySem.Basic

/-! # Gate graphs in the original ZX grammar

The source CNOT graphs carry amplitude `1 / √2`. The normalized graph adds the
explicit derived √2 scalar graph. The source ZXZ Hadamard carries phase `exp(iπ/4)`.
-/
@[expose] public section
namespace VyZX
open SQIR

/-- Forward-control CNOT on the two explicitly ordered Boolean coordinates. -/
def cnotBits : Equiv.Perm (Register 2) := Register.cnot 0 1 (by decide)

/-- Reverse-control CNOT, with coordinate one controlling coordinate zero. -/
def cnotReverseBits : Equiv.Perm (Register 2) := Register.cnot 1 0 (by decide)

noncomputable def cnotMatrix : Operator 2 2 := (Matrix.unitaryPerm cnotBits).val
noncomputable def cnotReverseMatrix : Operator 2 2 := (Matrix.unitaryPerm cnotReverseBits).val

namespace ZX
noncomputable def zGate : ZX 1 1 := .zSpider 1 1 Real.pi
noncomputable def xGate : ZX 1 1 := .xSpider 1 1 Real.pi
noncomputable def rzGate (α : ℝ) : ZX 1 1 := .zSpider 1 1 α
noncomputable def sourceHadamard : ZX 1 1 :=
  ((ZX.zSpider 1 1 (Real.pi / 2)).compose (ZX.xSpider 1 1 (Real.pi / 2))).compose
    (ZX.zSpider 1 1 (Real.pi / 2))

def cnotRaw : ZX 2 2 :=
  ((ZX.zSpider 1 2 0).stack ZX.wire).compose (ZX.wire.stack (ZX.xSpider 2 1 0))

def cnotRRaw : ZX 2 2 :=
  (ZX.wire.stack (ZX.xSpider 1 2 0)).compose ((ZX.zSpider 2 1 0).stack ZX.wire)

def cnotReverseRaw : ZX 2 2 :=
  (ZX.wire.stack (ZX.zSpider 1 2 0)).compose ((ZX.xSpider 2 1 0).stack ZX.wire)

def cnotReverseRRaw : ZX 2 2 :=
  ((ZX.xSpider 1 2 0).stack ZX.wire).compose (ZX.wire.stack (ZX.zSpider 2 1 0))

def cnotHadamardReverseRaw : ZX 2 2 :=
  ((ZX.box.stack ZX.box).compose cnotRaw).compose (ZX.box.stack ZX.box)

/-- Normalization uses a fixed finite scalar graph, not arbitrary scalar synthesis. -/
noncomputable def cnotNormalized : ZX 2 2 :=
  (scalarSqrt2.stack cnotRaw).cast (Nat.zero_add 2) (Nat.zero_add 2)

noncomputable def cnotReverseNormalized : ZX 2 2 :=
  (scalarSqrt2.stack cnotReverseRaw).cast (Nat.zero_add 2) (Nat.zero_add 2)

def threeCnotRaw : ZX 2 2 := (cnotRaw.compose cnotReverseRaw).compose cnotRaw
noncomputable def threeCnotNormalized : ZX 2 2 :=
  (cnotNormalized.compose cnotReverseNormalized).compose cnotNormalized
end ZX
end VyZX
