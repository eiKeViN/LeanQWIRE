/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Circuit
public import Cslib.Foundations.Syntax.Context

/-! # Typed circuit contexts

Uses CSLib's heterogeneous single-hole-context interface. These contexts support replacing a
subcircuit in sequential, tensor and dynamically lifted positions.
-/

@[expose] public section

namespace LeanQWIRE

/-- A circuit with one typed hole from `i` to `o`. -/
inductive CircuitContext (i o : Wire) : Wire → Wire → Type where
  | hole : CircuitContext i o i o
  | seqLeft {a b c} (K : CircuitContext i o a b) (d : Circuit b c) : CircuitContext i o a c
  | seqRight {a b c} (f : Circuit a b) (K : CircuitContext i o b c) : CircuitContext i o a c
  | parLeft {a b c d} (K : CircuitContext i o a b) (r : Circuit c d) :
      CircuitContext i o (.tensor a c) (.tensor b d)
  | parRight {a b c d} (l : Circuit a b) (K : CircuitContext i o c d) :
      CircuitContext i o (.tensor a c) (.tensor b d)
  | liftZero {a b} (K : CircuitContext i o a b) (one : Circuit a b) :
      CircuitContext i o (.tensor .bit a) b
  | liftOne {a b} (zero : Circuit a b) (K : CircuitContext i o a b) :
      CircuitContext i o (.tensor .bit a) b

/-- Fill the hole without changing its wire interface. -/
def CircuitContext.fill {i o a b} (K : CircuitContext i o a b) (c : Circuit i o) :
    Circuit a b :=
  match K with
  | .hole => c
  | .seqLeft K d => (K.fill c).seq d
  | .seqRight d K => d.seq (K.fill c)
  | .parLeft K d => (K.fill c).par d
  | .parRight d K => d.par (K.fill c)
  | .liftZero K d => .lift (K.fill c) d
  | .liftOne d K => .lift d (K.fill c)

instance {i o a b : Wire} : Cslib.HasHContext (Circuit a b) (Circuit i o) where
  Context := CircuitContext i o a b
  fill := CircuitContext.fill

/-- Denotationally equal subcircuits are interchangeable in every typed context. -/
theorem CircuitContext.denote_fill_congr {i o a b : Wire}
    (K : CircuitContext i o a b) (mode : Mode) {c d : Circuit i o}
    (h : c.denote mode = d.denote mode) :
    (K.fill c).denote mode = (K.fill d).denote mode := by
  induction K <;> simp_all [fill, Circuit.denote]

end LeanQWIRE
