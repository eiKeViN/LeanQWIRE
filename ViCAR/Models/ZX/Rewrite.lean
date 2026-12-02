/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Tactic.Bridge
public import ViCAR.Models.ZX.Structure

/-!
# Recognizing the concrete ZX stack in categorical rewriting

The source operation `ZX.stack` determines the selected tensor in either scalar
policy. This consumer adapter exposes that choice to the generic quotient bridge;
the foundational tactic does not depend on ZX or choose a global tensor instance.
-/

@[expose] public section

namespace ViCAR.ZXModel

open VyZX

/-- Interpret concrete parallel diagrams using their selected stack tensor. -/
@[vicar_transport] theorem quotientMap_stack (mode : Mode)
    {n m p q : Nat} (f : ZX n m) (g : ZX p q) :
    (data mode).quotientMap (f.stack g) =
      (monoidal mode).quotientTensor ((data mode).quotientMap f)
        ((data mode).quotientMap g) := rfl

end ViCAR.ZXModel
