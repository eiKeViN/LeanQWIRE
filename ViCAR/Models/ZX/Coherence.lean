/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX.Rewrite

/-!
# Concrete ZX associators in the selected monoidal interpretation

The source conveniences and the raw model use the same transported identity-wire
graphs. These interpretation equations retain the arithmetic equality proofs and
expose the selected structural maps to generic categorical automation.
-/

@[expose] public section

namespace ViCAR.ZXModel

open VyZX

/-- Recognize the concrete forward arithmetic associator under either scalar policy. -/
@[vicar_transport] theorem quotientMap_associator (mode : Mode) (n m k : Nat) :
    (data mode).quotientMap (ZX.associator n m k) =
      (data mode).quotientMap ((monoidal mode).associator n m k).hom := rfl

/-- Recognize the inverse arithmetic associator with its original direction. -/
@[vicar_transport] theorem quotientMap_invassociator (mode : Mode) (n m k : Nat) :
    (data mode).quotientMap (ZX.invassociator n m k) =
      (data mode).quotientMap ((monoidal mode).associator n m k).inv := rfl

end ViCAR.ZXModel
