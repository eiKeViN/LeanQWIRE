/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.ReversibleSymbolic
public meta import SQIR.Shor.ReversibleSymbolic

/-! # Exact native and executable symbolic reversible compilation

The fixture computes a Boolean conjunction into scratch, copies it to a separate
output, and uncomputes scratch. No clean assumption is used by the general frame
or inverse theorems.
-/
namespace SQIRTests.ShorReversible
open SQIR hiding Circuit
open SQIR.Shor.Reversible
set_option backward.isDefEq.respectTransparency false

def conjunction : Circuit 4 := Circuit.toffoli 0 1 2

theorem conjunction_valid : conjunction.Valid := by decide

def computeCopy : Circuit 4 :=
  .seq conjunction (.seq (Circuit.cnot 2 3) conjunction.inverse)

theorem computeCopy_valid : computeCopy.Valid := by decide

#guard computeCopy.eval ![true,true,false,false] == ![true,true,false,true]
#guard computeCopy.eval ![true,false,false,false] == ![true,false,false,false]
#guard computeCopy.eval ![true,true,true,false] == ![true,true,true,false]

/-- The emitted real-angle native circuit has the complete exact output amplitudes. -/
example :
    (computeCopy.compile computeCopy_valid).matrix.val.mulVec
      (Pi.single (![true,true,false,false] : Register 4) 1) =
        Pi.single (![true,true,false,true] : Register 4) 1 := by
  convert Circuit.compile_basis computeCopy computeCopy_valid ![true,true,false,false] using 1
  congr 1
  decide

/-- Every input, including dirty scratch and output bits, satisfies the exact frame law. -/
example (input : Register 4) :
    computeCopy.eval input =
      Function.update input 3 (input 3 ^^ conjunction.eval input 2) :=
  Circuit.compute_copy_uncompute conjunction conjunction_valid 2 3 (by decide) (by decide) input

#guard (conjunction.compileSymbolic conjunction_valid).length == 54
#guard (computeCopy.compileSymbolic computeCopy_valid).length == 114

example : (computeCopy.compileSymbolic computeCopy_valid).length ≤ computeCopy.nativeBound :=
  Circuit.compileSymbolic_length_le computeCopy computeCopy_valid

example : ¬(Circuit.cnot (n := 1) 0 0).Valid := by decide

/-- Width zero and repeated swap operands compile to the empty native circuit. -/
example : (Circuit.skip : Circuit 0).compileSymbolic trivial = [] := rfl
example : (Circuit.swap (n := 1) 0 0).compileSymbolic trivial = [] := by
  simp [Circuit.compileSymbolic_swap]

/-- A shifted placement preserves both untouched boundary spectators. -/
def shifted : Circuit 6 := computeCopy.map (fun q => ⟨q.val+1, by omega⟩)

theorem shifted_valid : shifted.Valid := by
  apply Circuit.valid_map _ _ computeCopy computeCopy_valid
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  change a.val+1=b.val+1 at this
  omega

#guard shifted.eval ![true,true,true,false,false,true] == ![true,true,true,false,true,true]

example (input : Register 6) : shifted.eval input 0 = input 0 :=
  Circuit.eval_fresh shifted input 0 (by decide)

example (input : Register 6) : shifted.eval input 5 = input 5 :=
  Circuit.eval_fresh shifted input 5 (by decide)

end SQIRTests.ShorReversible
