/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OracleExample.Constants
public import VQO.OQIMP.Layout
public import VQO.OQIMP.Typing

/-! # Literal division-multiplication examples

The source computes division into `x`, then XOR-accumulates `x*c` in `s`, with classical `y,z` in
`dmc` and quantum `x,y` in `dmq`. Layout mistakes in the extraction examples
are preserved in `varsForDMQ`; checked native compilation must reject them
rather than inventing missing registers.
-/

@[expose] public section
namespace VQO.OracleExample
open OQIMP

def divisionMultiply : QExp := statements [
  .binary (scalar (.l 0)) .ndiv (scalar (.l 1)) (scalar (.l 2)),
  .binary (scalar (.l 3)) .nmul (scalar (.l 0)) (scalar (.l 4))]

def dmcDeclarations : List (Ty × Nat) :=
  [(.nor .c .nat,0),(.nor .c .nat,1),(.nor .c .nat,2),
   (.nor .q .nat,3),(.nor .q .nat,4)]

def dmqDeclarations : List (Ty × Nat) :=
  [(.nor .q .nat,0),(.nor .q .nat,1),(.nor .c .nat,2),
   (.nor .q .nat,3),(.nor .q .nat,4)]

/-- The source increments the wire index for classical declarations too. -/
def dmcVMapAux : List (Ty × Nat) → Nat → WireMap
  | [], _ => fun _ => 100
  | (t,x) :: xs, n => fun p =>
      if isQ t && p == (.l x,0) then n else dmcVMapAux xs (n+1) p

def dmcVMap : WireMap := dmcVMapAux dmcDeclarations 0
def dmqVMap : WireMap := dmcVMapAux dmqDeclarations 0

def dmcCStore : CStore :=
  FMap.add (.l 2,0) (natToBits 38168)
    (FMap.add (.l 1,0) (natToBits 38168) (initCStore [] dmcDeclarations))

def dmqCStore : CStore := FMap.add (.l 2,0) (natToBits 5) (initCStore [] dmqDeclarations)

/-- Source extraction's two-register base allocation. -/
def varsForDMC (size : Nat) (x : Nat) : Nat × Nat :=
  if x = 7 then (size*2,1)
  else if x = 0 then (0,size) else if x = 1 then (size,size) else (0,0)

/-- Literal bug: fallback uses the two-register classical layout, including
for the four quantum input/output registers required by `dmq`. -/
def varsForDMQ (size : Nat) (x : Nat) : Nat × Nat :=
  if x = 5 then (size*4,size)
  else if x = 6 then (size*5,size)
  else if x = 7 then (size*6,1)
  else varsForDMC size x

end VQO.OracleExample
