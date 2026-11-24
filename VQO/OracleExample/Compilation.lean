/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OracleExample.ChaCha
public import VQO.OracleExample.Taylor
public import VQO.OracleExample.Division
public import VQO.OQIMP.Native

/-! # Literal example compiler invocations

Failure remains observable. In particular, no source `None` is converted to a
successful skip circuit as the Coq `qr_pexp`/`collision_pexp` wrappers do.
-/

@[expose] public section
namespace VQO.OracleExample
open OQIMP

def identityVMap : WireMap := fun (x,_) => match x with | .g n | .l n => n

def chachaDeclarations : List (Ty × Nat) :=
  (List.range 16).map fun x => (.nor .q .nat,x)

def chachaBEnv : BEnv := (genGEnv chachaDeclarations).getD []
def chachaEStore : EStore := initEStoreG chachaDeclarations

/-- Literal source `compile_qr`, including the missing G100 history entry. -/
def compileQR :=
  transQExp 32 (fun _ => 1) identityVMap
    ((genGEnv [(.nor .q .nat,3),(.nor .q .nat,4),(.nor .q .nat,6),(.nor .q .nat,100)]).getD [])
    .qfta [] 101 102 103 0 [] chachaEStore chachaEStore
    (qrQExp (.g 3) (.g 4) (.g 6) (.g 100))

def compileDR (flag : Flag := .qfta) :=
  transQExp 32 (fun _ => 1) identityVMap chachaBEnv flag [] 101 102 103 0 []
    chachaEStore chachaEStore (drQExp fun i => .g i.val)

def compileChaCha (flag : Flag := .qfta) :=
  transQExp 32 (fun _ => 1) identityVMap chachaBEnv flag [] 16 17 18 0 []
    chachaEStore chachaEStore (chachaQExp fun i => .g i.val)

/-- The literal compiler environment contains globals, while this expression
uses locals. The resulting lookup failure is part of the source port. -/
def compileCollision :=
  transQExp 32 (fun _ => 1) identityVMap chachaBEnv .qfta [] 16 17 19 0 []
    chachaEStore chachaEStore (collisionQExp fun _ => 0)

def compileDMC (size : Nat) (flag : Flag) :=
  transQExp size (fun _ => 1) dmcVMap ((genEnv dmcDeclarations []).getD []) flag dmcCStore
    5 6 7 0 [] (initEStore [] dmcDeclarations) (initEStore [] dmcDeclarations) divisionMultiply

def compileDMQ (size : Nat) (flag : Flag) :=
  transQExp size (fun _ => 1) dmqVMap ((genEnv dmqDeclarations []).getD []) flag dmqCStore
    5 6 7 0 [] (initEStore [] dmqDeclarations) (initEStore [] dmqDeclarations) divisionMultiply

end VQO.OracleExample
