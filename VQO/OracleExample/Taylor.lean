/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OracleExample.Constants

/-! # Literal Taylor sine and cosine source programs

These are syntax ports of `OracleExample.v` e57d3fc. They retain source issues:
`sin`'s local loop bound `m` is initialized to zero, and `x_n` mutates its loop
variable. The source `Parameter Pi_4` becomes an explicit bit-function argument;
there is no mathematical or numerical claim about the supplied constant.
-/

@[expose] public section
namespace VQO.OracleExample
open OQIMP

def localFactor (x : Nat) : CFac := scalar (.l x)
def globalFactor (x : Nat) : CFac := scalar (.g x)
def localElement (x : Nat) (i : Nat) : CFac := element (.l x) i
def localIndex (x i : Nat) : CFac := .index (.l x) (.var (.l i))
def classicalNatDeclaration (x : Nat) : Ty × Nat := (.nor .c .nat, x)
def quantumFixedDeclaration (x : Nat) : Ty × Nat := (.nor .q .fixedP, x)

/-- Literal `x_n`; the source's `size` argument is unused. -/
def xN (_size : Nat) : OQIMP.Function := {
  name := 16, args := [],
  locals := [classicalNatDeclaration 10,classicalNatDeclaration 22,(.array .c .nat 5,17),(.array .q .fixedP 5,0),
    (.array .q .fixedP 6,23),(.nor .c .fixedP,15)],
  body := statements [
    .for 10 (natural 5) (statements [
      .binary (localFactor 22) .nmod (localFactor 10) (natural 2),
      .ite (.eq (localFactor 22) (natural 0))
        (statements [.binary (localFactor 10) .ndiv (localFactor 10) (natural 2),
          .binary (localIndex 17 10) .nadd (localIndex 17 10) (natural 1)])
        (.binary (localFactor 10) .ndiv (localFactor 10) (natural 2))]),
    .init (localElement 0 0) (globalFactor 7),
    .for 10 (natural 5) (.ite (.eq (localFactor 10) (natural 0)) .skip
      (statements [.binary (localFactor 22) .nsub (localFactor 10) (natural 1),
        .binary (localIndex 0 10) .fmul (localIndex 0 22) (localIndex 0 22)])),
    .for 10 (natural 5) (.ite (.eq (localIndex 17 10) (natural 0)) .skip
      (statements [.binary (localFactor 22) .nadd (localFactor 10) (natural 1),
        .binary (localIndex 0 22) .fmul (localIndex 23 10) (localIndex 23 10)])),
    .init (localFactor 15) (localElement 23 5)],
  result := localFactor 15 }

/-- One literal Taylor step, including history inversion of the temporary. -/
def taylorStep (subtract : Bool) : QExp := statements [
  (if subtract then .binary (localFactor 10) .nadd (localFactor 10) (natural 2)
    else .binary (localFactor 10) .nadd (natural 2) (localFactor 10)),
  .unary (localFactor 12) .nfac (localFactor 10),
  .binary (localFactor 13) .nmul (natural 4) (localFactor 13),
  .binary (localFactor 11) .fndiv (localFactor 13) (localFactor 12),
  .binary (localFactor 15) .fmul (localFactor 11) (localIndex 0 1),
  .unary (localFactor 14) (if subtract then .fsub else .fadd) (localFactor 15),
  .inv (localFactor 15)]

def sinPowers : List QExp := [
  .init (localFactor 14) (globalFactor 7),
  .binary (localFactor 6) .fmul (globalFactor 7) (localFactor 14),
  .binary (localElement 0 0) .fmul (localFactor 6) (globalFactor 7),
  .binary (localElement 0 1) .fmul (localElement 0 0) (localFactor 6),
  .binary (localElement 0 2) .fmul (localElement 0 1) (localFactor 6),
  .binary (localElement 0 3) .fmul (localElement 0 2) (localFactor 6),
  .binary (localElement 0 4) .fmul (localElement 0 3) (localFactor 6)]

/-- The source's sine function has a zero-initialized local `m = 22` as its
loop bound, rather than the literal five used by cosine. -/
def taylorSin : OQIMP.Function := {
  name := 8, args := [],
  locals := [classicalNatDeclaration 22,(.array .q .fixedP 5,0),quantumFixedDeclaration 6,quantumFixedDeclaration 15,classicalNatDeclaration 1,classicalNatDeclaration 10,classicalNatDeclaration 13,classicalNatDeclaration 12,
    (.nor .c .fixedP,11),quantumFixedDeclaration 14],
  body := statements (sinPowers ++ [
    .binary (localFactor 10) .nadd (natural 1) (localFactor 10),
    .binary (localFactor 13) .nadd (natural 1) (localFactor 13),
    .for 1 (localFactor 22) (.ite (.isEven (localFactor 1)) (taylorStep true) (taylorStep false))]),
  result := localFactor 14 }

def cosPowers : List QExp := [
  .init (localFactor 14) (globalFactor 7),
  .binary (localFactor 6) .fmul (globalFactor 7) (localFactor 14),
  .binary (localElement 0 0) .fmul (globalFactor 7) (localFactor 6),
  .binary (localElement 0 1) .fmul (localFactor 6) (localElement 0 0),
  .binary (localElement 0 2) .fmul (localFactor 6) (localElement 0 1),
  .binary (localElement 0 3) .fmul (localFactor 6) (localElement 0 2),
  .binary (localElement 0 4) .fmul (localFactor 6) (localElement 0 3)]

/-- Explicit `pi4` replaces the source's unconstrained parameter. -/
def taylorCos (pi4 : Bits) : OQIMP.Function := {
  name := 8, args := [],
  locals := [(.array .q .fixedP 5,0),quantumFixedDeclaration 6,quantumFixedDeclaration 15,classicalNatDeclaration 1,classicalNatDeclaration 10,classicalNatDeclaration 13,classicalNatDeclaration 12,
    (.nor .c .fixedP,11),quantumFixedDeclaration 14],
  body := statements ([.unary (globalFactor 7) .fsub (.nor (.num .fixedP pi4))] ++ cosPowers ++ [
    .binary (localFactor 10) .nadd (localFactor 10) (natural 1),
    .binary (localFactor 13) .nadd (localFactor 13) (natural 1),
    .for 1 (natural 5) (.ite (.isEven (localFactor 1)) (taylorStep true) (taylorStep false))]),
  result := localFactor 14 }

def sinProg (size : Nat) : Prog := {
  size, globals := [(.nor .q .fixedP,7),(.nor .q .fixedP,9)],
  functions := [taylorSin], main := 8, result := 9 }

def cosProg (size : Nat) (pi4 : Bits) : Prog := {
  size, globals := [(.nor .q .fixedP,7),(.nor .q .fixedP,9)],
  functions := [taylorCos pi4], main := 8, result := 9 }

end VQO.OracleExample
