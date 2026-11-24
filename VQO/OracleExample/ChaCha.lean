/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OracleExample.Constants
public import Mathlib.Data.BitVec

/-! # ChaCha source examples and finite-word specifications

`OracleExample.v` at VQO e57d3fc contains executable examples and QuickChick
conjectures, not a proved ChaCha theorem. This port keeps that distinction.
The source's 20 rounds omit the block function's final feed-forward addition.
-/

@[expose] public section
namespace VQO.OracleExample
open OQIMP

abbrev Word := BitVec 32
abbrev ChaChaState (w : Nat := 32) := Fin 16 → BitVec w

/-- The Coq vector's low index is the low bit. `BitVec` supplies the same
finite word arithmetic without introducing a second bitvector implementation. -/
def qrSpec {w : Nat} (a b c d : BitVec w) : BitVec w × BitVec w × BitVec w × BitVec w :=
  let a := a + b
  let d := (d ^^^ a).rotateLeft 16
  let c := c + d
  let b := (b ^^^ c).rotateLeft 12
  let a := a + b
  let d := (d ^^^ a).rotateLeft 8
  let c := c + d
  let b := (b ^^^ c).rotateLeft 7
  (a, b, c, d)

/-- The source compiler sends quantum `slrot` to OQASM `Rshift`. Repeating
it `32-r` times implements the specification's left `r`. The source's classical
rotation evaluator has a different direction; no equivalence is assumed here. -/
def rotateLeftN (x : QVar) : Nat → QExp
  | 0 => .skip
  | n + 1 => .seq (.rotate (scalar x)) (rotateLeftN x n)

def qrQExp (a b c d : QVar) : QExp := statements [
  .unary (scalar a) .nadd (scalar b),
  .unary (scalar d) .qxor (scalar a), rotateLeftN d (32-16),
  .unary (scalar c) .nadd (scalar d),
  .unary (scalar b) .qxor (scalar c), rotateLeftN b (32-12),
  .unary (scalar a) .nadd (scalar b),
  .unary (scalar d) .qxor (scalar a), rotateLeftN d (32-8),
  .unary (scalar c) .nadd (scalar d),
  .unary (scalar b) .qxor (scalar c), rotateLeftN b (32-7)]

/-- A scaled test construction uses width-dependent rotation counts. It is
separate from the literal 32-bit source and makes small native checks feasible. -/
def qrScaled (w : Nat) (a b c d : QVar) : QExp := statements [
  .unary (scalar a) .nadd (scalar b),
  .unary (scalar d) .qxor (scalar a), rotateLeftN d (w - 16 % w),
  .unary (scalar c) .nadd (scalar d),
  .unary (scalar b) .qxor (scalar c), rotateLeftN b (w - 12 % w),
  .unary (scalar a) .nadd (scalar b),
  .unary (scalar d) .qxor (scalar a), rotateLeftN d (w - 8 % w),
  .unary (scalar c) .nadd (scalar d),
  .unary (scalar b) .qxor (scalar c), rotateLeftN b (w - 7 % w)]

def quarterSchedule : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15),
   (0,5,10,15), (1,6,11,12), (2,7,8,13), (3,4,9,14)]

def applyQuarter {w : Nat} (s : ChaChaState w)
    (indices : Fin 16 × Fin 16 × Fin 16 × Fin 16) : ChaChaState w :=
  let (a,b,c,d) := indices
  let (a',b',c',d') := qrSpec (s a) (s b) (s c) (s d)
  Function.update (Function.update (Function.update (Function.update s a a') b b') c c') d d'

def drSpec {w : Nat} (s : ChaChaState w) : ChaChaState w :=
  quarterSchedule.foldl applyQuarter s

def drQExp (xs : Fin 16 → QVar) : QExp :=
  statements (quarterSchedule.map fun (a,b,c,d) => qrQExp (xs a) (xs b) (xs c) (xs d))

def chachaSpecRounds {w : Nat} : Nat → ChaChaState w → ChaChaState w
  | 0, s => s
  | n + 1, s => chachaSpecRounds n (drSpec s)

def chachaQExpRounds : Nat → (Fin 16 → QVar) → QExp
  | 0, _ => .skip
  | n + 1, xs => .seq (drQExp xs) (chachaQExpRounds n xs)

def chachaSpec (s : ChaChaState) : ChaChaState := chachaSpecRounds 10 s

def chachaQExp (xs : Fin 16 → QVar) : QExp := chachaQExpRounds 10 xs

/-- Literal collision predicate: it computes the rounds, nests all sixteen
word equalities, then XOR-initializes every bit of G18 with true. It does not
uncompute the rounds. The source compile environment omits these locals/output;
that compiler failure is retained as a regression, not repaired silently. -/
def collisionQExp (target : ChaChaState) : QExp :=
  .seq (chachaQExp fun i => .l i.val)
    (List.foldr (fun (i : Fin 16) body =>
      .ite (.eq (scalar (.l i.val)) (.nor (.num .nat (target i).getLsbD))) body .skip)
      (.init (scalar (.g 18)) (.nor (.num .nat fun _ => true))) (List.finRange 16))

/-- RFC 8439 §2.3.2 initial state, before feed-forward. -/
def rfcInput : ChaChaState :=
  ![0x61707865,0x3320646e,0x79622d32,0x6b206574,
    0x03020100,0x07060504,0x0b0a0908,0x0f0e0d0c,
    0x13121110,0x17161514,0x1b1a1918,0x1f1e1d1c,
    0x00000001,0x09000000,0x4a000000,0x00000000]

def rfcAfterRounds : ChaChaState :=
  ![0x837778ab,0xe238d763,0xa67ae21e,0x5950bb2f,
    0xc4f2d0c7,0xfc62bb2f,0x8fa018fc,0x3f5ec7b7,
    0x335271c2,0xf29489f3,0xeabda8fc,0x82e46ebd,
    0xd19c12b4,0xb04e16de,0x9e83d0cb,0x4e3c50a2]

end VQO.OracleExample
