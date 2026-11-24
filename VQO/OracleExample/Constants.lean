/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Values

/-! # Literal oracle constants
Source: `OracleExample.v` at VQO e57d3fc. The eight initial words are the
source's SHA-224 initial state, despite the source's `sha256_init` name.
-/

@[expose] public section
namespace VQO.OracleExample
open OQIMP

/-- Ordered statement list; the empty list is the source `skip`. -/
def statements : List QExp → QExp
  | [] => .skip
  | [e] => e
  | e :: es => .seq e (statements es)

def scalar (x : QVar) : CFac := .nor (.var x)
def natural (n : Nat) : CFac := .nor (.num .nat (natToBits n))
def element (x : QVar) (i : Nat) : CFac := .index x (.num .nat (natToBits i))

/-- All 64 constants from the source, in source order. -/
def sha256K : List Nat :=
  [1116352408, 1899447441, 3049323471, 3921009573,
   961987163, 1508970993, 2453635748, 2870763221,
   3624381080, 310598401, 607225278, 1426881987,
   1925078388, 2162078206, 2614888103, 3248222580,
   3835390401, 4022224774, 264347078, 604807628,
   770255983, 1249150122, 1555081692, 1996064986,
   2554220882, 2821834349, 2952996808, 3210313671,
   3336571891, 3584528711, 113926993, 338241895,
   666307205, 773529912, 1294757372, 1396182291,
   1695183700, 1986661051, 2177026350, 2456956037,
   2730485921, 2820302411, 3259730800, 3345764771,
   3516065817, 3600352804, 4094571909, 275423344,
   430227734, 506948616, 659060556, 883997877,
   958139571, 1322822218, 1537002063, 1747873779,
   1955562222, 2024104815, 2227730452, 2361852424,
   2428436474, 2756734187, 3204031479, 3329325298]

/-- All eight initialization words from the source, in source order. -/
def sha256Initial : List Nat :=
  [3238371032, 914150663, 812702999, 4144912697,
   4290775857, 1750603025, 1694076839, 3204075428]

/-- Literal `sha256_init`: initialization is XOR, not an irreversible write. -/
def sha256Init (constants initial : QVar) : QExp :=
  statements ((sha256K.zipIdx.map fun (v, i) =>
      .init (element constants i) (natural v)) ++
    (sha256Initial.zipIdx.map fun (v, i) =>
      .init (element initial i) (natural v)))

end VQO.OracleExample
