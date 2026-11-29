/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Synthesis
public import VyZX.Permutations.Faithfulness

/-! # Structural certificates for generated permutation graphs

The certificates are computed alongside the actual graph syntax.  Thus clients can
run the independent structural extractor on generated graphs without deciding any
equalities involving real or complex matrix entries.
-/

@[expose] public section
namespace VyZX

/-- The explicit parallel identity graph is structurally a permutation graph. -/
def ZX.wiresCertificate : (n : Nat) → PermutationDiagram (ZX.wires n)
  | 0 => .empty
  | n + 1 => .cast (Nat.add_comm 1 n) (.stack .wire (wiresCertificate n))

/-- Structural certification commutes with adding the untouched first wire. -/
def ZX.liftTailCertificate {n : Nat} {d : ZX n n} (p : PermutationDiagram d) :
    PermutationDiagram d.liftTail :=
  .cast (Nat.add_comm 1 n) (.stack .wire p)

/-- The padded primitive swap has a concrete structural certificate. -/
def ZX.headSwapCertificate (n : Nat) : PermutationDiagram (ZX.headSwap n) :=
  .cast (Nat.add_comm 2 n) (.stack .swap (ZX.wiresCertificate n))

/-- Every routed transposition is built only from the permitted structural nodes. -/
def ZX.transpositionCertificate {n : Nat} (i j : Fin n) :
    PermutationDiagram (ZX.transposition i j) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Fin.elim0 i
  | one => exact ZX.wiresCertificate 1
  | more k ih0 ih1 =>
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · exact ZX.wiresCertificate (k + 2)
      · rw [ZX.transposition_zero_succ]
        split_ifs with hj
        · exact ZX.headSwapCertificate k
        · exact .compose (.compose (ZX.headSwapCertificate k)
            (ZX.liftTailCertificate (ih1 0 j'))) (ZX.headSwapCertificate k)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [ZX.transposition_succ_zero]
        split_ifs with hi
        · exact ZX.headSwapCertificate k
        · exact .compose (.compose (ZX.headSwapCertificate k)
            (ZX.liftTailCertificate (ih1 0 i'))) (ZX.headSwapCertificate k)
      · exact ZX.liftTailCertificate (ih1 i' j')

/-- Certify the actual compiled word, preserving its execution order. -/
def ZX.ofSwapWordCertificate {n : Nat} :
    (word : SwapWord n) → PermutationDiagram (ZX.ofSwapWord word)
  | [] => ZX.wiresCertificate n
  | (i,j) :: word => .compose (ZX.ofSwapWordCertificate word) (ZX.transpositionCertificate i j)

/-- Computed structural derivation for the concrete graph returned by synthesis. -/
def ZX.ofPermutationCertificate {n : Nat} (e : Equiv.Perm (Fin n)) :
    PermutationDiagram (ZX.ofPermutation e) :=
  ZX.ofSwapWordCertificate (factorPermutation e)

/-- Extracting the synthesized graph recovers the requested forward wire map. -/
theorem ZX.extract_ofPermutation {n : Nat} (e : Equiv.Perm (Fin n)) :
    (ZX.ofPermutationCertificate e).permutation = e := by
  apply wirePermutationMatrix_injective n
  rw [← (ZX.ofPermutationCertificate e).denote, ZX.denote_ofPermutation]

end VyZX
