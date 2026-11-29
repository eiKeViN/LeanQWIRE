/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Blocks
public import VyZX.Permutations.CertifiedSynthesis

/-! # Certified wire maps with arithmetically different boundary types

A pure wire diagram has equal input and output widths, even when their expressions
are different (for example `p+q` and `q+p`). The explicit equality below records that
fact and exposes the same executable extractor after a checked output transport.
-/
@[expose] public section
namespace VyZX

/-- A structural permutation certificate retaining a possibly non-definitional width equality. -/
structure PermutationWitness {n m : Nat} (d : ZX n m) where
  boundary : n = m
  certificate : PermutationDiagram (d.cast rfl boundary.symm)

/-- Extract the input-indexed forward wire map, independently of the output width expression. -/
def PermutationWitness.permutation {n m : Nat} {d : ZX n m} (p : PermutationWitness d) :
    Equiv.Perm (Fin n) := p.certificate.permutation

/-- Every witness denotes the extracted wire map with its explicit output boundary transport. -/
theorem PermutationWitness.denote {n m : Nat} {d : ZX n m} (p : PermutationWitness d) :
    d.denote = wireEquivalenceMatrix (p.permutation.trans (finCongr p.boundary)) := by
  rcases p with ⟨h, cert⟩
  subst m
  change d.denote = wireEquivalenceMatrix (cert.permutation.trans (finCongr rfl))
  have he : cert.permutation.trans (finCongr rfl) = cert.permutation := by ext i; rfl
  rw [he]
  exact cert.denote

/-- Every square certificate is a boundary-aware certificate. -/
def PermutationDiagram.witness {n : Nat} {d : ZX n n} (p : PermutationDiagram d) :
    PermutationWitness d := ⟨rfl, p⟩

/-- Output/input transport preserves a witness without inspecting any complex coefficients. -/
def PermutationWitness.cast {n m n' m' : Nat} {d : ZX n m} (p : PermutationWitness d)
    (hn : n = n') (hm : m = m') : PermutationWitness (d.cast hn hm) := by
  subst n'; subst m'
  exact p

/-- The source's parallel structural constructor, with its equality derived from its children. -/
def PermutationWitness.stack {n m p q : Nat} {d : ZX n m} {e : ZX p q}
    (hd : PermutationWitness d) (he : PermutationWitness e) :
    PermutationWitness (d.stack e) := by
  rcases hd with ⟨h, cd⟩
  rcases he with ⟨h', ce⟩
  subst m; subst q
  exact (PermutationDiagram.stack cd ce).witness

/-- The source's sequential structural constructor, including differently written middle widths. -/
def PermutationWitness.compose {n m k : Nat} {d : ZX n m} {e : ZX m k}
    (hd : PermutationWitness d) (he : PermutationWitness e) :
    PermutationWitness (d.compose e) := by
  rcases hd with ⟨h, cd⟩
  rcases he with ⟨h', ce⟩
  subst m; subst k
  exact (PermutationDiagram.compose cd ce).witness

/-- The public rectangular block-swap graph has a structural extraction witness. -/
def ZX.blockSwapWitness (p q : Nat) : PermutationWitness (ZX.blockSwap p q) :=
  (ZX.ofPermutationCertificate (blockPermutation p q)).witness.cast rfl (Nat.add_comm p q)

/-- The full structural extractor still characterizes exact semantics at symbolic boundaries. -/
theorem PermutationWitness.exact_iff {n m : Nat} {d e : ZX n m}
    (p : PermutationWitness d) (q : PermutationWitness e) :
    ZX.Exact d e ↔ p.permutation = q.permutation := by
  rcases p with ⟨h, cp⟩
  rcases q with ⟨h', cq⟩
  subst m
  exact cp.exact_iff_permutation_eq cq

end VyZX
