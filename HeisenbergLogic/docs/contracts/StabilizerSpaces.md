# Stabilizer spaces and product-state separability

This layer connects phase-aware Pauli constraints to binary linear algebra, complex fixed
spaces and pure product vectors on actual wire partitions.

## Binary coordinates and phases

`Stabilizer.Binary` represents a word by its X/Z coordinates over `ZMod 2`, with Y mapped to
both coordinates. Encoding and decoding are inverse. Word multiplication adds coordinates;
the matrix commutation sign is exactly the binary symplectic form. `PhasedPauli` retains its
four-valued phase throughout; only the binary encoding forgets it.

Finite independence and commutation checks have semantic reflection/soundness theorems.
The independence check enumerates binary coefficient vectors and carries no polynomial
complexity claim. An independent nonempty subproduct has a nonidentity word and zero trace.

## The actual common fixed space

`fixedSpace rows` is the complex submodule of vectors fixed by every row matrix. For r rows
on n qubits, the universal dimension theorem proves dimension `2^(n-r)` assuming:

- the binary row vectors are linearly independent;
- each phase is 0 or 2, so the row is a Hermitian involution;
- the row matrices commute pairwise;
- r is at most n.

The proof constructs the product of the row projectors, proves its range is exactly the
common fixed space, expands its trace and uses Mathlib's projection trace theorem. Binary
independence discharges the nonempty-product trace premise; callers do not assume the
dimension formula. A checked wrapper discharges independence and commutation by finite
computation. Empty row families are included.

This formula applies to independent lists, not arbitrary dependent families described only
by their rank. Imaginary phases, scalar contradictions and noncommuting rows remain outside
its premises; regressions exhibit why these distinctions matter.

## Actual partitioned product vectors

For every block of a `WirePartition`, take a full-width independent commuting real-sign
stabilizer family. The dimension theorem makes each local fixed space one-dimensional.
The separated predicate is then equivalent to the existence of local fixed vectors whose
partitioned product equals the complete input vector. The theorem permits arbitrary recorded
wire permutations and zero vectors; an overall scalar is absorbed into one local factor.

The block index family must be nonempty. Individual zero-width blocks are permitted.
The source packages independence of the global padded family; the Lean interface states
independence and fullness per block. An explicit global-to-local independence adapter is not
part of this interface. Pure-product characterization is derived from these local stabilizer
premises, without assumed factorization or dimension.

Underconstrained local spaces can admit entangled vectors. The `sep` constraint syntax retains
its general meaning; pure-product characterization uses the stronger premises.

## Evidence

[Binary](../../../Tests/HeisenbergLogic/Binary.lean),
[dimension](../../../Tests/HeisenbergLogic/Dimension.lean) and
[separability](../../../Tests/HeisenbergLogic/Separability.lean) regressions cover coordinate
roundtrips, signs, Bell dimension, a remaining logical qubit, empty families, rejected
premises, a closed product-state case and Bell nonseparability. Use
[validation](../Validation.md) for component and whole-project acceptance.
