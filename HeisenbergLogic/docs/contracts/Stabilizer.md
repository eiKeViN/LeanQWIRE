# Phase-aware generator normalization

This layer normalizes lists of monomial Pauli constraints and connects them to the existing
[symbolic assertions](Symbolic.md) and [Hoare semantics](../Contracts.md#logical-guarantees).

## Client representations and ownership

`PhasedPauli n` contains a `Fin 4` phase and an existing `PauliString n`; its exact matrix is
`i^phase • word.matrix`. Products retain all four phases. `Tableau n m` is a function from
`Fin m` to these rows, retaining exactly m rows throughout normalization. `Tableau.Holds`
means simultaneous +1-eigenvector satisfaction, equivalently the existing `SatisfiesAll`
on the row matrices.

These types, pivot views and bridges serve the Heisenberg normalization clients and live in
`HeisenbergLogic/Stabilizer/`. They reuse the existing Pauli, matrix and finite-index APIs.
Their mathematical nature or short proofs do not make them upstream staging content;
generality and the consumers determine the maintenance home.

Finite row codes and injectivity bridges support kernel-computed comparisons. Assertion
roundtrips and nil/singleton output lemmas give clients stable, project-local rewrite APIs.
The sweep explicitly stores row phases and word labels in array-backed vectors at its input
and selected-pivot boundaries. Checked equality lemmas recover the same functional tableau
interface from this stored view, preserving every row's mathematical value. Keeping the stored
vector at these boundaries avoids rebuilding it on each later row query.

All phase-aware rows are invertible. The representation deliberately includes non-Hermitian
and noncommuting constraints. It does not by itself assert that a family defines a nonzero
physical stabilizer code. The zero vector satisfies every row family.

## Row operations and source sweep

Multiplying a pivot into a distinct target while retaining the pivot preserves the complete
common +1 eigenspace. The converse uses the actual inverse; it requires no commutativity
assumption. The total low-level `replaceMul` has a distinct-index premise on its equivalence
theorem. The checked client operation `replaceMul?` rejects equal indices. Self replacement
does not preserve constraints in general: replacing X with X² loses the X constraint.

The normalizer follows the source's one-pivot-per-wire sweep:

1. Visit wires in ascending order and select an unused row: first X/Y, otherwise first Z.
2. Multiply `pivot * target` into every other matching row, including earlier pivot rows.
   The X/Y branch clears X/Y entries to I/Z; the Z branch clears literal Z entries to I.
3. Record the selected wire and stable row identifier. Put pivots in selection order, followed
   by nonpivot rows in descending word order, ignoring phase. The source order is X < Y < Z < I;
   the implementation reverses a stable ascending sort, including its tie order.

`Result.tableau` retains the underlying row identifiers. Entries in `Result.pivots` refer to
those rows, not positions in the reordered `outputRows`. The normalizer proves semantic
equivalence, row-count preservation, and distinct pivot row/wire selection. Valid bounds are
intrinsic in the finite indices. It neither removes dependent rows nor computes binary RREF,
rank, a minimal generator set or a unique canonical representation.

## Checked forms, client bridges and contradictions

`checkFirstWire` checks the source-style first processed-wire form on the underlying tableau.
It checks the selected head pivot when present, or the all-I column when no pivot was selected.
At width zero there is no first-wire requirement.
`normalizeChecked` runs the actual normalizer and accepts only a successful form check. Its
soundness theorem supplies semantic equivalence and the accepted form. The structural layer
proves that the actual normalizer always satisfies this form and that the checked interface
returns its actual result. No commutation or nonzero-state premise is added.

`normalizeFrom` processes the same complete wire list from a typed cyclic start, matching the
source's rotating scan convention. The first processed wire has the source shape after the
entire sweep. Annotated output bridges transport the stable row IDs through the final output
permutation. This does not claim a unique canonical form or binary reduced row echelon form.

`PhasedPauli.toAssertion` preserves the exact matrix. `ofAssertion?` first collects terms and
accepts exactly one coefficient/word term with coefficient 1, i, -1 or -i. General T-produced
sums and non-phase coefficients are rejected; collected T² and T⁸ cases can be accepted.
`normalizeAssertions?` decodes a list, runs the total normalizer and returns its reordered rows.
Success preserves simultaneous satisfaction and permits a `TripleAll` postcondition rewrite.
This client pipeline does not invoke the separate first-wire certificate checker.

Scalar identity rows are retained. A detected -I, iI or -iI implies that the common satisfying
space contains only zero. The diagnostic is sufficient, not complete: a noncommuting family
such as X and Z can also have no nonzero satisfying vector without containing a scalar row.
The diagnostic does not establish nonzero-state consistency when it returns false.

## Examples and independent evidence

[Examples](../../Stabilizer/Examples.lean) connects actual symbolic circuit outputs to this
normalizer, including Bell/GHZ families and larger GHZ preparation. Exact regression cases
exercise redundant rows, opposite signs, scalar contradictions, self replacement, decoder
boundaries and accepted or malformed first-wire certificates.

The [exporter](../../../scripts/heisenberg/ExportNormalizationFixtures.lean) writes actual input
rows, computed tableaus, pivot metadata and reordered outputs. The independent checker replays
the specified algorithm and compares complete common-vector constraint spaces through exact
Gaussian-rational elimination on small registers. See
[validation](../Validation.md#independent-generator-normalization-checks) for commands and scope.
