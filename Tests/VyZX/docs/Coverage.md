# VyZX regression coverage

Kernel-checked regressions exercise public declarations; finite numerical comparisons
consume actual Lean denotations and use independently stated primitive matrices.

| Home | Responsibilities |
| --- | --- |
| [Semantics.lean](../Semantics.lean) | Arbitrary-angle nullary spiders, negative phases, π, normalized Hadamard entries, cup/cap amplitudes, factor 2 versus exact equality, zero graphs, rejected zero factors, quotient extraction. |
| [Permutations.lean](../Permutations.lean) | Actual synthesis followed by structural extraction for a non-self-inverse three-cycle and its inverse; widths 0/1; nonadjacent swaps; stack/compose direction; unequal/empty blocks; fresh rectangular structural clients and all six proof-producing macros, including scalar-sensitive adjoints. |
| [Scalars.lean](../Scalars.lean) | Unconditional arbitrary-complex synthesis, named 0/1/−1/i/1/√2/2/(3+4i) clients, transpose versus adjoint, exact normalization, rectangular scale/zero, empty repetition, scalar proof macros and a counterexample to cancelling a zero scalar. |
| [Compact.lean](../Compact.lean) | Distinct parallel/nested/adjacent pair layouts, dimension factors, arbitrary rectangular process/state roundtrips, empty boundaries, equality/proportionality reflection, and bilinear bending versus conjugation. |
| [States.lean](../States.lean) | Computational and Hadamard-basis amplitudes, vacuum/general bitstrings, a natural-number bit adapter, unit basis norm and explicitly unnormalized uniform states. |
| [Routing.lean](../Routing.lean) | Fresh arbitrary-phase swap pullthrough, braid equality, routing transpose/growth at general and small/zero boundaries. |
| [Spiders.lean](../Spiders.lean) | General positive-width fusion, negative angle periods, empty external arities, scalar-sensitive adjoints with spectators, and a counterexample to zero-connection fusion. |
| [Mixed.lean](../Mixed.lean) | Mixed contractions with arbitrary phases and arities, repeated Hopf factors, empty shared blocks and spectator/transpose clients. |
| [Gates.lean](../Gates.lean) | Raw versus normalized CNOT, both directions/R forms, source Hadamard phase, basis actions, and rejection of raw squared/triple graphs as exact unitary identities. |
| [Ingest.lean](../Ingest.lean) | Arbitrary actual SQIR circuits and CNOT counts, ordered/nonadjacent coordinates, rational phase units, empty registers, arbitrary local graph placement and checked operand-list rejection/preservation. |
| [Examples.lean](../Examples.lean) | Literal Bell/teleportation graphs for general outcome labels, rectangular yanking and exact versus raw three-CNOT swap. |
| [Controlizers.lean](../Controlizers.lean) | Both exact control branches, input-first √2 normalization, rectangular decoding, nullary zero graphs, conditional compose/stack contracts and uniform-zero controlled-state addition. |
| [Addition.lean](../Addition.lean) | Arbitrary complex coefficients including zero, rectangular context/adjoint distribution, cancellation, and distinct empty/singleton syntax for indexed sums. |
| [Universality.lean](../Universality.lean) | Both ordinary-graph constructions of every complex operator between finite qubit registers, zero/vacuum boundaries, unnormalized vectors and bilinear versus conjugate transpose. |
| [Euler.lean](../Euler.lean) | Every 2×2 unitary matrix, exact global phase, zero diagonal/off-diagonal degeneracies and unrestricted real-angle ZXZ/XZX transitions. |
| [Completeness.lean](../Completeness.lean) | The five named source identities, all real parameters, N's full complex equality premise and genuine cancellation, and helper factors with arbitrary complex scale. |
| [Acceptance.lean](../Acceptance.lean) | Fresh `import VyZX` clients combining the new capabilities with proof-producing cleanup, adjoint and permutation macros. |
| [Export.lean](../../../scripts/vyzx/Export.lean) and [Python checker](../../../scripts/vyzx/check_semantics.py) | Every base generator; zero and rectangular arities; positive/negative phases; asymmetric stacking/composition; transpose, conjugate, adjoint and color exchange; triangles, repeats and permutation/block routing; concrete primitive scalar paths, all three pair layouts and process/state conversions; connected/disconnected fusion, copying, periodicity, bialgebra and Hopf factors; raw/normalized gates, all ordered three-wire CNOT coordinates, actual SQIR circuits and both source teleportation graphs. |

The numerical corpus is finite evidence for layout and normalization conventions. General
correctness is supplied by implementation theorems and does not follow from enumeration.
The exporter kernel-checks each equality from the original denotation entry to its
normalized expression. Expression serialization and Python numerical evaluation remain
independent executable checks rather than formal numerical theorems.
See the [validation guide](../../../VyZX/docs/Validation.md) for commands and numerical limits.

Arbitrary `ofConst` synthesis uses exact real angles and a classically chosen finite
power bound. Its universal kernel theorem and reviewed graph definition carry that
guarantee. Numerical fixtures evaluate explicit primitive scalar graphs rather than
claiming an executable evaluation of the noncomputable choice.

Controlizer fixtures keep both input columns and the internal composition correction.
Controlled-state sums retain a uniform column of ones rather than adding that column.
Rectangular synthesis fixtures unfold the finite basis construction and use its checked
addition/scaling equations; they do not execute polar choices. Euler numerical fixtures
use explicit finite real-angle words and primitive phase graphs. Universal canonical
arg/acos synthesis is covered by kernel clients. The completeness fixtures compare the
five actual primitive paths, including a zero SUP state and cancellation in N; these
are identities, not a metatheorem about derivability of all semantic equalities.
