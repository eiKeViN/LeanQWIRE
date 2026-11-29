# VyZX regression coverage

Kernel-checked regressions exercise public declarations; finite numerical comparisons
consume actual Lean denotations and use independently stated primitive matrices.

| Home | Responsibilities |
| --- | --- |
| [Semantics.lean](../Semantics.lean) | Arbitrary-angle nullary spiders, negative phases, π, normalized Hadamard entries, cup/cap amplitudes, factor 2 versus exact equality, zero graphs, rejected zero factors, quotient extraction. |
| [Permutations.lean](../Permutations.lean) | Actual synthesis followed by structural extraction for a non-self-inverse three-cycle and its inverse; widths 0/1; nonadjacent swaps; stack/compose direction; unequal/empty blocks; fresh rectangular structural clients and all six proof-producing macros, including scalar-sensitive adjoints. |
| [Export.lean](../../../scripts/vyzx/Export.lean) and [Python checker](../../../scripts/vyzx/check_semantics.py) | Every base generator; zero and rectangular arities; positive/negative phases; asymmetric stacking/composition; transpose, conjugate, adjoint and color exchange; triangles, repeats and permutation/block routing. |

The numerical corpus is finite evidence for layout and normalization conventions. General
correctness is supplied by implementation theorems and does not follow from enumeration.
The exporter kernel-checks each equality from the original denotation entry to its
normalized expression. Expression serialization and Python numerical evaluation remain
independent executable checks rather than formal numerical theorems.
See the [validation guide](../../../VyZX/docs/Validation.md) for commands and numerical limits.
