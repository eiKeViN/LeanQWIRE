# Heisenberg logic contracts

This package provides exact Pauli operator semantics, sound rules, executable additive
propagation, phase-aware generator normalization, stabilizer spaces and certified verification
of measured classical-quantum programs. The [source map](SourceMap.md)
owns the pinned upstream reference and scope.

## Operators and conventions

`Operator n` is a complex square matrix indexed by `SQIR.Register n`, namely `Fin n → Bool`.
The Pauli alphabet is I/X/Y/Z, interpreted through existing Physlib matrices and SQIR's
Boolean-basis transport. `Pauli.at` embeds an atom at an actual register coordinate with the
identity on all other coordinates. A `PauliString n` has exactly one atom per coordinate;
its matrix is the ordered product of these tensor-local embeddings.

Interpreted strings are unitary involutions and equal their conjugate transpose. Matrix rows
are output assignments and columns are input assignments. SQIR gate lists are in execution
order: later gates multiply on the left. Assertion operators retain their signs and complex
scalar phases: `XY = iZ` and `YX = -iZ` are distinct identities. Conjugation itself is invariant
under a global scalar phase of the circuit unitary. Width zero denotes the vacuum register
and its empty string denotes the identity operator.

## Gate rules

The primitive rules are universal matrix equalities at arbitrary valid coordinates, including
untouched spectator coordinates. They use forward evolution, `U A = B U`, equivalently
`U A U† = B` for the actual unitary gate matrix.

| Gate | Input operator | Output operator |
| --- | --- | --- |
| H at q | Xq / Yq / Zq | Zq / -Yq / Xq |
| S at q | Xq / Yq / Zq | Yq / -Xq / Zq |
| T at q | Xq / Yq / Zq | (Xq + Yq)/√2 / (Yq - Xq)/√2 / Zq |
| CNOT c t | Xc / Xt / Zc / Zt | Xc Xt / Xt / Zc / Zc Zt |

Products in the table are operator multiplication. The T rule is an exact linear combination,
not a transformation into a single Pauli string. See [Conjugation](../Conjugation.lean) for
the precise scalar expressions and location hypotheses.

## Logical guarantees

`Satisfies A ψ` means `A ψ = ψ`. It applies to unnormalized complex vectors, including zero.
`Triple c A B` states that every vector satisfying A evolves under the actual circuit c to a
vector satisfying B. It does not require an assertion to have a nonzero satisfying vector.

`Intertwines c A B` is the stronger matrix equality `U A = B U`, where U is the actual circuit
matrix. Its soundness theorem yields `Triple c A B`. Sequential composition follows SQIR
execution order. Addition, scalar multiplication and operator multiplication are justified
at the intertwining level before applying soundness.

An arbitrary semantic triple does not imply intertwining. In particular, algebraic rules
cannot be inferred from arbitrary triples with an empty nonzero +1 eigenspace. The source's
well-formed observable class now has a [restricted reverse theorem](contracts/Predicates.md).
The unrestricted definitions and generic forward rules are in [Logic](../Logic.lean).

## Executable symbolic assertions

The [symbolic contract](contracts/Symbolic.md) describes exact four-rational coefficients,
signed Pauli multiplication, finite sums, term collection and certified circuit propagation.
Successful computation yields an `Intertwines` theorem and hence a Hoare triple. The runtime
uses exact arithmetic and explicit failure for unsupported gates; complex matrices occur in
the semantic interpretation and proof, not in the executable representation.

## Generator normalization

The [generator contract](contracts/Stabilizer.md) describes project-local four-phase rows,
fixed-row tableaus and checked bridges from additive assertions. Source-style row operations
and final row permutations preserve exactly the simultaneous +1 eigenspace. Every row,
including signed identities and redundant constraints, is retained. Separate accepted
first-wire certificates and scalar-contradiction diagnostics have their own precise guarantees.

## Stabilizer spaces

The [stabilizer-space contract](contracts/StabilizerSpaces.md) connects binary independence,
commutation and real signs to the dimension of the actual common fixed space, and establishes
pure-product characterization on sufficiently constrained wire partitions.

## Measurement and classical branches

The [measurement contract](contracts/Measurement.md) describes partial classical stores,
unnormalized branch semantics, actual SQIR projectors, phase-aware generator updates and
sound measured-program Hoare rules. Executable paths have a checked semantic bridge to the
complex-vector execution. Source result `true` denotes +Z, hence computational-basis bit zero.

## Certified verification and applications

The [automation contract](contracts/Automation.md) describes exact field arithmetic,
order-independent assertion comparison, classical equivalence and certified whole-program
verification. Both the Clifford and additive paths have soundness proofs for actual matrices.

The [application contract](contracts/Applications.md) covers source graph states, separability,
Toffoli images, Shor9/Steane7 encoders and the eight measured Steane correction cases. Source
benchmark sizes have closed theorem coverage and an actual-output runtime runner.

## Basic examples

[Examples](../Examples.lean) uses the existing SQIR GHZ circuit for explicit two-qubit Bell
and three-qubit GHZ stabilizer reasoning and includes a T-gate case. Bell transports the two
input Z assertions to XX and ZZ; GHZ transports the three input Z assertions to XXX, ZZI
and IZZ. The usual all-zero input and actual prepared states witness these assertions, and
the prepared states are proved nonzero. The T case uses the actual one-qubit plus state and
establishes the normalized X+Y output assertion on its nonzero output. These basic examples
precede the larger certified clients described above.

## Circuit domain and source boundaries

The package reuses `SQIR.Circuit` and its exact unitary matrices. It does not define a second
gate language or a second GHZ preparation implementation. `Fin n` operands and a CNOT
distinctness proof rule out invalid locations. The upstream syntax instead interprets some
invalid applications as identity; equality on those invalid inputs is not claimed here.

Pauli strings use intrinsic width, eliminating malformed lengths. The vacuum case is an
explicit extension of source interfaces that require positive width. The measured-program
layer extends these unitary contracts with explicit branches; density assertions and normalized
conditional-state reasoning remain outside its assertion language.

[Regressions](../../Tests/HeisenbergLogic/docs/Coverage.md) exercise signs, placement and logical
boundaries. [Validation](Validation.md) distinguishes focused checking from whole-project acceptance.
