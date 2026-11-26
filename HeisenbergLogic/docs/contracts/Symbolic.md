# Executable symbolic propagation

This layer computes finite additive Pauli assertions and proves the result correct for actual
SQIR circuits. It builds on the shared [operator and Hoare semantics](../Contracts.md).

## Exact coefficients and assertions

`Symbolic.Coeff` reuses two Mathlib quadratic algebras. The inner generator squares to 2 and
the outer generator squares to -1. Its four rational components represent
`(a + b√2) + i(c + d√2)`. Addition, multiplication, negation and equality are executable exact
arithmetic. `Coeff.invSqrt2` is represented by √2/2, so propagation needs no field inversion.
The complex evaluation ring homomorphism is noncomputable; runtime expressions contain no
complex or real values.

The source's `QC2C` instead uses `(a + b/√2) + i(c + d/√2)`. Its second and fourth rational
coordinates are halved when expressed in this layer's √2 basis. This is a representation
adaptation, not a floating-point approximation. The [field extension](Automation.md#exact-arithmetic-and-comparison)
adds exact division and injective complex evaluation; propagation itself needs only ring operations.

An `Assertion n` is a list of coefficient/Pauli-string terms. Its denotation is the sum of
the exact coefficient evaluations times the existing string matrices. Empty sums, repeated
words and zero coefficients are accepted. Addition, scaling and multiplication have exact
denotation theorems. Signed word multiplication retains the complex factor `i^k`; it never
discards Pauli multiplication phases.

`collectTerms` combines identical words and removes zero coefficients, with a denotation
preservation theorem. This collection operation differs from the upstream
`Normalization.v` stabilizer-generator elimination procedure, covered separately by
[generator normalization](Stabilizer.md).

## Supported circuits and soundness

`Symbolic.forward` consumes the existing `SQIR.Circuit` in execution order and returns an
optional computed assertion. Supported instructions are H, X, Z, CNOT, and rational phase
parameters 0, 1/4, 1/2 and 1. S and T use their existing SQIR constructors. Other rational
phase parameters return failure, even for an empty input assertion or at a circuit suffix.
Input operands remain intrinsically bounded and CNOT operands must be distinct.

Gate propagation first transports local Pauli generators, then their ordered products and
additive combinations. T can produce multiple terms. Collection after each gate limits
duplicate growth; no general polynomial running-time or term-count bound is claimed.

The main theorem has the form:

```lean
forward c a = some b → Intertwines c a.denote b.denote
```

It quantifies over the actual supported circuit and input assertion. No premise assuming the
body's operator correctness is supplied by a caller. Applying the existing `Intertwines.sound`
theorem gives the associated +1-eigenspace Hoare triple. General complex additive assertions
are allowed; Hermiticity and nonzero eigenspaces are not needed for operator transport.

The Boolean `check` compares a computed result with a supplied expected assertion using exact
collected syntax. Term order participates in comparison, so reordered equal sums may fail.
Its soundness theorem yields intertwining, and `check_triple` yields Hoare validity.
Successful checks retain assertion signs and phases. A failed check does not prove
semantic inequivalence. Coefficient evaluation is now proved injective by the field layer;
basis independence and a complete semantic equality decision are not established by this check.
The separate [equality API](Automation.md#exact-arithmetic-and-comparison) supplies order-independent comparison.

## Computed examples and evidence

The [symbolic examples](../../Symbolic/Examples.lean) and
[regressions](../../../Tests/HeisenbergLogic/docs/Coverage.md) exercise computed Bell/GHZ
stabilizers, larger GHZ preparation, repeated T-gate cancellation, nonadjacent CNOT placement
and unsupported-phase rejection. They use the actual SQIR circuits and the generic soundness
theorem. The larger GHZ example is checked symbolically without expanding a dense matrix.

The [exporter](../../../scripts/heisenberg/ExportFixtures.lean) writes actual `forward` outputs
with exact rational components and named circuit instructions. The independent Python checker
compares full operator intertwiners on small registers, including spectators and complex
assertion coefficients. These finite numerical fixtures supplement the universal Lean proofs.
See [validation](../Validation.md#independent-symbolic-output-checks) for commands and metrics.

This layer covers selected additive and reflexive-propagation responsibilities. Generator
normalization and measured programs have their own [generator](Stabilizer.md) and
[measurement](Measurement.md) contracts. Structured predicates and restricted reverse semantics
have their own [contract](Predicates.md). [Stabilizer spaces](StabilizerSpaces.md),
[whole-program automation](Automation.md) and [applications](Applications.md) describe the other clients.
