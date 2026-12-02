# ViCAR validation

Run commands from the repository root with its pinned dependencies. Setup and final
whole-project checks follow [Whole-project validation](../../docs/Validation.md).

For the categorical interfaces, concrete consumers and semantic regressions:

```sh
lake build ViCAR +Tests.ViCAR +Tests.ForMathlib
```

Successful compilation checks the selected theorem statements and generated proof terms.
[Regression coverage](../../Tests/ViCAR/docs/Coverage.md) identifies which behaviors are
exercised. In particular, relation/equality mismatch, representative choice, naturality
descent and law availability are semantic checks rather than import-only smoke tests.
The [shared mathematical suites](../../Tests/ForMathlib/README.md) exercise the
extracted foundations without importing ViCAR, including exponentials in a category
proved to have no terminal object, and both positive and negative natural-isomorphism cases.
They also include the diamond-lattice pair-specific counterexample, a native functor
internal-Hom counterexample, relational biproduct block composition and the distinction
between the two relation tensors' distributivity properties. Lawless raw diagrams are
tested through actual native cone/cocone universal maps and their Type interpretations.

The default project targets include ViCAR and the regression aggregate. After changing
roots or regression facades, regenerate the audit wiring and then run the full build,
audit coverage guard and project Python regressions described in the root guide.

Matrix and ZX consumer checks can be selected directly:

```sh
lake build +Tests.ForMathlib.Matrix +Tests.ForMathlib.MatrixFiniteSupport
lake build +Tests.ViCAR.Matrix +Tests.ViCAR.MatrixProjective +Tests.ViCAR.ZX
lake build +Tests.ViCAR.ZXInterpretation +Tests.ViCAR.ZXSemanticAcceptance
```

These checks exercise arbitrary finite matrix laws, independent mathematical
consumers, actual ZX quotient reasoning, casts and scalar-policy distinctions.
Source block-sum boundary cases have kernel-checked regressions. The matrix
interpretation checks include operation preservation and reflection back to the
original ZX relations; they do not require an external numerical oracle.

Core automation checks can be selected directly:

```sh
lake build +Tests.ViCAR.Automation
```

The [automation suite](../../Tests/ViCAR/Automation.lean) invokes the actual tactics
on native categories, generic raw relations, setoid maps and Exact/Projective ZX.
It checks repeated occurrence selection, reversed rules, local equations, retained
conditional obligations and rejection of invalid intervals, mismatched relations
and unavailable laws. These are kernel-checked proof consumers and guarded failures;
successful model imports alone do not establish tactic behavior.

Typed foliation can be checked independently:

```sh
lake build +Tests.ViCAR.Foliation
```

This suite exercises actual weak/strong/trim commands, output consumed by later
rewriting, unequal parallel depths, local selection, opaque and structural atoms,
zero-wire ZX and missing-law rejection. The [foliation contract](contracts/Foliation.md)
distinguishes syntactic shape guarantees from mathematical interpretation.
Monoidal consumer automation can be checked independently:

```sh
lake build +Tests.ViCAR.MonoidalAutomation
```

These actual consumers exercise native/raw/finite-matrix and Exact/Projective ZX
coherence, pentagon/triangle, arbitrary atoms, arithmetic structural transports,
interchange, normal-form continuation and goal isolation. Guarded negative clients
reject unavailable laws, distinct atoms, wrong permutations and scalar mismatches.
The same suite checks uncurrying with genuinely lawless indices. See the
[monoidal contract](contracts/Monoidal.md) for the recognition/transport boundary.
Editor display remains a separate pending procedure.
