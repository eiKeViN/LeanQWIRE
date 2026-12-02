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

The later C4–C7 packages add tactic/display-specific procedures when implemented.
Model compilation does not establish their pending automation or editor behavior.
