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

For combined consumers through the public `import ViCAR` entry:

```sh
lake build +Tests.ViCAR.Acceptance
```

These clients combine rewriting, foliation, monoidal normalization and display with
native Types, rectangular/empty matrices and actual ZX semantics. They check raw
relations and native quotient continuations, including scalar-policy isolation.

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

## Diagram extraction and frontend

```sh
lake build +Tests.ViCAR.Display +Tests.ViCAR.DisplayExamples
npm --prefix ViCAR/widget ci
npm --prefix ViCAR/widget run typecheck
npm --prefix ViCAR/widget test
npm --prefix ViCAR/widget run build:check
```

The Lean clients inspect actual elaborated morphisms and their typed endpoints.
The frontend checks independently exercise connectivity, tensor order, unequal
braiding blocks, scalar/empty boundaries, bounded layout, export sizing and superseded requests.
`build:check` compares the checked-in widget module with a fresh in-memory build
without replacing it. After editing frontend sources, run
`npm --prefix ViCAR/widget run build`, then repeat these checks and rebuild Lean.
Ordinary Lean consumers do not need Node because the generated module is committed.

Feed actual Lean extraction results into the independent layout expectations:

```sh
lake env lean scripts/vicar/ExportDisplayFixtures.lean > /tmp/vicar-display.json
VICAR_DISPLAY_FIXTURES=/tmp/vicar-display.json npm --prefix ViCAR/widget test
```

Without that environment variable, `npm test` explicitly skips the cross-language
fixture check. The exporter and consumer together check opaque rectangular arrows,
ordered composition/tensor branches, unequal braidings, empty identities, symbolic
registers, large-register collapse and nullary scalars.

Use Node 24 with the committed npm lockfile. The frontend imports React and Infoview
from the editor at runtime; its build-time interface version matches the pinned
ProofWidgets dependency. The [display contract](contracts/Display.md) explains the
expression/port protocol and rendering limits.

## Live editor acceptance

Open [DisplayExamples.lean](../../Tests/ViCAR/DisplayExamples.lean) with the official
Lean extension and Infoview. Check the native example before and after its rewrite,
pause the panel while moving between those positions, then resume it. Shift-click
`f` in the goal to inspect the selected morphism. Check the Types crossing, actual
ZX crossing with unequal blocks, symbolic register bundles and zero-wire scalar.
Move across the raw-to-quotient normalization example and check that its selected
Exact policy and three-wire boundaries remain visible. Download PNGs from ordinary,
selected, wide and zero-wire diagrams; the full styled SVG should be represented.
Both sides must update from their actual goal state, and unsupported selections
must not be presented as a proved equality.

The automated editor procedure uses a local code-server with the official Lean
extension, Chromium, Python Playwright and Pillow for inspecting PNG downloads.
It drives the actual Infoview rather
than a simulated panel. With those tools already installed:

```sh
python scripts/vicar/check_editor.py \
  --code-server /path/to/code-server \
  --browser /path/to/chromium \
  --extensions-dir /path/to/extensions \
  --report /tmp/vicar-editor.json --screenshots
```

The caller's Elan/PATH selects the project toolchain. The driver uses a temporary
editor profile and isolated workspace, opens the actual project file by absolute
path, and defaults to four language-server threads. It changes no source files
and writes its JSON report, server log, downloaded PNGs and optional screenshots
beside the report path. Export scales the complete image to at most 16,777,216 pixels total
and 16,384 pixels on either axis. The driver checks actual PNG bytes, dimensions,
nonuniform pixels and the theme background, including diagrams wider than the panel.
[Historical acceptance](../../docs/history/README.md)
records tested versions, outcomes and evidence limitations.
