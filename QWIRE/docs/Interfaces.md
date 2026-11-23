# QWIRE and ReQWIRE

Module paths below are relative to `QWIRE/`; braces and `*` abbreviate member paths.
For example `QWIRE.Contexts.Gates.Basic` is a module path; the public `QWIRE.Gates` namespace remains unchanged.
Group entries are import facades; implementation homes and retained name exceptions are recorded in
[module ownership](ModuleOwnership.md).

The implementation connects typed circuit construction, matrix semantics, reversible synthesis,
and concrete examples through checked Lean theorems.

| Component | Group entry | Implementation leaves |
| --- | --- | --- |
| Wire kinds, primitive gates and coherent controls | `Contexts.lean` | `Contexts/Types`, `Contexts/ControlledUnitary`, `Contexts/Gate`, `Contexts/Gates/*` |
| Named resources, routing, fresh allocation and first-order lowering | `Frontend.lean` | `Frontend/{Pattern,Program,Fresh,Renaming,DeBruijn}` |
| Density denotation, CP/TP and classical-wire support | `Denotation.lean` | `Denotation/{Circuit,Soundness,Classical}` |
| Circuit contexts, repetition and tensor lifting | `Composition.lean` | `Composition/{Context,Combinators}` |
| Structural and concrete gate equations | `Equations.lean` | `Equations/{Basic,Gates}` |
| Unitary syntax, dagger and rectangular amplitudes | `UnitarySemantics.lean` | `UnitarySemantics/{Unitary,Amplitude}` |
| Ancilla validity, register preparation and acceptance characterizations | `Ancilla.lean` | `Ancilla/{Basic,Prepare,Characterizations}`; corrected source symmetry is `Symmetric.lean` |
| Boolean compute–uncompute and local NOT/CNOT/Toffoli synthesis | `Oracle.lean` | `Oracle/{Boolean,Compiler,Network,Primitives,Reversible,Physical,Ancilla}` |
| Reversible ripple arithmetic and export | `Oracle/Arithmetic.lean` | `Oracle/Arithmetic/{Basic,Physical,Export}` |
| OpenQASM syntax, named controls, static/dynamic export and layouts | `QASM.lean` | `QASM/*` |
| Circuit examples | `Examples.lean` | `Examples/HOASExamples/*`, `Examples/GHZ/*` and single-file examples |

Import the public interface with `import QWIRE`. Build from the repository root with the pinned Lean 4.36.0 toolchain:

```sh
lake exe cache get
lake build
```

The default build checks the implementation, executable semantic regressions, and transitive axiom
dependencies of all imported project declarations. The axiom whitelist is `propext`,
`Classical.choice`, and `Quot.sound`.

See [source correspondence](SourceCorrespondence.md), [validation](Validation.md), and the
[independent parity review](../../docs/history/SourceReviews.md) for the exact implemented contracts and evidence.
A concrete counterexample to an admitted source-symmetry claim and the corrected condition are
recorded in [SourceSymmetry.md](SourceSymmetry.md). Correspondence and export boundaries are
collected at the ends of those documents.

The semantic regressions and axiom audit are in [Tests.QWIRE](../../Tests/QWIRE/README.md).
