# QWIRE architecture

Use this map to choose public imports and locate implementation leaves across typed circuit
construction, matrix semantics, reversible synthesis and examples. [Contracts](Contracts.md)
define guarantees; the [source map](SourceMap.md) records upstream responsibilities and adaptations.

## Public entry points and implementation homes

Import the public interface with `import QWIRE`. Module paths below are relative to `QWIRE/`;
braces and `*` abbreviate member paths. For example `QWIRE.Contexts.Gates.Basic` is a module
path; the public `QWIRE.Gates` namespace remains distinct from it. Group `.lean` entries
re-export their same-named directory's implementation leaves.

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

`Oracle/Arithmetic`, `Examples/HOASExamples` and `Examples/GHZ` have local group entries;
single-file examples and `Symmetric.lean` remain individual modules. `Frontend/` keeps the
named/intrinsically typed and positional interfaces together. `QASM/` keeps syntax,
expression certificates, printing, export and checked adapters together.

## Shared physical soundness and ancilla characterizations

[`Soundness.lean`](../Soundness.lean) is a maintained compatibility facade over two homes:

| Home | Responsibility and dependencies |
| --- | --- |
| [`Denotation/Soundness.lean`](../Denotation/Soundness.lean) | Primitive/circuit CP, safe TP, the bundled safe channel, positive safe-minus-asserted residuals and asserted trace bounds. Imports circuit denotation, not ancilla validity. |
| [`Ancilla/Characterizations.lean`](../Ancilla/Characterizations.lean) | Validity iff asserted TP, success probabilities and validity iff certain success. Imports physical soundness and the validity definition in `Ancilla/Basic.lean`. |

The dependency points from ancilla characterizations to physical denotation laws. Generic gate
equations and QFT soundness import the physical layer directly. The `QWIRE.Soundness` import
interface and declaration names remain available.

## Internal dependencies and similar names

Internal imports select concrete leaves; public aggregators use group entries. Ownership groups
are not strict dependency layers. For example `Contexts/Gate` precedes `Denotation/Circuit`,
while derived `Contexts/Gates/Basic` uses that circuit language. Importing the whole opposite
facade inside these leaves would create a cycle. Shared definitions have one implementation
home and are reused by imports; separate `Shared/` or `Facades/` directories are unnecessary.

Complete directory prefixes distinguish these interfaces:

| Module | Role |
| --- | --- |
| [`Ancilla/Basic.lean`](../Ancilla/Basic.lean) | General circuit validity. |
| [`Oracle/Ancilla.lean`](../Oracle/Ancilla.lean) | Assembled Boolean oracle with prepared workspace and checked cleanup. |
| [`UnitarySemantics/Unitary.lean`](../UnitarySemantics/Unitary.lean) | Unitary circuit syntax and inverse. |
| [`QASM/Unitary.lean`](../QASM/Unitary.lean) | Named serializable unitaries and their emitted interface. |
| [`Oracle/Reversible.lean`](../Oracle/Reversible.lean) | Executable typed elementary IR in `QWIRE.Oracle.Reversible`, with basis permutation, dagger and physical interpretation; compiler/provenance dependencies belong to the oracle layer. |
| [`Symmetric.lean`](../Symmetric.lean) | Source-preservation certificates in `QWIRE.Reversible`; does not import the oracle IR or imply a proved conversion to it. |

## Regression locations and declaration namespaces

Regression modules mirror implementation groups under `Tests/QWIRE/`; the cross-cutting semantic
regression and axiom audit live at its root. [`Tests/QWIRE/Frontend/Regression.lean`](../../Tests/QWIRE/Frontend/Regression.lean)
is test-only and loaded by test/audit aggregates. Its declaration namespace remains
`QWIRE.Frontend.Regression`. [`Tests.QWIRE.Symmetric`](../../Tests/QWIRE/Symmetric.lean) retains
the proof namespace `QWIRETests.SourceSymmetry`. Select imports by module path rather than
declaration namespace.

The [regression index](../../Tests/QWIRE/docs/Coverage.md) records behavior exercised by each
test module; [validation](Validation.md) gives build and independent export checks.
