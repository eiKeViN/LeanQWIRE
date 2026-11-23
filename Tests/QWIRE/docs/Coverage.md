# QWIRE tests

Module paths below are relative to `Tests/QWIRE/`; moved files retain their public declaration
namespaces. See [module ownership](../../../QWIRE/docs/ModuleOwnership.md) for the distinction.

| Module | Responsibility |
| --- | --- |
| `Semantics.lean` | Cross-cutting cleanup, unnormalized dynamic branches, off-diagonal inputs and outer circuit contexts. |
| `Contexts/Controls.lean` | Coherent controls versus dynamic dephasing on arbitrary matrices. |
| `Frontend/Regression.lean` | Named/positional resource checking, routing, fresh allocation, binder elimination and renaming; formerly under the production tree, now test-only. |
| `Oracle/Boolean.lean` | Actual recursive compiler/local lowering, scratch restoration, gate counts and exact export instructions. |
| `Oracle/Ancilla.lean` | Prepared workspace and coherent full oracle cleanup. |
| `Oracle/Arithmetic.lean` | Physical ripple arithmetic, carry cleanup and actual named export. |
| `UnitarySemantics/Amplitude.lean` | Rectangular amplitudes, density bridge and source-style preparation/assertion behavior. |
| `Symmetric.lean` | Feedback-control counterexample and corrected cleanup restrictions; named proofs remain under `QWIRETests.SourceSymmetry`. |
| `Examples/Integration.lean` | Mixed tensor lifting, coherent share and Deutsch–Jozsa width-zero acceptance. |
| `Axioms.lean` | Transitive implementation, regression and staging axiom audit. |

Run `lake build +Tests.QWIRE` from the repository root. These modules run in the default
`lake build`; see [validation](../../../QWIRE/docs/Validation.md) for commands and dated results.
