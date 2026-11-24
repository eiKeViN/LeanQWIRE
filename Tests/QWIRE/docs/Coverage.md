# QWIRE tests

Module paths below are relative to `Tests/QWIRE/`; public declaration namespaces need not match
these paths. See [module ownership](../../../QWIRE/docs/ModuleOwnership.md) for the distinction.

| Module | Responsibility |
| --- | --- |
| `Semantics.lean` | Cross-cutting cleanup, unnormalized dynamic branches, off-diagonal inputs and outer circuit contexts. |
| `Contexts/Controls.lean` | Coherent controls versus dynamic dephasing on arbitrary matrices. |
| `Frontend/Regression.lean` | Named/positional resource checking, routing, fresh allocation, binder elimination and renaming. |
| `Oracle/Boolean.lean` | Actual recursive compiler/local lowering, scratch restoration, gate counts and exact export instructions. |
| `Oracle/Ancilla.lean` | Prepared workspace and coherent full oracle cleanup. |
| `Oracle/Arithmetic.lean` | Physical ripple arithmetic, carry cleanup and actual named export. |
| `UnitarySemantics/Amplitude.lean` | Rectangular amplitudes, density bridge and source-style preparation/assertion behavior. |
| `Symmetric.lean` | Feedback-control counterexample and corrected cleanup restrictions; named proofs remain under `QWIRETests.SourceSymmetry`. |
| `Examples/Integration.lean` | Mixed tensor lifting, coherent share and Deutsch–Jozsa width-zero acceptance. |
| `Axioms.lean` | Transitive axiom dependencies of imported QWIRE implementation, regression and staging declarations. |

Use the [QWIRE validation guide](../../../QWIRE/docs/Validation.md) for component builds and
independent export checks, and [whole-project validation](../../../docs/Testing.md) for final
acceptance, the project audit and historical result links.
