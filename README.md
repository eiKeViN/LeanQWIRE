# LeanQWIRE

## Overview

Lean 4 counterparts to the [inQWIRE ecosystem](https://github.com/inQWIRE), developing checked
circuit semantics, verification, compilation and reusable quantum foundations.

Source-responsibility groups have public import entry points; implementation and regression
files are organized under their owning groups. Public declaration namespaces remain unchanged.

Use the pinned toolchain from the repository root:

```sh
lake exe cache get
lake build
```

[Development](AGENTS.md) · [Validation](docs/Testing.md) · [History](docs/history/README.md).
Foundations are staged in [ForMathlib](ForMathlib/README.md),
[ForPhyslib](ForPhyslib/README.md) and [ForCSlib](ForCSlib/README.md).

## Sources

| Ecosystem project | Scope | Implementation status |
| --- | --- | --- |
| [QWIRE / ReQWIRE](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31) | Typed circuits, density semantics, ancillas and reversible synthesis | [Implemented counterpart](QWIRE/README.md); [regressions](QWIRETests/README.md). |
| [SQIR](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/SQIR) | Fixed-register programs, algorithm/QEC cases and constructed Shor | [Implemented counterpart](SQIR/README.md), including [examples](SQIR/Examples/README.md) and [Shor](SQIR/Shor/README.md); [regressions](SQIRTests/README.md). |
| [VOQC](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/VOQC) | Optimization, compilation, layouts and routing | [Implemented counterpart](VOQC/README.md); [regressions](VOQCTests/README.md). |
| [QuantumLib](https://github.com/inQWIRE/QuantumLib) | Mathematical and quantum foundations | No standalone port; existing Mathlib, Physlib and CSlib foundations are reused. |
| [VQO](https://github.com/inQWIRE/VQO) | Compilation | Not implemented. |
| [Heisenberg-Logic](https://github.com/inQWIRE/Heisenberg-Logic) | Stabilizer reasoning | Not implemented. |
| [VyZX](https://github.com/inQWIRE/VyZX) | Diagrammatic reasoning and automation | Not implemented. |
| [ViCAR](https://github.com/inQWIRE/ViCAR) | Diagrammatic reasoning and automation | Not implemented. |
| [TensorRocq](https://github.com/inQWIRE/TensorRocq) | Diagrammatic reasoning and automation | Not implemented. |

Implementation inputs are pinned to QWIRE `6cb3e5a` and SQIR/VOQC `134fb942` above.
Language and ancilla references: [QWIRE Practice](https://arxiv.org/abs/1803.00699) and
[ReQWIRE](https://arxiv.org/abs/1901.10118). Lean/dependency versions are fixed by
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

Implemented status refers to the checked source-responsibility contracts in
[QWIRE](QWIRE/docs/SourceCorrespondence.md), [SQIR core](SQIR/docs/Core.md),
[examples](SQIR/Examples/docs/Coverage.md), [Shor](SQIR/Shor/docs/Implementation.md) and
[VOQC](VOQC/docs/Coverage.md). These are Lean counterparts, not a Coq-to-Lean translation or
machine-checked cross-assistant equivalence. Upstream admitted proofs/postulates are not imported
as axioms. [Review snapshots](docs/history/SourceReviews.md) preserve historical findings.
