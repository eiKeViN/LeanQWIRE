# LeanQWIRE

## Overview

Lean 4 counterparts to the [inQWIRE ecosystem](https://github.com/inQWIRE) for constructing and
verifying quantum circuits, proving algorithm and error-correction examples, and verifying
optimization and routing transformations. QWIRE provides typed compositional circuits;
SQIR provides fixed-register programs; VOQC provides verified compiler transformations.

Mathematical and quantum foundations reuse Mathlib and Physlib, with additions staged in
[ForMathlib](ForMathlib/README.md) and [ForPhyslib](ForPhyslib/README.md).
General computer-science support reuses CSlib; [ForCSlib](ForCSlib/README.md) records its reuse policy.

| Ecosystem project | Scope | Implementation status |
| --- | --- | --- |
| [QWIRE / ReQWIRE](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31) | Typed circuits, density semantics, ancillas and reversible synthesis | [Implemented](QWIRE/docs/SourceCorrespondence.md) |
| [SQIR](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/SQIR) | Fixed-register programs, [algorithm/QEC cases](SQIR/Examples/README.md) and [constructed Shor](SQIR/Shor/README.md) | [Implemented](SQIR/docs/Core.md) |
| [VOQC](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/VOQC) | Optimization, compilation, layouts and routing | [Implemented](VOQC/docs/Coverage.md) |
| [QuantumLib](https://github.com/inQWIRE/QuantumLib) | Mathematical and quantum foundations via Mathlib/Physlib | Foundations reused |
| [VQO](https://github.com/inQWIRE/VQO) | Compilation | Not implemented |
| [Heisenberg-Logic](https://github.com/inQWIRE/Heisenberg-Logic) | Stabilizer reasoning | Not implemented |
| [VyZX](https://github.com/inQWIRE/VyZX) | Diagrammatic reasoning and automation | Not implemented |
| [ViCAR](https://github.com/inQWIRE/ViCAR) | Diagrammatic reasoning and automation | Not implemented |
| [TensorRocq](https://github.com/inQWIRE/TensorRocq) | Diagrammatic reasoning and automation | Not implemented |

Implementation scope is specified by the linked source contracts. Inputs are pinned to QWIRE
`6cb3e5a` and SQIR/VOQC `134fb942` above. Language and ancilla references:
[QWIRE Practice](https://arxiv.org/abs/1803.00699) and [ReQWIRE](https://arxiv.org/abs/1901.10118).

## Getting started

Build from the repository root using the pinned toolchain and dependencies:

```sh
lake exe cache get
lake build
```

Public import entry points:

```lean
import QWIRE
import SQIR
import VOQC
```

Start with [teleportation](SQIR/Examples/Teleport.lean) or
[gate cancellation](VOQC/GateCancellation/Basic.lean). Component guides:
[QWIRE](QWIRE/README.md) · [SQIR](SQIR/README.md) · [VOQC](VOQC/README.md).

[Development](AGENTS.md) · [Validation](docs/Testing.md) · [History](docs/history/README.md).
