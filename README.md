# LeanQWIRE

An experimental Lean 4 project developing counterparts to the semantics, verification methods, and tools in the [inQWIRE ecosystem](https://github.com/inQWIRE).

The initial focus is quantum circuits. The longer-term purpose is to build experience and reusable foundations for larger, integrated formalizations across quantum computing.

## Reference directions

The inQWIRE projects provide a source of problems, specifications, and implementation experience:

| Direction | Reference projects |
| --- | --- |
| Mathematical and quantum foundations | [QuantumLib](https://github.com/inQWIRE/QuantumLib) |
| Circuit languages and semantics | [QWIRE / ReQWIRE](https://github.com/inQWIRE/QWIRE), [SQIR](https://github.com/inQWIRE/SQIR) |
| Compilation and optimization | [VOQC](https://github.com/inQWIRE/SQIR/tree/main/VOQC), [VQO](https://github.com/inQWIRE/VQO) |
| Stabilizer-based reasoning | [Heisenberg-Logic](https://github.com/inQWIRE/Heisenberg-Logic) |
| Diagrammatic reasoning and automation | [VyZX](https://github.com/inQWIRE/VyZX), [ViCAR](https://github.com/inQWIRE/ViCAR), [TensorRocq](https://github.com/inQWIRE/TensorRocq) |

These directions are a reference inventory. Priorities and internal architecture will develop through experiments.

## Implementations

| Implementation | Scope | Tests |
| --- | --- | --- |
| [QWIRE / ReQWIRE](QWIRE/README.md) | Typed circuit construction, matrix semantics, reversible synthesis, and examples | [QWIRETests](QWIRETests/README.md) |
| [SQIR](SQIR/README.md) | Unitary/measured semantics, native compilation, algorithm/QEC cases, and constructed Shor arithmetic/circuits/sampling with executable exact-angle export | [SQIRTests](SQIRTests/README.md) |
| [VOQC](VOQC/README.md) | Verified rational/real gate optimization, Boolean compilation, measured-program passes, layout, routing and validation | [VOQCTests](VOQCTests/README.md) |

Each implementation has its own README with its component inventory, usage, and verification
evidence. Future implementations follow the same structure; this README remains the repository
overview.

## Build

Use the pinned Lean 4.36.0 toolchain and run these commands from the repository root:

```sh
lake exe cache get
lake build
```

The default build checks all implementations, semantic regressions, and project axiom dependencies.
The [whole-project audit](ProjectTests/README.md) includes every implementation and test package.
See the [SQIR core ledger](docs/SQIRCoreCompletion.md) and
[VOQC completion ledger](docs/VOQCCompletion.md) for source responsibilities and boundaries. The [algorithm/QEC ledger](docs/SQIRExamples.md)
tracks the algorithm/QEC examples. The [Shor implementation ledger](docs/ShorCompletion.md)
records completed arithmetic, actual native circuit generation, sampling, resource bounds and execution interfaces.
The [Shor mathematics ledger](docs/ShorMathematics.md) records the implemented mathematical
interfaces, their downstream consumers and remaining proof obligations.
See [development guidance](AGENTS.md) for code placement and contribution requirements.
