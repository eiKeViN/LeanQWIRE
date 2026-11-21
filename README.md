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

## QWIRE and ReQWIRE

The implementation connects typed circuit construction, matrix semantics, reversible synthesis,
and concrete examples through checked Lean theorems.

| Component | Main modules |
| --- | --- |
| Named linear resources, patterns, fresh allocation, box/unbox and alpha-renaming | `Frontend/` |
| First-order positional lowering and semantic preservation | `Frontend/DeBruijn.lean` |
| Safe/asserted density semantics, CP/TP and classical-wire soundness | `Circuit.lean`, `Soundness.lean`, `Classical.lean` |
| Arbitrary coherent controls, dagger, rectangular amplitude semantics and channel bridge | `ControlledUnitary.lean`, `Unitary.lean`, `Amplitude.lean` |
| Ancilla validity, success probabilities, register preparation and verified cleanup | `Ancilla.lean`, `Prepare.lean`, `Symmetric.lean` |
| Recursive Boolean compute–uncompute compilation to local NOT/CNOT/Toffoli gates | `Oracle/Compiler.lean`, `Physical.lean`, `Ancilla.lean` |
| Arbitrary-width reversible ripple addition with clean carry workspace | `Oracle/Arithmetic.lean`, `ArithmeticPhysical.lean` |
| Named OpenQASM syntax, static/dynamic compilation, recursive controls and output layouts | `QASM/` |
| Coin/Bell preparation, Deutsch, arbitrary-size GHZ, teleportation and other examples | `Examples/` |

Import the public interface with `import LeanQWIRE`. Build with the pinned Lean 4.36.0 toolchain:

```sh
lake exe cache get
lake build
```

The default build checks the implementation, executable semantic regressions, and transitive axiom
dependencies of all imported project declarations. The axiom whitelist is `propext`,
`Classical.choice`, and `Quot.sound`.

See [source correspondence](docs/Sources.md), [validation](docs/Validation.md), and the
[independent parity review](docs/ParityReview.md) for the exact implemented contracts and evidence.
A concrete counterexample to an admitted source-symmetry claim and the corrected condition are
recorded in [SourceSymmetry.md](docs/SourceSymmetry.md). Correspondence and export boundaries are
collected at the ends of those documents.
