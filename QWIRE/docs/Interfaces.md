# QWIRE and ReQWIRE

Module paths below are relative to `QWIRE/`.
Public entry points may be import facades; actual implementation homes are recorded in
[module ownership](ModuleOwnership.md).

The implementation connects typed circuit construction, matrix semantics, reversible synthesis,
and concrete examples through checked Lean theorems.

| Component | Main modules |
| --- | --- |
| Named linear resources, patterns, fresh allocation, box/unbox and alpha-renaming | `Frontend/` |
| First-order positional lowering and semantic preservation | `Frontend/DeBruijn.lean` |
| Safe/asserted density semantics, CP/TP and classical-wire soundness | `Circuit.lean`, `Soundness.lean`, `Classical.lean` |
| Arbitrary coherent controls, dagger, rectangular amplitude semantics and channel bridge | `ControlledUnitary.lean`, `Unitary.lean`, `Amplitude.lean` |
| Ancilla validity, success probabilities, register preparation and verified cleanup | `Ancilla.lean`, `Prepare.lean`, `Symmetric.lean` |
| Recursive Boolean compute–uncompute compilation to local NOT/CNOT/Toffoli gates | `Oracle/Compiler.lean`, `Oracle/Physical.lean`, `Oracle/Ancilla.lean` |
| Arbitrary-width reversible ripple addition with clean carry workspace | `Oracle/Arithmetic.lean`, `Oracle/ArithmeticPhysical.lean` |
| Named OpenQASM syntax, static/dynamic compilation, recursive controls and output layouts | `QASM/` |
| Coin/Bell preparation, Deutsch, arbitrary-size GHZ, teleportation and other examples | `Examples/` |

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

The semantic regressions and axiom audit are in [QWIRETests](../../QWIRETests/README.md).
