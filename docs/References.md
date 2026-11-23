# Sources and reference directions

Fixed implementation inputs:

- QWIRE/ReQWIRE: [inQWIRE/QWIRE at 6cb3e5acdf3cc7351ac839c2339f5124a160cc31](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31).
- Language: [QWIRE Practice](https://arxiv.org/abs/1803.00699).
- Ancilla assertions and reversible computation: [ReQWIRE](https://arxiv.org/abs/1901.10118).
- SQIR/VOQC: [inQWIRE/SQIR at 134fb942265091baa3e3972f78f72da41827351f](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f).
- Lean/dependencies: `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`.

These are Lean counterparts with checked source-responsibility contracts, not a Coq-to-Lean
translation or machine-checked cross-assistant equivalence. Current component contracts belong
to [QWIRE](../QWIRE/docs/SourceCorrespondence.md), [SQIR](../SQIR/docs/Core.md),
[examples](../SQIR/Examples/docs/Coverage.md), [Shor](../SQIR/Shor/docs/Implementation.md)
and [VOQC](../VOQC/docs/Coverage.md). [Review snapshots](history/SourceReviews.md) preserve
historical findings. Upstream admitted proofs/postulates are not imported as axioms.

## Other ecosystem reference directions

These are reference projects, not additional completion claims:

| Direction | Projects |
| --- | --- |
| Mathematical and quantum foundations | [QuantumLib](https://github.com/inQWIRE/QuantumLib) |
| Compilation | [VQO](https://github.com/inQWIRE/VQO) |
| Stabilizer reasoning | [Heisenberg-Logic](https://github.com/inQWIRE/Heisenberg-Logic) |
| Diagrammatic reasoning and automation | [VyZX](https://github.com/inQWIRE/VyZX), [ViCAR](https://github.com/inQWIRE/ViCAR), [TensorRocq](https://github.com/inQWIRE/TensorRocq) |
