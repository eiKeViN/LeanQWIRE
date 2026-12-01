# ViCAR

Categorical interfaces for raw diagram syntax, semantic equivalence and proof-producing
rewriting. Raw operations and their laws are separate; lawful hom-setoid quotients
reuse Mathlib categories and monoidal structures.

The public entry point is `import ViCAR`. C1 foundations and C2 Types, Relations,
Setoids and Cat models are implemented, including two tensor choices and universal
constructions. Automation, matrix/ZX integration and display remain in progress;
the [Source map](docs/SourceMap.md) records their separate responsibilities.

ViCAR is the first pilot for developing reusable foundations beyond the source ports.

Read [Contracts](docs/Contracts.md) for semantics, [Architecture](docs/Architecture.md)
for interfaces and dependencies, and [Validation](docs/Validation.md) for checks.
Regressions live in [Tests/ViCAR](../Tests/ViCAR/).
