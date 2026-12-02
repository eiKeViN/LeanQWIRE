# ViCAR

Categorical interfaces for raw diagram syntax, semantic equivalence and proof-producing
rewriting. Raw operations and their laws are separate; lawful hom-setoid quotients
reuse Mathlib categories and monoidal structures.

The public entry point is `import ViCAR`. Foundations, Types, Relations,
Setoids, Cat, finite matrices and Exact/Projective ZX models are implemented,
including explicit tensor choices and semantic interpretations.
Core proof-producing automation supports categorical simplification and rewriting
selected composition intervals. Typed weak/strong foliation and syntactic identity
trimming and monoidal consumer automation are implemented. Editor display remains
in progress; the [Source map](docs/SourceMap.md) records their separate responsibilities.

ViCAR is the first pilot for developing reusable foundations beyond the source ports.

Read [Contracts](docs/Contracts.md) for semantics, [Architecture](docs/Architecture.md)
for interfaces and dependencies, and [Validation](docs/Validation.md) for checks.
The [automation contract](docs/contracts/Automation.md),
[foliation contract](docs/contracts/Foliation.md) and
[monoidal contract](docs/contracts/Monoidal.md) give tactic syntax and examples.
Regressions live in [Tests/ViCAR](../Tests/ViCAR/).
