# VyZX validation

Use the fixed project environment described by [whole-project validation](../../docs/Validation.md).
From the repository root, focused verification builds the actual public and test entries:

```sh
lake build VyZX +Tests.VyZX
```

Whole-project acceptance requires `lake build`, generated audit wiring, the transitive
axiom audit, fresh audit coverage and the project audit regression tests described in
the root guide. The component and its regression leaves must be imported by the public
facades. New facade or library changes use the existing audit generator.

[Regression coverage](../../Tests/VyZX/docs/Coverage.md) records semantic responsibilities.
The independent checker under `scripts/vyzx/` compares actual Lean semantic outputs
with independently written primitive matrices; its concrete commands and numerical
budgets are recorded with the accepted fixtures. Finite checks supplement universal
kernel-checked matrix theorems and do not prove Coq-to-Lean equivalence.

Dated run results and independent review conclusions live in
[project history](../../docs/history/README.md), tied to the reviewed source revision.

## Independent actual-output matrix checks

```sh
python -B -m scripts.vyzx.check_semantics
```

This standard-library Python checker runs the Lean exporter and parses its actual
`ZX.denote` entries. Export uses kernel-justified simplification; unsupported residual
arithmetic is rejected. The checker independently defines primitive matrices, tensor
and sequence operations, then evaluates the exported exact arithmetic expressions
numerically. Labels put coordinate zero first (big endian). The bounded corpus and
entry count are printed by the checker; its maximum absolute entry error must be at
most `1e-10`. Wrong sequence order and nonunit scalar factors have explicit negative
checks. This tolerance is finite evidence only; the universal statements are Lean
matrix theorems. Optional `--output PATH` checks an already saved exporter transcript.
