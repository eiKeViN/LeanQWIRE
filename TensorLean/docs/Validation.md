# TensorLean validation

Run commands from the repository root with the pinned toolchain and dependencies.

```sh
lake build TensorLean
lake build +Tests.TensorLean
```

The first command checks public implementations. The second checks the tensor/expression
regressions and independent public consumers indexed in
[Coverage](../../Tests/TensorLean/docs/Coverage.md). Those examples discriminate support from
the full carrier, raw multiplicity from no-duplicates sums, empty scopes from empty domains,
and structural transformations from changes to tensor values.

Universal semantic preservation is established by the Lean theorems described in
[Contracts](Contracts.md). Finite regression examples exercise consumers and edge cases;
they do not replace those theorems. T1/T2 introduce no external executable checker.

Changes to library roots or regression facades require the existing generated audit wiring.
For final whole-project builds, axiom/coverage checks and Python regressions follow
[Whole-project validation](../../docs/Validation.md). Dated acceptance evidence belongs in
the repository's history directory.
