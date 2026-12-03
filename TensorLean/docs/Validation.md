# TensorLean validation

Run commands from the repository root with the pinned toolchain and dependencies.

```sh
lake build TensorLean
lake build +Tests.TensorLean
```

The first command checks public implementations. The second checks the tensor/expression/graph
regressions and independent public consumers indexed in
[Coverage](../../Tests/TensorLean/docs/Coverage.md). Those examples discriminate support from
the full carrier, raw multiplicity from no-duplicates sums, empty scopes from empty domains,
and structural transformations from changes to tensor values.

Universal semantic preservation is established by the Lean theorems described in
[Contracts](Contracts.md). Finite regression examples exercise consumers and edge cases;
they do not replace those theorems. These layers introduce no external executable checker.

Changes to library roots or regression facades require the existing generated audit wiring.
For final whole-project builds, axiom/coverage checks and Python regressions follow
[Whole-project validation](../../docs/Validation.md). Dated acceptance evidence belongs in
the repository's history directory.

## Finite gluing performance

After building the public import, run:

```sh
lake env lean --run scripts/tensorlean/BenchmarkGluing.lean
```

The script constructs chains of vertex identifications, enumerates their native quotients
with recursive or cached finite-relation decisions, asserts one resulting class and prints
CSV timing in milliseconds. The cached path also exercises larger chains. This measures
quotient enumeration, separately from elaboration and kernel checking; it does not benchmark
the graph matching engine planned for T4. Timings depend on the host and concurrent work.
