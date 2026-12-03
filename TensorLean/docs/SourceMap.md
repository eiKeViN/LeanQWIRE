# TensorLean source map

Source: [inQWIRE/TensorRocq](https://github.com/inQWIRE/TensorRocq), revision
[`b572f6f8d1d3551def05527692177806fb48317b`](https://github.com/inQWIRE/TensorRocq/tree/b572f6f8d1d3551def05527692177806fb48317b).
The original MIT notice is retained in [LICENSE-TensorRocq](../LICENSE-TensorRocq).
This ledger records adapted responsibilities; it does not claim a checked cross-language translation.

| Upstream responsibility | Primary Lean home / explicit reuse | Contract | Adaptation |
| --- | --- | --- | --- |
| `Auxillary/*`: list/vector/map/identifier infrastructure needed for T1/T2 | Native Mathlib lists, `Fin`, functions and finite sums | [Representations](Contracts.md) | Positive identifiers are replaced by scoped indices; source helpers are reused by mathematical role. |
| `Tensors/Algebra/*`: scalar algebra and morphisms | Native semirings and homomorphisms | [Scalars and domains](Contracts.md) | Equality-valued native algebra replaces the source's separate setoid hierarchy. Native quotient semirings can serve as scalar types. |
| `Tensors/Summable/*`: selected enumeration, supported values and no-duplicates condition | `TensorLean/Domain.lean` | [Scalars and domains](Contracts.md) | Domains are explicit data; raw lists retain multiplicities, while delta elimination assumes well-formedness. No completeness in the carrier is required. |
| `Tensors/Tensor/*`: typed operations, supported equivalence and matrix interpretation | `TensorLean/Tensor/*` | [Tensor operations](Contracts.md) | Boundaries use `Fin n → A`; finite matrices use the supported boundary subtype. |
| `Tensors/Tensor/Definitions.v`: arity families, copies and port transformations | `TensorLean/Tensor/{Dimensionless,Reindex,Contraction}.lean` | [Tensor operations](Contracts.md) | Fixed-arity tensors extend by zero on mismatch. Associators use `permutation` with `finCongr`; reversed function deltas use native transpose; the identical source wrap variants share `bendOutput`; other join positions use `repartition` and `contract`. Swapped stacking is an input reindexing of `stack`. |
| `Tensors/Syntax/Definitions.v`: scoped expressions, renaming, substitution and flattening | `TensorLean/Expr/*` | [Symbolic expressions](Contracts.md) | Scope indices rule out unbound indices by construction; ordered atom ports are preserved. |
| `Tensors/Syntax/Semantics.v`: interpretation and preservation of expression transformations | `TensorLean/Expr/*` | [Symbolic expressions](Contracts.md) | Valid environments give total semantics. Source zero-on-missing-identifier behavior for malformed raw terms is outside this typed representation. |
| `Tensors/Syntax/*`: delta simplification and variable elimination | `TensorLean/Expr/Delta.lean` | [Symbolic expressions](Contracts.md) | Recursive unit/reflexive-delta cleanup and automatic local constrained-binder elimination have preservation theorems. Arbitrary factor-list constraint discovery/reordering remains a later T8 responsibility. |
| `Tensors/Syntax/Semantics.v`: equation matching/rewrite correctness; `Permutations.v`, `Cospans.v` graph/interface machinery | Subsequent T3/T5/T6/T8 responsibilities | [Plan](../../docs/history/2026-12-03-TensorLean-Plan.md) | T1/T2 do not close all responsibilities of these source files. |
| `Hypergraphs/*`, `Props/*`, `Translation/*`, `Examples/*` | Subsequent T3–T9 responsibilities | [Plan](../../docs/history/2026-12-03-TensorLean-Plan.md) | Hypergraph rewriting, abstract theories, tactics and full source examples remain in their owning packages. |
