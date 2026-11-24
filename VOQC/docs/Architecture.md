# VOQC architecture

VOQC implements circuit optimization, gate-set conversion, measured-program simplification,
checked layouts, routing and independent mapping validation. This page locates public entry
points and implementation responsibilities; [contracts](Contracts.md) own semantic guarantees
and the [source map](SourceMap.md) owns upstream correspondence.

## Public entry points and implementation areas

Module paths below are relative to `VOQC/`. Public callers may import `VOQC` or a
source-group facade such as `VOQC.RotationMerging`. Implementation imports use concrete
leaves such as `VOQC.RotationMerging.Matching`.

| Area | Main implementation homes | Contract |
| --- | --- | --- |
| Gate bases and conversion | `GateSet/Basic`, `FullGateSet/Basic`, `IBMGateSet`, `RzQGateSet`, `FullGateSet/RotationBasis` | [Gate representations and conversion](Contracts.md#gate-representations-and-conversion) |
| Circuit traversal and optimizers | `UnitaryListRepresentation/*`, `NotPropagation/Basic`, `HadamardReduction/Basic`, `GateCancellation/FullCancellation`, `RotationMerging/Basic` | [Circuit traversal and optimization](Contracts.md#circuit-traversal-and-optimization); [rational cancellation APIs](contracts/GateCancellation.md) |
| General one-qubit gates | `ChangeRotationBasis`, `Optimize1qGates/Basic`, `Optimize1qGates/Simplify` | [Gate conversion](Contracts.md#gate-representations-and-conversion); [one-qubit optimization](Contracts.md#circuit-traversal-and-optimization) |
| Boolean compilation | `BooleanCompilation/Basic` | [Boolean computation](Contracts.md#boolean-computation) |
| Measured programs | `NonUnitaryListRepresentation`, `PropagateClassical/Basic`, `RemoveZRotationBeforeMeasure/Basic` | [Measured programs](Contracts.md#measured-programs) |
| Layout and graph | `Layouts/IO`, `ConnectivityGraph/Checking`, `ConnectivityGraph/Shapes`, `ConnectivityGraph/Preferences`, `GreedyLayout/Mapping` | [Layouts, connectivity and mapping](Contracts.md#layouts-connectivity-and-mapping) |
| Mapping | `SwapRoute/Totality`, `MappingGateSet/FullAdapter`, `MappingValidation/Basic` | [Layouts, connectivity and mapping](Contracts.md#layouts-connectivity-and-mapping) |
| Public workflows | `Main` and `Main/*` | [Public workflows](Contracts.md#public-workflows) |

## Source groups and dependencies

The [source map](SourceMap.md#source-responsibility-ledger) groups Lean implementation modules
by the 23 upstream responsibilities.
Multi-file groups have an `X.lean` public import facade and an `X/` implementation directory.
The singleton groups remain `IBMGateSet`, `RzQGateSet`, `ChangeRotationBasis` and
`NonUnitaryListRepresentation`. Foundations retain their separate upstream staging paths.

Folders identify maintenance ownership, not independent dependency layers. Implementation
imports must target concrete leaves, such as `VOQC.FullGateSet.Basic`, rather than whole-group
facades. The leaf graph is acyclic, while collapsing it to source groups produces these cycles:

- `GateCancellation`, `HadamardReduction`, `UnitaryListRepresentation`.
- `FullGateSet`, `GreedyLayout`, `Main`, `MappingConstraints`, `MappingGateSet`,
  `MappingValidation`, `Optimize1qGates`, `RzQGateSet`, `SwapRoute`.

For example, `FullGateSet/RotationBasis` uses `RzQGateSet`, which imports `FullGateSet/Basic`;
importing the full `FullGateSet` facade there would create a real module cycle. Keep shared
helpers in one home and import those leaves from other source groups.
