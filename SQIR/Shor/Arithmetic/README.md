# Shor reversible arithmetic

Reversible addition and modular multiplication with clean workspace, endian bridges
and native resource bounds. The public import entry is `SQIR.Shor.Arithmetic`.

- Locate register conventions: [ModularLayout](ModularLayout.lean) and [ModularWires](ModularWires.lean).
- Implement or review circuit guarantees: [arithmetic contracts](../docs/contracts/Arithmetic.md) and [resources](../docs/contracts/Resources.md).
- Select checks: [arithmetic coverage](../../../Tests/SQIR/Shor/docs/Coverage.md#reversible-arithmetic) and [validation](../docs/Validation.md).

Circuit definitions and the corresponding resource proofs remain together; the parent
[source map](../docs/SourceMap.md) and [architecture](../docs/Architecture.md) locate source responsibilities and imports.
