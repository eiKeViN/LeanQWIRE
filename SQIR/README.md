# SQIR fixed-register core

A Lean counterpart of the **H/X/Z/CNOT fragment** of [SQIR](https://github.com/inQWIRE/SQIR),
with explicit register positions and exact complex matrix semantics. This is an initial slice
of SQIR, rather than a complete implementation of its rotation and measurement languages.

| Component | Modules | Checked contract |
| --- | --- | --- |
| Register and gate syntax | `Syntax.lean` | Basis assignments `Fin n → Bool`; bounded operands; distinct CNOT control and target; explicit supports. |
| External operand checking | `Syntax.lean`, `Frontend.lean` | A raw natural-index program is accepted exactly when every gate is in range and CNOT operands differ; checking retains gate count, gate names, and operand order. |
| CNOT register action | `Register.lean` | Target XOR, all other positions unchanged, involution, and disjoint basis operations commute. |
| Matrix and channel semantics | `Semantics.lean` | Local H/X/Z embedding; CNOT permutation matrix; execution-order multiplication; exact gate involutions and disjoint-support commutation; dagger inversion; CP and trace-preserving density semantics. |

Import `SQIR`. Run `lake build SQIR SQIRTests` from the repository root. The [tests](../SQIRTests/README.md)
exercise invalid operand rejection, zero-width identity, basis-state routing, execution order,
and coherent matrix entries. The [VOQC cancellation pass](../VOQC/README.md) consumes this core.

The register embedding and permutation operators are staged for Mathlib in
`ForMathlib/LinearAlgebra/Matrix/LocalUnitary.lean`; gates reuse Physlib's existing matrices.
The density semantics uses Physlib's `MatrixMap.conj` and the shared composition bridge.

## Source correspondence

Reference: [`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f).

| Source responsibility | Lean counterpart |
| --- | --- |
| `SQIR/SQIR.v`: `ucom`, natural operands, `uc_well_typed` and its Boolean checker | `Gate`, `Circuit`, `RawGate`, `RawCircuit` and their checked lowering. |
| `SQIR/UnitarySem.v`: padding, CNOT evaluation, execution-order `uc_eval`, exact equivalence | `Matrix.unitaryAt`, `Matrix.unitaryPerm`, `Gate.matrix`, `Circuit.matrix` and `Circuit.channel`. |
| `SQIR/UnitaryOps.v`: inversion of unitary programs | `Circuit.dagger` and both exact cancellation laws for this involution gate set. |

## Coverage boundaries

The internal language uses intrinsic finite positions and a CNOT separation proof. Raw operands
are checked before conversion. It does not reproduce the source's zero-matrix semantics for
invalid natural operands. Register basis indices are functions with explicitly labeled positions;
no unproved conversion to the source's `Fin (2^n)` or its bit-endianness convention is assumed.

The empty gate list denotes identity at every width, including zero. In the source unitary
language, `SKIP` is `ID 0` and no unitary program is well typed at dimension zero. This is a deliberate
adaptation of the list interface.

The initial named gate set has H, X, Z and CNOT. It does not yet include S, arbitrary rotations,
measurement, reset, general control flow, routing synthesis or algorithm-level examples.
It is not the entire Clifford gate set. Matrix equalities here are exact and retain global phase;
channel theorems quantify over arbitrary matrices. No cross-assistant equivalence is claimed.
