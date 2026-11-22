# VOQC tests

Executable regressions for [VOQC cancellation](../VOQC/README.md): nonadjacent disjoint-wire
pairs, cascading cancellations, CNOT pairs, overlapping-gate barriers, retained operand order,
and the empty zero-qubit circuit. The semantic checks use the general exact matrix theorem,
which applies to arbitrary register inputs and all coherences.

`FullCancellation.lean` checks the public `VOQC.cancelGates` entry point on all nine named source
propagation families, with literal and intervening-gap fixtures. It checks matcher guards,
first-rule priority, and the final-gap placement in the CNOT/H rule; rejects feedback and
wrong-operand matches; and exercises negative/periodic phases, Z normalization, T²=S, true
adjoint cancellation, and rejection of malformed zero-phase instructions before optimization.
Expected instruction lists are verified by kernel reduction (`decide +kernel`).

Run `lake build VOQCTests` from the repository root; the default build includes these tests.
