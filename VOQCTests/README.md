# VOQC tests

Executable regressions for [VOQC cancellation](../VOQC/README.md): nonadjacent disjoint-wire
pairs, cascading cancellations, CNOT pairs, overlapping-gate barriers, retained operand order,
and the empty zero-qubit circuit. The semantic checks use the general exact matrix theorem,
which applies to arbitrary register inputs and all coherences.

Run `lake build VOQCTests` from the repository root; the default build includes these tests.
