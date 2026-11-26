# Heisenberg logic regression coverage

[Basic](../Basic.lean) exercises the public [operator and logic contracts](../../../HeisenbergLogic/docs/Contracts.md):
phase-sensitive Pauli algebra and gate rules, register placement, vacuum strings, and the
semantic-triple boundary that prevents unrestricted algebraic Hoare rules.

[Symbolic](../Symbolic.lean) exercises exact coefficient and signed-product computation,
term collection and cancellation, repeated S/T transport, nonadjacent CNOT and spectator
placement, unsupported-phase rejection and the sound expected-output checker. The
[symbolic contract](../../../HeisenbergLogic/docs/contracts/Symbolic.md) states the executable
domain and semantic guarantees. Computed algorithm examples also live in the production
symbolic example module.

The [test aggregate](../../HeisenbergLogic.lean) is imported by the project axiom audit.
Use [validation](../../../HeisenbergLogic/docs/Validation.md) for focused and final checks.
