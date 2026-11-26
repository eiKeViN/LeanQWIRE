# Oracle assembly and native compilation

This contract covers symbolic oracle assembly, source invariants, inversion and actual native lowering.

Reference: `OQASM.v` and `OQASMProof.v` at the [pinned VQO source](../SourceMap.md).
Public import: `VQO.OQASM`; [the facade](../../OQASM.lean) selects the public interfaces.

## Source state and execution

`Pos sizes = Σ x : Fin r, Fin (sizes x)` identifies each logical bit. `Phase k` is the residue ring
`ZMod (2^k)`, measured in full turns. `Val.nor bit phase` and `Val.phi phase relative` retain scalar
phases explicitly. `State.denote` is the independently defined product of the actual local complex
amplitudes, indexed through a finite logical-to-physical equivalence.

The source evaluator contains no native compiler or matrix execution. RZ/RRZ update exact phase
residues; QFT/RQFT act on binary suffix phases; shifts/reversal permute source values. A Phi
register's `FourierConsistent` invariant exhibits an actual Boolean word whose suffix fractions
produce every relative phase, including the Hadamard tail. It is not an assumed implementation
correctness predicate.

`Typed.eval_invariant` proves mode and Fourier consistency for the actual symbolic evaluator.
`Typed.eval_inverse` proves `e.inverse.eval (e.eval s) = s`, retaining every complete symbolic value.
The SR/SRR case constructs the updated finite Boolean word using BitVec addition/subtraction,
including wraparound.

## Native compiler and final theorem

`Compiler.compile L e : Option (Compiled sizes)` generates ordinary executable rational-angle
U3/CNOT instructions and returns `layoutOut`. It validates prefix lengths, control freshness
of the emitted circuit and exact layout neutrality. QFT uses the existing **unreversed** Fourier
core on the selected prefix and actual H gates on the remaining coordinates. RQFT emits its
actual adjoint. Shifts/reversal emit no physical gates and change the layout; later operands use
that changed placement.

`Typed.compile_exists` proves that every typed, well-formed expression passes these checks.
`Typed.compile` is the total proof-indexed interface: it retrieves data from this same ordinary
executable compiler. It does not choose an unspecified implementation.

For `Typed sizes env e final`, source well-formedness, `e.Precise k`,
`env.WellFormed k sizes` and `State.Invariant env s`, `Typed.compile_sound` proves

\[
\operatorname{matrix}(\operatorname{compile}(e,L))\,
  \operatorname{denote}(L,s)
=\operatorname{denote}(L_{\mathrm{out}},\operatorname{eval}(e,s)).
\]

The equation is exact complex-vector equality. It includes scalar phases and spectators;
sequential and controlled cases derive intermediate invariants and body correctness internally.
No premise assumes a correct quantum implementation or correct intermediate execution.

### Precision and source-rule adaptations

- `Precise` retains the conservative source bounds: rotation index `q<k`, series `q+1<k`,
  and QFT prefix `b<k`. Existing Phi modes additionally satisfy `b≤sizes x` and `b<k`
  through `ModeEnv.WellFormed`. The latter condition applies even to untouched Phi spectators;
  the source's general compiler theorem did not require that global spectator precision bound.
  The closed finite-precision theorem therefore has an explicit conservative input restriction;
  primitive skip/layout/rotation bridges have their individually stated broader domains.
- `Neutral` is exact finite-permutation neutrality. It accepts safe bodies beyond the original
  syntactic shift-stack check. Typed controls still require a fresh normal-mode control and a
  body that returns to the same mode environment.
- Intrinsic coordinates replace unbounded source operands. Empty skip needs no dummy wire;
  zero-width identities and total natural-number edge behavior are explicit extensions.
- The compiler uses its own actual gate constructions; source helper declarations and emitted
  gate lists need not be identical. The [coverage scope](../SourceMap.md#scope-and-evidence) states
  the source-correspondence boundary.

## Local execution certificates

`OQASM.Ready` and [its finite checker](../../OQASM/Domain.lean) state per-instruction source-value,
precision, inverse-Fourier consistency, fresh-control and layout-neutrality requirements.
Sequencing checks the actual symbolic intermediate state. `Domain.check_iff` decides exactly
this certificate; `Ready.compile_exists` and `Ready.compile_correct` prove actual lowering
and exact vector semantics. This local interface permits arbitrary untouched Phi spectators
and has its own explicit precision bounds, independently of the global typed-state theorem above.
It is a sufficient execution domain, not a characterization of every physically correct circuit.

The [PQASM extension](PQASM.md#native-lowering-and-execution-domain) reuses this local interface
and [the H transition proofs](../../OQASM/Hadamard.lean). Their maintenance home remains OQASM.

For regression responsibilities, see [VQO tests](../../../Tests/VQO/docs/Coverage.md#oqasm).
For independent actual-circuit checks, see [validation](../Validation.md#oqasm-and-classical-arithmetic).

Canonical interfaces are the [compiler](../../OQASM/Compiler.lean), [typed correctness theorem](../../OQASM/Correctness.lean)
and [local execution domain](../../OQASM/Domain.lean).
