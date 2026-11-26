# QWIRE contracts

These contracts cover typed circuits, frontend lowering, density semantics, ancilla validity
and reversible synthesis. `QWIRE` is the public import; [architecture](Architecture.md) locates
the concrete interfaces. Precise types and theorem statements in Lean remain authoritative.
The [source map](SourceMap.md) owns the upstream pin and complete responsibility ledger.

## Representations and semantic conventions

[Wire types and structural isomorphisms](../Contexts/Types.lean) distinguish classical bits
from qubits, both with two-element bases. Tensor association and unit factors are explicit;
structural routing preserves wire kinds. [Primitive gates](../Contexts/Gate.lean) include
standard gates and phases, recursively nested quantum/classical controls, nondestructive
measurement and destructive Boolean channels.

Matrices and linear maps come from Mathlib and Physlib's QuantumInfo.
[Circuit denotation](../Denotation/Circuit.lean) is linear on unnormalized matrices. Dynamic
lifting consumes a classical bit and sums the two diagonal branches without normalization.
Safe assertions discard by taking a trace; asserted semantics selects the claimed basis
outcome without renormalization. [Classical compatibility](../Denotation/Classical.lean)
forbids coherences between different classical-coordinate values while allowing quantum
coherences and correlations.

## Frontend and composition

| Interface | Premises and guaranteed result | Canonical implementation |
| --- | --- | --- |
| Named resource frontend | Checked patterns and routing preserve exact live resources, uniqueness and wire kinds. Numeric selection checks bounds and kind; fresh allocation avoids retained names. Host continuations, box/unbox and composition lower with both density interpretations preserved. | [Patterns](../Frontend/Pattern.lean), [programs and boxes](../Frontend/Program.lean), [fresh allocation](../Frontend/Fresh.lean), [renaming](../Frontend/Renaming.lean) |
| Positional frontend | Intrinsically typed first-order syntax eliminates host binders. Its lowering is exactly the named core lowering and preserves semantics in both modes; context type annotations retain nominal names. | [De Bruijn interface](../Frontend/DeBruijn.lean) |
| Contexts, repetition and equations | CSlib heterogeneous contexts support substitution congruence; generic repetition and tensor-pattern lifting retain their typed interfaces. Sequential, tensor, structural, gate and measurement equations refer to the actual core circuits. | [Circuit contexts](../Composition/Context.lean), [combinators](../Composition/Combinators.lean), [structural equations](../Equations/Basic.lean), [gate equations](../Equations/Gates.lean) |

Host-function naturality is not assumed. `.embed` is the explicit typed core escape; changes
to frontend syntax must preserve actual lowering and both density interpretations.

## Density semantics and ancilla validity

[Physical soundness](../Denotation/Soundness.lean) proves complete positivity in both modes and
trace preservation in safe mode. Its positive safe-minus-asserted residual gives asserted
trace bounds on positive inputs. [Classical-wire soundness](../Denotation/Classical.lean)
preserves classical compatibility, including correlated tensor inputs.

[`Circuit.ValidAncilla`](../Ancilla/Basic.lean) compares safe and asserted linear maps on every
input matrix. [The characterizations](../Ancilla/Characterizations.lean) prove that this is
equivalent to asserted trace preservation and to success probability one on every normalized
mixed state. Success probabilities lie between zero and one. Assertion-free syntax certifies
validity; a mismatched prepared basis value and asserted cleanup can reject an entire branch.

## Unitary and amplitude semantics

[Unitary syntax](../UnitarySemantics/Unitary.lean) has a syntactic dagger and both inverse laws
for arbitrary unitaries, in both modes and on every matrix. The
[amplitude fragment](../UnitarySemantics/Amplitude.lean) admits coherent gates, preparation,
effects and wiring. Its rectangular amplitude matrix has output rows and input columns;
asserted density semantics is conjugation by that matrix. Safe semantics has the same
representation when the fragment has no assertions. The dagger corresponds to matrix adjoint
even for unequal input/output dimensions.

## Reversible synthesis and workspace

[`Network.toCircuit`](../Oracle/Network.lean) realizes an abstract permutation. Physical
synthesis uses the typed [`QWIRE.Oracle.Reversible`](../Oracle/Reversible.lean) NOT/CNOT/Toffoli
IR and [actual gate correspondence](../Oracle/Physical.lean). The
[Boolean compiler](../Oracle/Compiler.lean) computes into an arbitrary target and uncomputes
recursive scratch. [Its assembled oracle](../Oracle/Ancilla.lean) allocates the workspace,
restores it and proves the target-XOR map on every input matrix, including off-diagonal entries.

The reusable [`Circuit.withWorkspace_denote`](../Ancilla/Prepare.lean) interface requires
a permutation realization in both modes and the specified data action with workspace restored
on the prepared basis subspace. It then proves the assembled preparation/body/assertion map in
both modes and ancilla validity. It does not require arbitrary dirty scratch inputs to be
preserved. The Boolean and arithmetic consumer theorems discharge these premises for their
actual physical circuits, including coherent superpositions and correlations.

[Arithmetic specifications](../Oracle/Arithmetic/Basic.lean) prove half/full adders,
arbitrary-width ripple addition, modular sum and carry, arbitrary target registers and carry
cleanup. [Physical ripple synthesis](../Oracle/Arithmetic/Physical.lean) proves the actual
local-gate realization and its linear gate count `9 * n + 1`; its wrapped oracle has the
full matrix-map contract and valid cleanup. [The export adapter](../Oracle/Arithmetic/Export.lean)
connects that physical implementation to named QASM export.

The distinct [`QWIRE.Reversible` source-action interface](contracts/SourceSymmetry.md)
requires a target-independent source action for conjugation/cleanup. Its counterexample and
replacement guarantee must remain intact when symmetry or cleanup changes.

## Examples and conditional interfaces

[Examples](../Examples.lean) include coin/Bell circuits and repeated lifting, arbitrary-size
GHZ and coherent share, Deutsch, teleportation, superdense coding, Deutsch–Jozsa and QFT networks.
These names do not imply an unconditional algorithm theorem for every supplied circuit.

The [Deutsch–Jozsa interface](../Examples/DeutschJozsa.lean) supplies the typed parameterized
network, resource contracts, one oracle invocation and conditional ancilla validity. A decision
theorem for an arbitrary supplied oracle requires its promise and semantic specification.

The [QFT example](../Examples/QFT.lean) reconstructs the conventional controlled-phase cascade
and output reversal. The pinned source prototype omits controlled phases in its first two
`rotations` cases. No equality to that prototype or to the discrete Fourier matrix is claimed.

## Source correspondence and trust

The Lean theorems above are universal within their stated domains. Source responsibility
correspondence is separate evidence: this reimplementation does not import Coq proof terms or
establish a machine-checked Coq-to-Lean equivalence. Admitted source proofs are not imported as
axioms. The [source-symmetry contract](contracts/SourceSymmetry.md) preserves a concrete defect
and its corrected condition. Dated [source reviews](../../docs/history/SourceReviews.md) retain
the conclusions and limits of those reviews.

[QASM contracts](../QASM/docs/Contracts.md) distinguish named static export, recursive controls
and closed dynamic export. Opaque matrices require supplied named elaborations; phase parameters
require closed expressions and explicit domain certificates. Safe assertion export, returned
logical output layouts and finite dynamic guard expansion remain part of that interface.
Rendering, static operand/layout proofs and raw reconstruction do not establish an end-to-end
theorem against an external OpenQASM interpreter.

The [regression index](../../Tests/QWIRE/docs/Coverage.md) exercises actual frontends,
instructions and physical networks, including negative ancilla claims. [Validation](Validation.md)
separates Lean checks from finite independent parser/numerical evidence and external execution
assumptions.
