# Certified symbolic verification

The executable interfaces compute exact symbolic assertions and prove their meaning for actual
SQIR circuits and measured programs. General complex operators remain available through the
semantic predicate interfaces; execution uses finite exact representations.

## Exact arithmetic and comparison

`Symbolic.Field` equips the existing nested quadratic algebras with Mathlib's computable field
inverse. Both non-square premises are proved. Complex evaluation is injective and preserves
inversion and division, including the field convention at zero.

The original `Symbolic.check` remains order-sensitive. `Symbolic.Equality.check` adds
order-independent comparison through exact sorting and collection, with operator-equality
soundness and circuit-checking wrappers. A proved transparent reference supports kernel
evaluation despite upstream sorting opacity. This is not a complete decision procedure for
all semantically equivalent complex assertions.

Symbolic propagation materializes local word labels and uses a checked distinct/nonzero-term
fast path. Proved `csimp` function equalities select those runtime implementations while the
kernel retains transparent definitions. The equalities preserve the original collector's
literal term order. Duplicate words and zero coefficients still follow the original collection
semantics; scalar phases are retained.

## Exact local Clifford execution

`Clifford.imageFactors` omits identity factors while retaining the order of every remaining
factor. `imageFactors_eq_reference` and `forward_eq_reference` preserve the complete original
finite-phase computation, including unsupported-gate failure.

`CliffordLocal` implements H, S, X and Z by one-coordinate updates and CNOT by two-coordinate
updates and its exact finite phase. Each gate result materializes all labels to avoid
accumulating unevaluated word-update closures. Its
`forwardGate_eq`, `forward_eq` and `forwardRows_eq` are unconditional equalities with the
existing Clifford executor, for every width and phase-aware input. They retain spectators,
non-Hermitian phases, gate rejection and the empty-family domain check. The measured-program
fast path uses these local functions and preserves the original additive fallback exactly.
No matrix entries or approximate amplitudes are evaluated to justify these equalities.

## Classical and measured-program verification

Classical equivalence enumerates finite-support lookup states absent, false and true, with
soundness and completeness for that finite-support interface. Overwrite forgetting includes
all three old lookup possibilities. A proved freshness shortcut avoids duplicating conditions
when the destination is not mentioned.

`GeneratorBranch` stores a classical condition and a list of phased Pauli rows. Whole-program
`forward` combines actual circuit propagation, checked monomial decoding, measurement updates,
conditionals and sequential composition. Success gives an `MTriple` for actual branch execution.
An exact Clifford fast path uses phase/word arithmetic; the additive path retains genuine
T-produced sums and is also used when a whole circuit returns to monomial rows.

Generator postcondition checks use normalized constraint inclusion and classical implication.
They are sufficient rather than complete. Contradictions and duplicate assertions may be
simplified, but zero-vector witnesses are retained: an impossible individual branch assertion
is not interchangeable with an empty assertion list. `finalize` validates a common quantum
postcondition after classical feedback.

`Checkpoints` records complete branch data, including literal classical predicates and
phase/word rows, with an injective finite code. Its prefix lemma composes exact execution
results while retaining the original outer merge, complete branch order and zero witnesses.

## Additive structured predicates

`QPredicate` is the exact executable atom/intersection/disjunction/false fragment. Its
interpretation is the existing semantic `Predicate`. Certified propagation handles additive
T outputs and order-independent comparison. Arbitrary complex atoms and separated predicates
use the semantic interfaces and proved constraint/product-state bridges.

The typed API supplies the source automation responsibilities through certified functions and
proof rules. Coq Ltac surface syntax is not reproduced. Rejection can indicate an unsupported
gate, a non-monomial row boundary or an insufficient postcondition test; it does not establish
semantic invalidity. Use [validation](../Validation.md) and the
[regression index](../../../Tests/HeisenbergLogic/docs/Coverage.md) for executable checks.
