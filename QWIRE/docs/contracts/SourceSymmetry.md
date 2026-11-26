# Source symmetry: a necessary control restriction

This contract covers source-preserving reversible conjugation and ancilla cleanup. It records
the required control condition and the counterexample to the pinned source's unrestricted
claim. The [source map](../SourceMap.md) owns the upstream snapshot; the
[shared contracts](../Contracts.md#reversible-synthesis-and-workspace) describe physical synthesis.

## Corrected certificate

[`QWIRE/Symmetric.lean`](../../Symmetric.lean) uses `QWIRE.Reversible.SourceAction e a`: the
source component of `e(s,t)` is `a(s)` for a source permutation `a`, independently of the target.
Conjugation by `e` and its inverse then preserves a source-preserving middle operation. Identity,
target operations, composition and reversal have checked certificates.

The Boolean and arithmetic compilers establish their actual clean-subspace behavior directly.
[`Circuit.withWorkspace_denote`](../../Ancilla/Prepare.lean) lifts this behavior to an equality
of linear maps on every input matrix. It proves both safe and asserted cleanup and includes
coherent superpositions and correlations. This requires preservation only on the prepared
workspace subspace, which is weaker than requiring every possible scratch input to be preserved.

## Counterexample to unrestricted conjugation

The pinned [`Symmetric.v`](https://github.com/inQWIRE/QWIRE/blob/6cb3e5acdf3cc7351ac839c2339f5124a160cc31/Symmetric.v#L749-L753)
defines `sym_gate` by closing source symmetry under `g · c · g`
for every X, CNOT or Toffoli gate `g`. Its lemma
[`symmetric_gate_noop_source`](https://github.com/inQWIRE/QWIRE/blob/6cb3e5acdf3cc7351ac839c2339f5124a160cc31/Symmetric.v#L1255-L1259) asserts that
this construction preserves the source-noop property. The source file leaves that lemma
`Admitted`.

Let `s` be a source bit and `t` a target bit. Take

- `g(s,t) = (s XOR t,t)`: CNOT controlled by the target and acting on the source.
- `c(s,t) = (s,NOT t)`: X acting only on the target.

The middle operation preserves the source, but `g;c;g` maps `(s,t)` to `(NOT s,NOT t)`.
Preparing the source as zero and asserting zero afterwards therefore rejects the entire branch.
Safe cleanup retains the branch. The Lean regression checks a finite permutation counterexample
and a typed cleanup circuit's safe/asserted denotations on a concrete matrix input. Those
checked output entries refute the full linear-map validity claim.

The regression file is [`Tests/QWIRE/Symmetric.lean`](../../../Tests/QWIRE/Symmetric.lean)
(import `Tests.QWIRE.Symmetric`); the proof names retain the `QWIRETests.SourceSymmetry` namespace:

| Lean result | Established fact |
| --- | --- |
| `QWIRETests.SourceSymmetry.middle_preserves_source` | The middle X leaves the source unchanged. |
| `QWIRETests.SourceSymmetry.unrestricted_conjugation_changes_source` | The conjugated permutation does not preserve the source. |
| `QWIRETests.SourceSymmetry.badCleanup_safe` | Safe interpretation has a tested output entry equal to one. |
| `QWIRETests.SourceSymmetry.badCleanup_asserted` | Asserted interpretation has that entry equal to zero. |
| `QWIRETests.SourceSymmetry.badCleanup_invalid` | The cleanup is invalid. |

## Scope of the finding

The counterexample refutes the stated unrestricted source-noop lemma under the source/target
interpretation of the pinned code. This repository does not import Coq proof terms or establish a
machine-checked equivalence between the two proof assistants. The corrected certificate is a
replacement contract, not a claim that the original admitted lemma has now been proved.

See [regression coverage](../../../Tests/QWIRE/docs/Coverage.md) and
[validation](../Validation.md) for the checks that maintain this boundary.
