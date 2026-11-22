# Upstream placement decisions

Searches use the revisions pinned in lakefile.toml and lake-manifest.json. A staging prefix is a
local location, not part of the eventual declaration namespace.

## Recursive placement rule

For every foundational addition:

1. Select the upstream by subject: mathematics, physics/quantum information, or computer science.
2. List its relevant top-level directories and choose the closest subject area(s).
3. Descend through their children, reading candidate module documentation and declarations.
4. Reuse a matching declaration. Otherwise mirror the closest matching file in the staging area.
   If the path runs out, create the smallest missing child/file at that point.
5. Record the search, genuine gap, destination, and the consuming QWIRE task here.

## Initial decisions

| Search route | Result | Local destination / consumer |
| --- | --- | --- |
| Mathlib → LinearAlgebra → Matrix; LinearAlgebra → UnitaryGroup; Data → Fintype | Reuse genuine finite-index matrices, matrix operations, trace, basis entries, finite products and unitary groups. Reuse the existing operations; relational entry-support is handled in the additional search below. | Existing imports; additions stay below their matching Mathlib paths. |
| Physlib → QuantumInfo → Channels → MatrixMap.lean; Unbundled.lean; CPTP.lean | Reuse MatrixMap, submatrix selection, conjugation and tensor/composition. CPTPMap already offers normalized channels, but assertion semantics requires unnormalized postselected branches. Missing convenient linear basis preparation, trace-to-unit, basis measurement, their cancellation identities, and conjugation composition are added at the matrix-map level. | ForPhyslib/QuantumInfo/Channels/MatrixMap.lean; consumed by primitive gate semantics. |
| CSLib → Foundations → Syntax → Context.lean | Reuse HasHContext for heterogeneous single-hole contexts. It is an interface for syntactic holes, not a linear-resource typing context. No missing general CS lemma required by this increment. | QWIRE/Context.lean supplies the domain-specific instance and semantic congruence theorem. ForCSLib/ remains available. |

New declarations use the intended upstream namespaces (`Matrix`, `MatrixMap`, and `Qubit`). No staged module imports QWIRE.
Circuit-specific wire shapes, gates, syntax, ancilla contracts and examples remain in QWIRE/.

## Completion pass

| Recursive search | Existing content reused / missing task | Placement and consumers |
| --- | --- | --- |
| Mathlib → Data → Matrix → Basic/Basis/Diagonal; LinearAlgebra → Matrix → IsDiag/Block | Matrix units, pointwise arithmetic and diagonal predicates exist. A general binary relation of allowed entries, with weakening/addition/scaling/submatrix and unit/product/adjoint lemmas, was not found in these modules. This has no quantum-specific dependency. | `ForMathlib/Data/Matrix/Support.lean`, namespace `Matrix`; consumed by mixed classical/quantum support soundness. |
| Physlib → QuantumInfo → Channels → Unbundled/CPTP/MatrixMap | Reuse CP closure, Choi positivity, conjugation, tensor composition, trace preservation and `CPTPMap`. Add preparation/discard/measurement CP+TP, branch-sum TP, and the theorem that a positive map with zero output trace on every PSD matrix is zero. | `ForPhyslib/QuantumInfo/Channels/Soundness.lean`; consumed by global circuit soundness and validity/probability characterizations. |
| Physlib → QuantumInfo → Channels → MatrixMap, plus Mathlib relation-support extension | Existing Kronecker evaluation expands arbitrary correlated inputs in matrix units. Add support-preservation closure, especially the tensor theorem without a product-state input restriction. | `ForPhyslib/QuantumInfo/Channels/Classical.lean`, namespace `MatrixMap`; consumed by `QWIRE/Classical.lean`. |
| Physlib → QuantumInfo → Channels → MatrixMap/Unbundled | Reuse matrix-map Kronecker/submatrix operations. Add entry formulas for tensor preparation/discard and exact discard-vs-assert and oracle semantics under a prepared-subspace permutation specification. | `ForPhyslib/QuantumInfo/Channels/SourcePreservation.lean`; consumed by generic workspace allocation/cleanup and Boolean/arithmetic compilers. |
| Physlib → QuantumInfo → States → Pure → Qubit.lean | Reuse Pauli/H/S/T/CNOT unitaries and quantum control. No arbitrary-angle `diag(1,exp(iθ))` phase family was found; add its unitary value, entries, angle addition and zero-angle laws, plus Boolean control transport and its product/inverse laws. Boolean-basis quantum-control transport shares the same module. | `ForPhyslib/QuantumInfo/States/Pure/Qubit.lean`, namespace `Qubit`; consumed by phases, coherent controls and QFT. |
| Mathlib → Data → List/Fin; CSLib → Foundations → Syntax → Context | Reuse list permutations, nodup, bounded indices and heterogeneous contexts. Named qubit resource typing, alpha-renaming, fresh allocation and host-binder elimination are domain-specific here. No new general CS abstraction was needed. | `QWIRE/Frontend/` and `Context.lean`; `ForCSLib/` retains its staging README. |

The staging dependency direction is checked: no staged module imports `QWIRE`; `ForMathlib`
imports only Mathlib. Code is promoted into a staging area only when an actual consuming proof
needs the missing foundation.

The amplitude-semantics pass additionally searched Physlib → QuantumInfo → Channels →
`MatrixMap.lean`/`Unbundled.lean`. It reused conjugation composition/tensor laws and added an
explicit rectangular selection matrix, its conjugation/submatrix identity, and its adjoint and
basis-effect identities in `ForPhyslib/QuantumInfo/Channels/Amplitude.lean`. These support the
single-amplitude preparation/assertion fragment in `QWIRE/Amplitude.lean`.

## Indexed circuits and cancellation

| Recursive search | Reuse or gap | Destination and consuming task |
| --- | --- | --- |
| Mathlib → LinearAlgebra → UnitaryGroup; LinearAlgebra → Matrix → Kronecker; Logic → Equiv → Prod; Logic → Function → Basic | Reuse `kronecker_mem_unitary`, `submatrix_equiv_mem_unitary`, `mul_kronecker_mul`, `Equiv.funSplitAt`, and `Function.update_comm`. No arbitrary-coordinate finite-product local-unitary embedding and disjoint-coordinate commutation API was found. | `ForMathlib/LinearAlgebra/Matrix/LocalUnitary.lean`: `Matrix.unitaryAt`, homomorphism/inverse laws, local update action and commutation, plus basis-permutation unitaries. Consumed by `SQIR/Semantics.lean` and therefore VOQC's concrete commutation proof. |
| Physlib → QuantumInfo → States → Pure → Qubit; Channels → MatrixMap / Unbundled | Reuse existing H/X/Z matrices and their square laws; reuse `MatrixMap.conj` and the shared `conj_comp` bridge. Register-level embedding is general finite complex linear algebra, so its new content belongs with Mathlib rather than a circuit implementation. | No new Physlib definitions are needed for these work packages. |

The new Mathlib staging module imports only Mathlib. Its coordinate type and local alphabet are
arbitrary finite types, rather than circuit-specific wire syntax or only Boolean qubits.

## Unitary and GateCancellation completion

| Recursive search and reused facilities | Gap and placement | Consumers |
| --- | --- | --- |
| Mathlib → LinearAlgebra → UnitaryGroup / Matrix → Kronecker; Physlib → QuantumInfo → ForMathlib → HermitianMat → Unitary | Mathlib supplies unbundled Kronecker unitarity and multiplication laws; Physlib already has a bundled tensor operation downstream. `ForMathlib/LinearAlgebra/Matrix/UnitaryTransport.lean` packages reindex/tensor group laws using only Mathlib, avoiding a forbidden Physlib dependency in the Mathlib staging layer. The same underlying Kronecker convention is retained. | Real-angle program tensor semantics, coherent control blocks, register/pair embeddings and native lowering. |
| Existing staged LocalUnitary; Mathlib → Logic → Equiv → Prod and Function → update | Add local diagonal embedding, coordinate-preserving diagonal/permutation commutation, permutation diagonal conjugation, and coordinate-transport naturality in `LocalUnitary.lean` and `LocalUnitaryRelabel.lean`. Coordinate and alphabet types remain arbitrary finite types. | SQIR relabeling, diagonal-phase/CNOT identities, arbitrary-register propagation equations. |
| Physlib → QuantumInfo → States → Pure → Qubit; prior staged `Qubit.phase`; Mathlib → Analysis → SpecialFunctions → Trigonometric; Data → Rat → Floor / Algebra → Order → Floor | Reuse standard X/H/Z/S/T matrices, `phase` and `phase_add`, exponential/trigonometric identities and rational floor. `ForPhyslib/QuantumInfo/States/Pure/RationalPhase.lean` adds the missing exact rational-phase API, canonical remainder and named-gate correspondences. | Executable rational named circuits and phase normalization/fusion in GateCancellation. |
| Physlib → QuantumInfo → States → Pure → Qubit; Mathlib real trigonometric identities and unitary-group operations | Add source U3 with explicit exact matrix entries, inverse and native CU identities in `Rotations.lean` and `ControlledRotations.lean`. The source's control-phase correction is retained. | General real-angle SQIR programs and six-native-gate coherent-control synthesis. |

Circuit-specific Boolean register splitting, ordered-pair insertion, native U3/CNOT instruction
syntax, fresh-wire control and native program lowering remain in `SQIR/`. The phase-equivalence
relation is over circuit denotations and likewise remains in SQIR. Physlib's `Ket.PhaseEquiv`
was inspected: it relates normalized states, not the unitary circuit operators needed here.

No staged module imports SQIR, VOQC or QWIRE; all Mathlib staging imports remain Mathlib-only.

## Measured programs and the remaining SQIR core

| Reuse route | Reused content and placement decision |
| --- | --- |
| Physlib → QuantumInfo → Channels → `MatrixMap` / `Unbundled`; States → Mixed → `MState` | Reuse conjugation CP, sum/composition CP, positivity and normalized mixed states. Coordinate projectors, reset and true-first branch syntax belong in `SQIR/Measurement` and `DensitySemantics`; they depend on SQIR's chosen register language. No parallel generic channel library is introduced. |
| Mathlib → Analysis → InnerProductSpace → `PiL2`; LinearAlgebra → Matrix → Hermitian / PosDef | Reuse the finite-dimensional Euclidean norm, its zero characterization, positive outer products and matrix traces. The inductive program evaluation and multiplicity-preserving branch enumeration are syntax-specific and remain in `SQIR/NondeterministicSemantics`. |
| Existing staged finite-register embeddings, real U3/phase and native-control facts | Reuse these to prove optimized named decompositions and real-angle projector/phase equations. Native instruction support, structured-program operations and the arity-indexed extraction frontend remain SQIR-specific. The new core increment requires no additional staging module. |

The extraction IR contains named gates and bounded operands, with an independent elementary
matrix specification. It does not use a generic arbitrary-matrix constructor to discharge
native synthesis obligations. Actual control emission and operand mapping are connected by
syntactic naturality proofs.

## VOQC completion

| Recursive reuse search | Reused facilities / missing contract | Staging and consumers |
| --- | --- | --- |
| Physlib → QuantumInfo → Operators → Unitary; States → Pure → Qubit / BlochSphere; Mathlib → complex argument, inverse trigonometry and unitary groups | No U3 Euler synthesis was found. Reuse complex polar reconstruction, `cos_arccos`/`sin_arccos`, unitary column/row norms and orthogonality. The deterministic algorithm handles its singular diagonal case and emits actual real U3 parameters with an exact scalar. | `ForPhyslib/QuantumInfo/States/Pure/EulerAngles.lean`, namespace `Qubit`; consumed by YZY conversion and the general one-qubit optimizer. |
| Existing staged Qubit phase/H/globalPhase/rotationY and Mathlib exponential arithmetic | Missing exact source phase/H realization of arbitrary U3, including its global scalar. Reuse the existing gate factors and prove the literal native realization. | `ForPhyslib/QuantumInfo/States/Pure/RotationBasis.lean`; consumed by Full→real-phase→exact-rational conversion. |
| Mathlib → trigonometric double-angle and square-sum identities; existing Qubit U3/phase definitions | Missing scalar-correct U3→U1/U2 refinements for the source cosine/sine simplification guards. Reuse `cos_two_mul`, `sin_two_mul` and `sin_sq_add_cos_sq`, retaining the half-angle scalar. | `ForPhyslib/QuantumInfo/States/Pure/RotationSimplification.lean`; consumed by `VOQC/Simplify1qGates.lean`. |
| Mathlib → Combinatorics → SimpleGraph → Connectivity / Walk / Paths / Product | Reuse graph reachability, shortest-walk facts, finite equivalences and the path-graph box product. Hardware edge direction, bounded operand paths, layout frames, source greedy preferences and gate-dependent routing remain VOQC-specific. | No new staging module; graph and routing APIs stay in `VOQC/`. |

Affine parity extraction, source Boolean syntax/workspace allocation, gate bases, nested command
lists and optimizer certificates concern the concrete program language and remain in VOQC.
The existing QWIRE physical Boolean compiler and exact fifteen-instruction Toffoli are reused.
No staged module imports a project implementation; all Mathlib staging remains Mathlib-only.

## Single-qubit error expansion and local linear insertion (2026-11-22)

Consumer: the arbitrary-unitary error contract of the nine-qubit SQIR Shor-code case study.

- Searched `QuantumInfo/States/Pure/` recursively, especially `Qubit.lean` and `BlochSphere.lean`,
  and `QuantumInfo/Operators/Unitary.lean`. The Pauli gates and their algebra exist, but the
  exact I/X/Z/XZ coefficient expansion and its unitary coefficient-norm theorem are missing.
  Also inspected `Physlib/Relativity/PauliMatrices/Basic.lean`: its Pauli family has a different
  representation; reusing `Qubit.X/Z` keeps the existing quantum-information conventions.
- Added `ForPhyslib/QuantumInfo/States/Pure/PauliExpansion.lean` in namespace `Qubit`.
  It expands every complex 2×2 matrix and proves the squared coefficient norm equals half
  the Frobenius norm, hence one for every unitary. XZ retains its explicit phase relative to Y.
- Searched Mathlib `LinearAlgebra/Matrix/`, particularly `Kronecker.lean`, and `Data/Matrix/`
  for coordinate insertion and `Equiv.funSplitAt`; no corresponding general local linear map
  was found. Existing staged `LocalUnitary.lean` handles only bundled unitary inputs.
- Added `ForMathlib/LinearAlgebra/Matrix/LocalOperator.lean`, namespace `Matrix`, as a linear
  map defined from existing Kronecker/submatrix operations. Its value on a unitary is exactly
  the earlier `unitaryAt`; it preserves identity and multiplication. This allows linear
  operator decompositions to be transported to a physical register coordinate.

These modules import no implementation-specific syntax or examples.
