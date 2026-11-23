# Physlib reuse and placement records

Search evidence uses the revisions pinned in `lakefile.toml` and `lake-manifest.json`.
Use the matching row when extending a staged module; a recorded search is evidence for that
revision, not a claim about every later upstream version. Follow the root development rules
and update the relevant record for each demonstrated gap. Staging paths are not namespaces.

| Work area / searched paths | Reuse, gap, destination and consumer |
| --- | --- |
| **Matrix and channel basics** — Physlib → QuantumInfo → Channels → MatrixMap.lean; Unbundled.lean; CPTP.lean | Reuse MatrixMap, submatrix selection, conjugation and tensor/composition. CPTPMap already offers normalized channels, but assertion semantics requires unnormalized postselected branches. Missing convenient linear basis preparation, trace-to-unit, basis measurement, their cancellation identities, and conjugation composition are added at the matrix-map level. / ForPhyslib/QuantumInfo/Channels/MatrixMap.lean; consumed by primitive gate semantics. |
| **Support and channel foundations** — Physlib → QuantumInfo → Channels → Unbundled/CPTP/MatrixMap | Reuse CP closure, Choi positivity, conjugation, tensor composition, trace preservation and `CPTPMap`. Add preparation/discard/measurement CP+TP, branch-sum TP, and the theorem that a positive map with zero output trace on every PSD matrix is zero. / `ForPhyslib/QuantumInfo/Channels/Soundness.lean`; consumed by global circuit soundness and validity/probability characterizations. |
| **Support and channel foundations** — Physlib → QuantumInfo → Channels → MatrixMap, plus Mathlib relation-support extension | Existing Kronecker evaluation expands arbitrary correlated inputs in matrix units. Add support-preservation closure, especially the tensor theorem without a product-state input restriction. / `ForPhyslib/QuantumInfo/Channels/Classical.lean`, namespace `MatrixMap`; consumed by `QWIRE/Denotation/Classical.lean`. |
| **Support and channel foundations** — Physlib → QuantumInfo → Channels → MatrixMap/Unbundled | Reuse matrix-map Kronecker/submatrix operations. Add entry formulas for tensor preparation/discard and exact discard-vs-assert and oracle semantics under a prepared-subspace permutation specification. / `ForPhyslib/QuantumInfo/Channels/SourcePreservation.lean`; consumed by generic workspace allocation/cleanup and Boolean/arithmetic compilers. |
| **Support and channel foundations** — Physlib → QuantumInfo → States → Pure → Qubit.lean | Reuse Pauli/H/S/T/CNOT unitaries and quantum control. No arbitrary-angle `diag(1,exp(iθ))` phase family was found; add its unitary value, entries, angle addition and zero-angle laws, plus Boolean control transport and its product/inverse laws. Boolean-basis quantum-control transport shares the same module. / `ForPhyslib/QuantumInfo/States/Pure/Qubit.lean`, namespace `Qubit`; consumed by phases, coherent controls and QFT. |
| **Finite-coordinate embeddings** — Physlib → QuantumInfo → States → Pure → Qubit; Channels → MatrixMap / Unbundled | Reuse existing H/X/Z matrices and their square laws; reuse `MatrixMap.conj` and the shared `conj_comp` bridge. Register-level embedding is general finite complex linear algebra, so its new content belongs with Mathlib rather than a circuit implementation. / No new Physlib definitions are needed for these work packages. |
| **Unitary transport and phase gates** — Physlib → QuantumInfo → States → Pure → Qubit; prior staged `Qubit.phase`; Mathlib → Analysis → SpecialFunctions → Trigonometric; Data → Rat → Floor / Algebra → Order → Floor | Reuse standard X/H/Z/S/T matrices, `phase` and `phase_add`, exponential/trigonometric identities and rational floor. `ForPhyslib/QuantumInfo/States/Pure/RationalPhase.lean` adds the missing exact rational-phase API, canonical remainder and named-gate correspondences. / Executable rational named circuits and phase normalization/fusion in GateCancellation. |
| **Unitary transport and phase gates** — Physlib → QuantumInfo → States → Pure → Qubit; Mathlib real trigonometric identities and unitary-group operations | Add source U3 with explicit exact matrix entries, inverse and native CU identities in `Rotations.lean` and `ControlledRotations.lean`. The source's control-phase correction is retained. / General real-angle SQIR programs and six-native-gate coherent-control synthesis. |
| **Measured-program semantics** — Physlib → QuantumInfo → Channels → `MatrixMap` / `Unbundled`; States → Mixed → `MState` | Reuse conjugation CP, sum/composition CP, positivity and normalized mixed states. Coordinate projectors, reset and true-first branch syntax belong in `SQIR/Measurement` and `DensitySemantics`; they depend on SQIR's chosen register language. No parallel generic channel library is introduced. |
| **Optimization and mapping** — Physlib → QuantumInfo → Operators → Unitary; States → Pure → Qubit / BlochSphere; Mathlib → complex argument, inverse trigonometry and unitary groups | No U3 Euler synthesis was found. Reuse complex polar reconstruction, `cos_arccos`/`sin_arccos`, unitary column/row norms and orthogonality. The deterministic algorithm handles its singular diagonal case and emits actual real U3 parameters with an exact scalar. / `ForPhyslib/QuantumInfo/States/Pure/EulerAngles.lean`, namespace `Qubit`; consumed by YZY conversion and the general one-qubit optimizer. |
| **Optimization and mapping** — Existing staged Qubit phase/H/globalPhase/rotationY and Mathlib exponential arithmetic | Missing exact source phase/H realization of arbitrary U3, including its global scalar. Reuse the existing gate factors and prove the literal native realization. / `ForPhyslib/QuantumInfo/States/Pure/RotationBasis.lean`; consumed by Full→real-phase→exact-rational conversion. |
| **Optimization and mapping** — Mathlib → trigonometric double-angle and square-sum identities; existing Qubit U3/phase definitions | Missing scalar-correct U3→U1/U2 refinements for the source cosine/sine simplification guards. Reuse `cos_two_mul`, `sin_two_mul` and `sin_sq_add_cos_sq`, retaining the half-angle scalar. / `ForPhyslib/QuantumInfo/States/Pure/RotationSimplification.lean`; consumed by `VOQC/Optimize1qGates/Simplify.lean`. |
| **Shor mathematical consumer bridges (2026-11-22)** — Physics finite distributions: Physlib `QuantumInfo/ClassicalInfo/{Prob,Distribution}`, `States/Pure/Braket`, `Measurements/POVM` | Reuse existing real-valued ProbDistribution, uniform/coin and normSq Born weights. Lossless PMF conversion goes in `ForPhyslib/QuantumInfo/ClassicalInfo/DistributionPMF.lean`; normalized-amplitude sampling bridges go in `ForPhyslib/QuantumInfo/Measurements/BornPMF.lean`. |

## Rectangular amplitude semantics

Searched `QuantumInfo/Channels/{MatrixMap,Unbundled}` and reused conjugation composition/tensor
laws. The missing selection matrix, conjugation/submatrix identity, adjoint and basis-effect
identities are in `ForPhyslib/QuantumInfo/Channels/Amplitude.lean`, consumed by QWIRE's
preparation/assertion amplitude fragment.

## Single-qubit Pauli expansion

Consumer: arbitrary local errors in the nine-qubit SQIR code. Searched
`QuantumInfo/States/Pure/{Qubit,BlochSphere}` and `QuantumInfo/Operators/Unitary`.
The existing Pauli gates lack the exact I/X/Z/XZ expansion and unitary coefficient-norm bridge.
`Physlib/Relativity/PauliMatrices/Basic.lean` uses a different representation.
`ForPhyslib/QuantumInfo/States/Pure/PauliExpansion.lean`, namespace Qubit, retains existing
Qubit.X/Z conventions, proves the coefficient norm is half the Frobenius norm and therefore
one for a unitary, and exposes the XZ phase relative to Y.
