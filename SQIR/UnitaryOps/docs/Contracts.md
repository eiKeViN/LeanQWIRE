# Structured unitary program contracts

The `UnitaryProgram` syntax contains explicit real-angle one-qubit U3 leaves and indexed CNOT leaves,
with sequential/parallel composition, coherent control, and coordinate relabeling. It does not
have an opaque whole-register matrix constructor. The `Qubit.U3` entries use the source SQIR
`U_R` convention exactly, including its global phase.

| Capability | Lean interface | Proved contract |
| --- | --- | --- |
| `U_R`, U1/U2/U3, Rx/Ry/Rz and named gates | `Qubit.U3`, `UnitaryProgram.U1/U2/U3/Rx/Ry/Rz/Y/H/X/Z/S/T` | Explicit complex entries; existing Physlib gate conventions; U3 inverse negates theta and exchanges/negates the phase angles. |
| `invert` | `UnitaryProgram.dagger` | Structural inversion; exact inverse matrix; two-sided compute/uncompute. |
| `CU`, `control` | `nativeCU`, `NativeGate.control`, `NativeCircuit.control`, `UnitaryProgram.controlAt` | Actual six-instruction CU and fifteen-instruction controlled-CNOT synthesis; coherent control with a new leading wire, or same-width control at an existing unused coordinate. |
| `map_qubits`, width changes | `rename`, `extendLeft`, `extendRight`, `padTo`, `cast`, native operand embeddings | Exact reindexing or spectator identity factors, with bounds and CNOT separation retained. |
| `niter`, `inPar`, `npar` | `repeat`, `par`, `parallelRepeat` | Repetition is a matrix power; parallel amplitudes factor on the two explicit subregisters; tensor repetition retains each syntactic copy. |
| Gate-level realization of structural programs | `UnitaryProgram.lower`, `lower_correct` | Every program, including nested control/parallel/relabeling, lowers to an actual list of bounded U3/CNOT instructions with exactly the same matrix and channel. |
| Interoperation with named rational circuits | `Circuit.toNative`, `Circuit.toProgram` | Named H/X/Z/phase/CNOT circuits share the same exact matrix convention and retain instruction order. |

## Representation and execution boundary

Real-angle synthesis performs mathematical real arithmetic and is noncomputable in Lean.
It is not a floating-point extraction interface. The rational named-gate checker and VOQC
optimizers remain executable. Invalid unbounded source operands are rejected at the named
frontend; they are not assigned the original zero-matrix padding semantics.

These are universal Lean results for the intrinsically bounded syntax. `controlAt` additionally
requires the chosen existing coordinate to be unused; embeddings retain their operand bounds
and CNOT separation. Coherent control retains the U3 control-phase factor, so arbitrary
replacement by a globally phase-equivalent body is invalid.

## Declarations and checks

[`UnitaryProgram.lower`](../NativeLowering.lean), `lower_correct` and `lower_channel` connect
each emitted list to the structured matrix and channel. The [architecture guide](../../docs/Architecture.md#structured-program-implementation)
locates syntax, semantics, synthesis and the channel bridge without imposing a false source-family layering.
The parent [source map](../../docs/SourceMap.md) owns the pinned `UnitaryOps.v` reference and
source adaptations.

[Regressions](../../../Tests/SQIR/docs/Coverage.md) mirror `UnitarySem/` and `UnitaryOps/`.
Use the shared [validation guide](../../docs/Validation.md) for focused builds and independent checks;
the all-real theorem domain and the finite exact-angle fixture corpus are distinct.
