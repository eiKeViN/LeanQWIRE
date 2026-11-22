# General unitary programs and native lowering

`UnitaryProgram` contains explicit real-angle one-qubit U3 leaves and indexed CNOT leaves,
with sequential/parallel composition, coherent control, and coordinate relabeling. It does not
have an opaque whole-register matrix constructor. The `Qubit.U3` entries use the source SQIR
`U_R` convention exactly, including its global phase.

| Source responsibility | Lean interface | Checked contract |
| --- | --- | --- |
| `U_R`, U1/U2/U3, Rx/Ry/Rz and named gates | `Qubit.U3`, `UnitaryProgram.U1/U2/U3/Rx/Ry/Rz/Y/H/X/Z/S/T` | Explicit complex entries; existing Physlib gate conventions; U3 inverse negates theta and exchanges/negates the phase angles. |
| `invert` | `UnitaryProgram.dagger` | Structural inversion; exact inverse matrix; two-sided compute/uncompute. |
| `CU`, `control` | `nativeCU`, `NativeGate.control`, `NativeCircuit.control`, `UnitaryProgram.controlAt` | Actual six-instruction CU and fifteen-instruction controlled-CNOT synthesis; coherent control at a fresh leading coordinate or an existing unused coordinate without changing width. |
| `map_qubits`, width changes | `rename`, `extendLeft`, `extendRight`, `padTo`, `cast`, native operand embeddings | Exact reindexing or spectator identity factors, with bounds and CNOT separation retained. |
| `niter`, `inPar`, `npar` | `repeat`, `par`, `parallelRepeat` | Repetition is a matrix power; parallel amplitudes factor on the two explicit subregisters; tensor repetition retains each syntactic copy. |
| Gate-level realization of structural programs | `UnitaryProgram.lower`, `lower_correct` | Every program, including nested control/parallel/relabeling, lowers to an actual list of bounded U3/CNOT instructions with exactly the same matrix and channel. |
| Interoperation with named rational circuits | `Circuit.toNative`, `Circuit.toProgram` | Named H/X/Z/phase/CNOT circuits share the same exact matrix convention and retain instruction order. |

The stages are `UnitaryProgram.lean` (general syntax and semantics), `NativeSyntax.lean`
(flat U3/CNOT instructions), `NativeCU.lean` and `NativeToffoli.lean` (gate synthesis),
`NativeEmbedding.lean` (operand placement), and `NativeLowering.lean` (whole-program correctness).
`ProgramControlAt.lean` exposes the source-style same-width fresh-control interface.

Real-angle synthesis performs mathematical real arithmetic and is noncomputable in Lean.
It is not a floating-point extraction interface. The rational named-gate checker and VOQC
optimizers remain executable. Invalid unbounded source operands are rejected at the named
frontend; they are not assigned the original zero-matrix padding semantics.

Source: [SQIR/UnitaryOps.v at the pinned revision](https://github.com/inQWIRE/SQIR/blob/134fb942265091baa3e3972f78f72da41827351f/SQIR/UnitaryOps.v).
