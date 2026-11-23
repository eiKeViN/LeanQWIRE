# Constructed Shor algorithm and execution boundary

Reference: `inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`, the twelve
`examples/shor/*.v` files and their external-extraction README. This implementation
completes the arithmetic, circuit-generation, sampling and quantum-resource responsibilities
following the [mathematics stage](Mathematics.md).

## Final theorem and program

`SQIR.Shor.Algorithm.body N hN` uniformly selects a base in `[1,N)`, takes the immediate
gcd branch when possible, otherwise measures the **generated native gate list on all zeroes**,
and runs the existing executable continued-fraction/modular-validation/factor consumer.
No program, modular-implementation contract, spectrum or probability bound is an input to
`Algorithm.success`.

For `1<N`, `Odd N` and `¬ IsPrimePow N`, it proves

\[
 \Pr[\text{reported factor}]\ge\frac{1}{8(\operatorname{log2}N+1)}.
\]

`Algorithm.retry_failure` bounds failure after `t` fresh independent attempts by
`(1-1/[8(log2 N+1)])^t`. `output_sound` and `retry_output_sound` prove that every supported
reported number is a proper divisor. Output soundness needs `N>1`, without the odd/non-prime-power
success promises. Raw external receipts have the stronger input-independent checked-output
contract in `Execution.process_sound` and `runMeasured_sound`.

`SourceBounds` also proves exact quantitative correspondence to the original Main theorem:
`Algorithm.legacy_success` gives `kappa/[2(log2 N)^4]` with
`kappa=4*exp(-2)/pi^2`, and `legacy_retry_failure` gives the original amplified failure bound.
They follow from the stronger bound above, without importing the source's sharper point-QPE
constant or assuming any new estimate.

Exact order recovery has a separate contract: `Constructed.orderRecovery_success` proves
probability at least `phi(r)/(4*r)` for any coprime base, where `r=orderOf(a mod N)` and
`r^2<2^m`. The default-width and original source-rate wrappers need no even-order or
minus-one condition. Regressions include the odd order three of two modulo seven and
period one, where successful order recovery need not yield a proper factor.

## Implementation responsibilities

| Source responsibility | Lean implementation and established connection |
| --- | --- |
| `RCIR.v` | `ReversibleSyntax`, `Reversible`, `ReversibleSymbolic`: finite wire operands, explicit fresh-control validity, executable Boolean evaluation, inverse/map/frame laws and actual native compilation. The full basis permutation is **derived** from X/CNOT/controlled-gate implementations; arbitrary permutations are not instructions. |
| Native controlled gates | `ReversibleOptimized`: existing exact native controlled-X decompositions replace generic control recipes. Full matrix equality, operand freshness and the conservative resource bound are proved. |
| `ModMult.v` MAJ/UMA | `Arithmetic/Ripple`: actual Cuccaro gates on arbitrary distinct wire lists, sum modulo word capacity, preserved addend/carry/spectators, and compute-copy-uncompute carry extraction. Numeric sums are bridged to existing BitVec/Register representations. |
| Comparison/subtraction | `Arithmetic/Compare`, `WordOps`, `WordSemantics`: bitwise complement and carry extraction, dirty-flag XOR, modular subtraction and complete restoration frames. |
| Modular addition | `Arithmetic/ModularAdd`: actual addition, modulus comparison, coherent subtraction, flag flip and comparison with the preserved addend. Both flags and every read-only register are restored; the target equals the modular sum. |
| Modular accumulation | `Arithmetic/ModularSum`: n data-bit-controlled additions of classically prepared residues `(C*2^i)%N`, with all preparation reversed. This replaces the source's mutable doubling/history construction and preserves its multiplication responsibility. |
| In-place clean modular multiplication | `Arithmetic/ModularMultiply`, `MultiplyCleanup`, `SwapWords`: compute the product into an accumulator, physically swap the n data bits, then run the inverse-constant computation backwards. `ModularInverse` reuses Mathlib's extended-Euclidean `ZMod.inv`; no order/factor search supplies the inverse. |
| Register conventions | `Arithmetic/Endian`, `ModularLayout`, `ModularWires`: only the data operand labels are reversed between LE arithmetic and the public BE interface. No physical endian SWAP network is emitted; scratch labels remain fixed. |
| `Shor.v` / `ExtrShor.v` | `ModularPowers`, `Initialization`, `ConstructedCircuit`, `OrderRecovery`: classically computed descending residue constants, actual one-X preparation and variable-power QPE. Arithmetic correctness discharges every implementation premise; exact-order probability applies to all coprime bases, independently of factorability. |
| Executable extraction | `SymbolicNative`, `SymbolicQPE`, `ExecutablePlan`: a computable rational-times-pi U3/CNOT list, with exact realization equal to the constructed circuit, and equality of its complete Born/grid laws. No real-number reflection is used in code generation. |
| `Main.v` | `Algorithm`, `Execution`: complete uniform-base/gcd/quantum/classical body, checked receipt processing and independent retries. The raw-receipt law is proved equal to the body distribution. |
| Original quantitative Main bound | `SourceBounds`: the source kappa constant and original single-round/retry bounds are proved corollaries for the actual constructed algorithm. |
| `Resource.v` / `ResourceShor.v` | `Resources`, arithmetic `*Resources` modules and `CompleteResources`: count actual native/exported instructions, include every cleanup/control operation, and prove polynomial gate and linear qubit bounds. Source extraction-gate constants are not reused as native counts. |

The arithmetic word width is `n+2`. The physical target layout is
`data[n]`, `carry`, `flag`, `modulus[n+2]`, `accumulator[n+2]`, `constant[n+2]`.
The data block is externally BE; arithmetic working words use explicit LE coordinates.
Every clean multiplication result restores the complete trailing workspace, including padding,
constants and flags. The workspace is `3n+8`, rather than the source's different `3n+11` layout.

`Modular.program_implements_coprime` supports any natural unit constant, including unreduced
constants. The normalized-constant wrapper `program_implements` matches the source interface.
Constant one emits an empty list. Nonunit multiplication cannot meet the clean-unitary contract
in general; a regression proves the collision obstruction for multiplication by two modulo six.

## Quantitative resources

Let `n=arithmeticWidth N=Nat.log2(2*N)` and `m=estimatorWidth N=Nat.log2(2*N^2)`.
The actual exported list satisfies

\[
 B(n)=276424n^2+554805n+8,\qquad
 G(m,n)\le 1+15mB(n)+3m^2+4m.
\]

These are conservative native U3/CNOT upper bounds, not estimates of an optimized hardware
implementation. `Modular.symbolicProgram_length_bound` proves the quadratic multiplier bound;
`ResourceBounds.circuit_bound` applies it to every actually emitted controlled power and counts
the Fourier circuit and preparation. The executable JSON also records exact gate counts.

The exact allocated width is `m+4n+8`. `estimatorWidth_le_twice_arithmeticWidth` proves `m≤2n`
for positive N. Thus `default_circuit_bound` is cubic in the arithmetic bit width, and
`default_qubits_bound` bounds allocation by `6n+8`. Classical big-integer planning time is not
silently included in these quantum gate/qubit counts.
`exported_jobs_bound` and `bounded_jobs_bound` sum actual emitted instruction counts over a
sequential schedule, giving at most `t*G(m,n)` for at most t quantum jobs; gcd-skipped jobs can be omitted.

## Executable interfaces

```sh
lake build
lake env lean --run scripts/ExportShorCircuit.lean 15 2 /tmp/shor15
python -B scripts/check_shor_circuits.py --qasm /tmp/shor15.json
lake env lean --run scripts/RunShorMeasurements.lean 15 receipts.json
python -B scripts/run_shor.py 15 --attempts 8
```

`ExportShorCircuit` writes a JSON exact-angle native plan and OpenQASM 2 text. Its optional final
precision argument overrides m for circuit experiments; the default is the width used by the
success theorem. A noncoprime supplied base produces a checked classical factor instead of a
quantum job. Native angles are pairs of exact integer numerator/positive denominator coefficients
of pi, without decimal approximation during generation.

The OpenQASM adapter reuses `QWIRE.QASM.Syntax` and its checked printer. Typed gate encoding has
a proved inverse (`Assembly.decode_encode_gate/circuit`), preserving every angle and operand.
Estimator quantum wire `q[i]` is measured into classical `c[m-1-i]`; the ordinary little-endian
classical register integer then equals the proved BE `QFT.value`. Scratch is neither measured
for acceptance nor postselected.

`RunShorMeasurements` accepts a JSON array such as
`[{"base":2,"sample":128},{"base":2,"sample":64}]` and returns the first checked factor.
It rejects invalid bases and out-of-range measurements. Its factor consumer is the same Lean
function used by the success proof, including the source-sized continued-fraction budget.
An optional final precision argument must match an experimental export override; default calls
use the verified computed width. Factor output soundness holds for every precision.

`run_shor.py` automates fresh uniform base selection, the gcd shortcut, export, backend invocation
and the Lean receipt checker. Its default backend (`shor_sparse_backend.py`) simulates the actual
native gates for small experiments. An external adapter can be supplied as
`--backend python hardware_adapter.py`; it receives QASM and JSON paths as its last two arguments
and returns `{"sample": integer}`. Backend-reported factors are ignored. `--base` and `--precision`
are explicit debugging/experiment modes; the success lower bound uses uniform bases and default
precision. For a smaller quantum factoring demonstration, use
`python -B scripts/run_shor.py 15 --attempts 4 --base 2 --precision 3`.

The independent checker simulates **the emitted U3/CNOT list**, using sparse complex amplitudes.
It compares the complete output, including global phase and every scratch coordinate, against
the direct modular-exponentiation/inverse-DFT amplitude formula. It uses no period-finding or
postprocessing oracle. `--qasm` additionally compares every serialized instruction/angle and the
measurement map to the JSON. The stated numerical tolerance and pruning budget belong to this
independent regression, not to the exact Lean theorem. Detailed results are in
[Validation.md](Validation.md).

## Correspondence and execution boundary

- The general-QPE point constant remains the proved `1/4`, rather than the source's sharp
  `4/pi^2`. The final inverse-logarithmic success guarantee above is proved directly.
- Source helpers and resource constants are responsibilities, not a file-by-file Coq proof-term
  translation. The modular-summer organization, scratch count, typed wire validity and native
  decomposition costs differ explicitly.
- The execution model uses fresh independent discrete samples. This is a documented counterpart
  to the source's uniform-real entropy/remainder implementation, with the complete receipt/body
  law proved; seed-by-seed identity to the Coq real sampler is not asserted.
- External OpenQASM parsing, hardware/simulator Born conformance, randomness, noise and
  floating-point realization remain execution assumptions. The source extraction README also
  leaves these external components unverified. Incorrect receipts can reduce success frequency
  but cannot make the checked interface report a false factor.
- The success domain is odd, non-prime-power `N>1`. Automatic prime/even/prime-power preprocessing
  is not part of that source theorem; the upstream runtime also leaves this preprocessing open.
  No unrestricted-input factoring guarantee or physical-noise theorem is claimed.

## Implementation reuse decisions

Reversible compilation reuses SQIR's X/SWAP/CNOT/Toffoli definitions, `NativeControlAt`,
`NativeLowering` and extraction facilities. RCIR syntax, application wire layouts and arithmetic
remain Shor-specific. `SymbolicNative` reuses native gate conventions; `SymbolicQPE` reuses
`Examples/QFT*`; the export adapter reuses QWIRE `QASM/{Syntax,Expression,Export,Validation}`.
Gate profiles count actual emitted lists. Receipt sampling reuses the existing PMF/body/
first-success definitions. General mathematical searches are recorded with the corresponding
[Mathlib](../../../ForMathlib/docs/UpstreamPlacement.md) and
[Physlib](../../../ForPhyslib/docs/UpstreamPlacement.md) staging modules.
