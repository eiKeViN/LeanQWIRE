# Classical arithmetic contracts

This contract covers classical word arithmetic, complete workspace behavior and native/resource guarantees.

Reference: `CLArith.v` at the [pinned VQO source](../SourceMap.md).
Public import: `VQO.CLArith`; [the facade](../../CLArith.lean) selects the arithmetic interfaces.

## Words, gates and arithmetic guarantees

`CLArith.read word input` uses the existing little-endian BitVec interpretation. `AdderLayout`
supplies a carry and arbitrary wire views for addend/target; its `Valid` condition proves distinct
coordinates. All real circuit instructions come from the existing X/CNOT/control/SWAP syntax.
There are no arbitrary permutation instructions used to implement arithmetic.

| Capability / public endpoints | General proved arithmetic behavior | Other guarantees and tested scope |
| --- | --- | --- |
| `init_v`, `negator0`, `adder01`, `constantAdder` | Bounded word initialization/complement; carry-in addition modulo `2^n`; constant addition with full constant-workword restoration. | Arbitrary placements, spectators, carries, overflow, oversized constants and zero width; exact native bridges. |
| `controlledAdder`, `one_cl_cu_adder` | Actual branch-dependent addition, with fresh control retained and clean constant workspace where required. | Both branches and dirty spectators; native bridges. |
| `subtractor01`, `comparator01` | Modular subtraction with zero carry; dirty-flag XOR of **addend > target**. | Complete word/carry frames. Source strict polarity is implemented by explicitly complementing the reused `≤` comparator. |
| `modadder21` | Target becomes `(A+B)%M`, with read-only addend/modulus and both flags restored. Requires reduced operands, clean flags, and `2*M≤2^n`. | Exact emitted native list and conservative resource bound. |
| `doubler1`, `moddoubler01` | Cyclic left rotation; integer doubling when the high bit is zero. Modular doubling returns `(2*x)%M` and retains flag `M≤2*x`, with source capacity/clean-flag premises. | Complete modulus/carry/spectator frame, actual native instructions and resource bounds. |
| `modsummerPrefix`, `modmult_half` | Prefix accumulates `(y+C*(x%2^k))%M`; full clean accumulation returns `(y+C*x)%M`, preserving `x`, with arbitrary reduced initial `y` and **no coprimality requirement on C**. | Complete prepared modulus/constant/flag cleanup, padding and spectators; loaded-modulus view, exact native and resource contracts. |
| `modmultInPlace`, `modmult` | Clean multiplication for unit `C mod M`. Source `modmult` clears its input and transfers `(C*x)%M` to the separate output word; in-place form is a separate API. | Entire allocated workspace/spectator result and exact native/resource contracts. |
| `adder_i`, `cl_nat_mult`, `cl_full_mult` | Shifted-adder suffix addition is proved. Whole natural product arithmetic is independently checked on finite operands; no universal whole-product value theorem is claimed. | General layout validity, input preservation, non-target frames, exact native basis bridges and quadratic native bounds. |
| `cl_flt_mult` | General weighted, finitely truncated source contribution sum is proved; this is not silently replaced by ideal real-number multiplication. | Source repeated `cut_n` after halving is preserved, including oversized constants. |
| `cl_full_mult_out_place`, `clf_full_mult`, `cl_nat_con_add_mult` | Actual source-family copy/shift/uncompute/benchmark constructions; arithmetic behavior checked independently for finite operands. | Gate-validity/native bridges; cleanup is independently checked for the tested separate clean workword layouts. The benchmark requires the swapped-input layout to be valid too. |
| `divisionStage`, `cl_div_mod` | Stage subtraction decision and scratch restoration; **general remainder** `input % M` for all natural widths/moduli from stated clean workspace/quotient premises. | General non-result frame and native bridges. The full quotient is checked independently; no universal quotient value theorem is claimed. `M=0` yields zero quotient and unchanged remainder. |
| `cl_moder`, `cl_div` | General compute/copy/uncompute bit-XOR output and full non-output restoration under global fresh/injective output conditions; general copied-remainder arithmetic follows. | Dirty-output XOR checked independently. Quotient arithmetic remains independently tested. Structural `.Valid` alone is not a numeric or cleanup specification. |

The source's late general-product, division and benchmark endpoints were definitions/property
tests, not universal proved theorems. The Lean contracts above preserve that distinction and
add universal remainder and cleanup results where stated. Exact native-to-Boolean-evaluation
bridges alone are not presented as proofs of a numerical multiplication or quotient formula.

### Physical arithmetic adaptations

- Modular multiplication/accumulation use the existing Shor weighted-residue additions with
  actual preparation and cleanup. This replaces the old mutable doubling/history algorithm.
  The clean prefix theorem has explicit output semantics; it does not reproduce the old
  `modsummer` intermediate mutated-input/history state contract.
- The standalone clean modular implementation uses `4*n+8` wires and padded `n+2` arithmetic
  working words, rather than the source's `4*n+1` layout. `ModularMultiplyLayout` maps every
  data and scratch wire injectively into a caller's register. Inverses use the proved existing
  Euclidean computation rather than an unchecked supplied inverse parameter.
- Constant addition may use an explicitly prepared clean workword. Allocation and gate counts
  are those of the actual construction; source benchmark counts are not reused.
- Source compiler embedding is explicit: `OQASM.Reversible.ofCircuit` produces X/CU/sequence
  source syntax. `ReversibleNative.compile_matrix` proves that its **actual OQASM-compiled**
  operator equals the already verified reversible backend on all basis vectors and therefore
  on arbitrary amplitudes and coherent contexts.
- Gate and qubit bounds describe exact constructed circuits and conservative costs. Hardware
  optimization remains outside this initial implementation stage.

For regression responsibilities, see [VQO tests](../../../Tests/VQO/docs/Coverage.md#classical-arithmetic).
For independent actual-circuit checks, see [validation](../Validation.md#oqasm-and-classical-arithmetic).

Canonical interfaces are the [arithmetic facade](../../CLArith.lean), [division/oracle proofs](../../CLArith/Division.lean)
and [shared reversible native bridge](../../OQASM/ReversibleNative.lean).
