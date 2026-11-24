# Fourier arithmetic source contracts

Reference: [`RZArith.v` at e57d3fc](https://github.com/inQWIRE/VQO/blob/e57d3fcbe91265285cd6f75f03706f0366fe7bd2/RZArith.v).
The public entry point is `VQO.RZArith`; internal consumers import concrete leaves.

## Words, phases and compilation

`Word` names the two interpretations explicitly: `normalWordBE` reads a big-endian word,
and `normalWordLE` reads a little-endian word. `putNormalBE`, `putNormalLE` and `putPhi`
retain every local scalar phase and leave all other registers unchanged. `PhiWord` describes
the actual full-register Fourier suffix phases of a finite word. It does not assume that
an arbitrary equatorial product can be decoded as that word.

Source constant bits and variable addend controls are little-endian. A transformed target
represents a big-endian word. The normal arithmetic wrappers reverse the target before QFT
and reverse it back after RQFT. Modular-multiply inputs use big-endian words directly;
the source's little-endian testing wrapper reverses its two data registers explicitly.

All implemented quantum expressions use the existing OQASM QFT/SR/RQFT instructions and
the existing actual U3/CNOT compiler. The numeric model does not replace a Fourier circuit
with a classical permutation. `Expr.inferMode` checks the source mode, control-freshness
and layout-neutrality rules; its soundness theorem supplies an ordinary `Typed` derivation.
The existing `Typed.compile_sound` then relates the actual emitted native list to symbolic
execution, with its stated precision and state-invariant premises.

`Raw` retains natural-number register names and offsets for literal source constructions.
`Raw.Expr.elaborate` checks them against the finite register schema. Bounds failures and
mode-check failures are separate results; successful bounds checking alone does not establish
that coherent controls or Fourier operations have valid input modes. Dummy-wire skips become
the existing empty skip. Allocation/address helpers are represented by explicit finite schemas
and bijective layouts, rather than duplicated extraction tables.

## Source responsibilities

| Source group | Lean responsibility |
| --- | --- |
| Constant/full variable add/sub and normal wrappers (41–55, 2950–2957, 2990–4435) | `Word`, `Constant`, `Variable`; source rotations, finite-word arithmetic, endian bridges and structural contracts. |
| High-bit comparisons and Fourier flag extraction (57–66, proofs through 1012) | `Compare`, `Arithmetic`; sign-bit extraction and its signed-range interpretation. |
| Modular addition, flag cleanup and multiplication (69–128, proofs through 2890) | `Modular`, `ModularMultiply`, `WeightedSum`; literal Fourier constructions and modular arithmetic. |
| Natural/fixed-point products and add/multiply benchmarks (2892–2987, 4512–4550) | `Products`; literal loops, shifts, copies and uncomputation. |
| Constant/full comparison, remainder/division wrappers (4436–4508) | `Division` and `Raw`; checked constructions, including rejection of invalid source endpoints. |
| Partial-QFT arithmetic and approximate division (4556–4666) | `Approximate`; literal retained-prefix construction and checked operands. |
| `exp_scope`, type/state/frame proof helpers | OQASM support, exact whole-state updates, inference and existing invariant/inverse theorems. |
| `vars_for_*`, `avs_for_*`, `*_out`, `real_*`, `trans_*` | The corresponding constructor with explicit finite schema/layout, checked elaboration, and actual native compilation. Source allocation inconsistencies are retained as rejected cases. |

The source's late product, division and approximation sections primarily provide definitions
and property-test expressions. Their presence does not supply a universal arithmetic theorem.
The [arithmetic guarantees](#arithmetic-guarantees) distinguish universal proofs from finite checks.

## Arithmetic guarantees

`Raw.Expr.check` certifies checked elaboration, structural well-formedness and source typing.
`Raw.Checked.compile_sound` uses the existing exact native compiler theorem; acceptance itself
supplies no numeric formula.

| Capability | General proved arithmetic behavior | Additional evidence and boundaries |
| --- | --- | --- |
| `rz_adder'`, `rz_sub'`, full loops and normal wrappers | Partial low-constant-bit addition/subtraction, full modular word addition/subtraction, and exact inverse behavior. Complete symbolic states retain every local phase and spectator. | Generic typing, bounds, precision and native arithmetic corollaries; explicit raw-to-bounded correspondence. Constants above the word size are cut. |
| `rz_full_adder`, `rz_full_sub` and normal wrappers | Variable little-endian controls add/subtract their finite word into the big-endian Phi target; normal wrappers expose little-endian arithmetic. Complete controls and spectators survive. | Control/target separation and source bounds are explicit; structural and native contracts are separate from numeric evaluation. |
| `qft_cu`, `qft_acu`, `rz_compare` | Dirty-flag XOR of the high bit or its complement; compare restores the Fourier word. Signed `A<M` interpretation has the explicit half-word and `A<2*M` restrictions. | Equality and dirty-flag cases checked in actual native circuits. An unrestricted unsigned comparator is not claimed. |
| `mod_adder` | Reduced sum `(A+B)%M`, clean flag restored, all phases and spectators retained. Requires reduced inputs and `M<2^(width-1)`. | Actual SR/QFT/RQFT construction, general typing/precision/native bridge; modulus-one extension is allowed where the theorem's premises hold. |
| `rz_modmult'`, `rz_modmult_half` | Every prefix accumulates `(B+A*(X%2^n))%M`; full half-multiplier gives `(B+A*X)%M` with arbitrary reduced initial `B`. | No coprimality or reduced-constant condition; clean flag, endian placement and headroom remain explicit. |
| `rz_modmult_full` | From reduced `X` and zero second word, transfers `(A*X)%M` to the second word and clears the original input, given `A*Ainv%M=1`. | Complete-state equality and source inverse proof with genuine typing/precision/invariant premises; no intermediate arithmetic-correctness premise. |
| Alternative modular construction | Literal controlled alternative and half/full source loops are retained. | Independent native finite checks; no universal alternative numeric theorem is claimed. |
| Natural products and benchmarks | Literal source loops and wrappers are implemented. | Actual native product/dirty-accumulator/benchmark arithmetic independently checked on finite operands. No universal whole-product value theorem is claimed. |
| Fixed-point products | Literal source truncation, reversal, scratch and cleanup sequences are retained. | `flt_mult` has an invalid normal-entry mode sequence. `flt_full_mult` has a tested input-reversal/cleanup discrepancy; no ideal fixed-point or complete symbolic workspace-restoration theorem is claimed. |
| Remainder/division | Literal stage, oracle and divmod constructions, with checked bounds/modes. | Signed-payload divmod is independently tested. `rz_moder` rejects Phi copy controls; `rz_div` has a concrete accepted-but-wrong quotient counterexample. No general Fourier quotient/remainder formula is claimed. |
| Approximate add/sub/divmod | Literal partial-QFT, retained-prefix, shift and SWAP constructions. | Independent finite prefix-arithmetic checks and rejected bad swap/allocation schemas. No analytic error bound or universal approximate-division arithmetic theorem is claimed. |

`Correspondence` and `ModularCorrespondence` connect the literal raw recipes used by extraction
to the bounded constructors used by the main arithmetic proofs. Sequencing association is
handled explicitly. This is a checked connection between the Lean representations; the overall
Coq-to-Lean correspondence remains source-reviewed, rather than machine-translated.

## Signed and truncated arithmetic

The high bit of wrapped subtraction is a signed comparison only when both possible
differences fit the signed half-word. The source comparison uses a width of `s+1`,
`M<2^s` and `A<2*M`. Modular addition additionally uses reduced operands, a clean flag
and sufficient headroom. A half multiplier adds a constant product to an arbitrary reduced
accumulator and needs no multiplicative inverse. The full source construction transfers the
product to its other register and clears the original input; its inverse relation is explicit.

The source's fixed-point constant loops apply finite-word truncation after each halving.
`rz_sub_left` ends with bitwise complement, so its literal result is `M-x-1` modulo `2^n`.
The implementation does not silently add the missing increment.

For approximate arithmetic, `b` denotes the retained QFT prefix length in the definitions.
It is not an error bound. For a full-width `n`-bit wrapper with `b≤n`, the independent finite reference for the little-endian constant
approximate adder adds `(M mod 2^b)*2^(n-b)` modulo `2^n`; the variable form uses the high `b` addend bits.
The remaining low target bits survive. Partial QFT includes its actual Hadamard tail.
Approximate comparison uses the source's SWAP, with transfer semantics, rather than CNOT.
No analytic approximation-error bound is inferred from a successful finite check.

## Literal source issues

These are in the pinned source's late definitions without accompanying correctness lemmas.
They are preserved for inspection and checked explicitly, with no silent circuit repair.

| Source family | Observed issue | Checked boundary |
| --- | --- | --- |
| `flt_mult` | It reverses a normal target and applies Fourier SR operations without QFT/RQFT. | An active normal-input instance fails mode checking. |
| `rz_full_comparator` | It QFTs `y`, then uses `y` as normal CU controls in subtraction. | An active instance fails mode checking. |
| `rz_moder` | It copies the remainder register while that register is still Phi. | Its copy controls fail mode checking. |
| `rz_sub_left` | Complement after subtraction gives `M-x-1`, not `M-x`. | Literal arithmetic is retained. |
| `flt_full_mult` | The cleanup order leaves the second input reversed; complete local scalar phases can also move. | Width-two native and symbolic checks expose the changed input; no ideal fixed-point/complete local-frame contract is claimed. |
| `rz_div` | Its `findnum M n` can start with a divisor outside signed headroom. | Width 3, divisor 3, input 0 produces quotient 2, despite valid bounds and typing. |
| `rshift_by_swap n`, `lshift_by_swap n` | They access offset `n`. | A width-`n` schema rejects them; width greater than `n` is a different explicit schema. |
| `appx_div_mod_a` | It uses those swaps with the width parameter `n`. | The incompatible source schema is rejected. |
| `vars_for_rz_div size` / `rz_div_out size` | Allocation has width `size`, while the endpoint uses `size+1`. | The incompatible allocation is rejected. |

The Fourier division family requires sign-bit headroom; the classical division family's
all-modulus/zero-modulus theorem does not transfer automatically. Source `findnum` and natural
subtraction behavior remain literal. Validity, numeric correctness, and approximation accuracy
are separate contracts.
