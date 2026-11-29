"""Compare actual Lean denotations with independently stated primitive matrices.

Run from the repository root with
``python -B -m scripts.vyzx.check_semantics``. The Lean exporter simplifies actual
``ZX.denote`` entries and serializes residual exact arithmetic. This checker has
no dependency on implementation matrix helpers or a second Lean interpreter.
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
from pathlib import Path
import subprocess
import sys

Matrix = list[list[complex]]
TOLERANCE = 1e-10


def identity(size: int) -> Matrix:
    return [[complex(i == j) for j in range(size)] for i in range(size)]


def multiply(a: Matrix, b: Matrix) -> Matrix:
    assert len(a[0]) == len(b)
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def tensor(a: Matrix, b: Matrix) -> Matrix:
    return [[x * y for x in ar for y in br] for ar in a for br in b]


def transpose(a: Matrix) -> Matrix:
    return [list(row) for row in zip(*a)]


def conjugate(a: Matrix) -> Matrix:
    return [[value.conjugate() for value in row] for row in a]


def scale(c: complex, a: Matrix) -> Matrix:
    return [[c * value for value in row] for row in a]


def local_gate(width: int, coordinate: int, gate: Matrix) -> Matrix:
    """Explicit coordinate substitution, with every spectator bit unchanged."""
    assert 0 <= coordinate < width and len(gate) == len(gate[0]) == 2
    mask = 1 << (width - coordinate - 1)
    return [[gate[int(bool(row & mask))][int(bool(column & mask))]
             if (row & ~mask) == (column & ~mask) else 0j
             for column in range(2 ** width)] for row in range(2 ** width)]


def cnot(width: int, control: int, target: int) -> Matrix:
    """Toggle precisely the target when the ordered control bit is one."""
    assert 0 <= control < width and 0 <= target < width and control != target
    result = [[0j] * (2 ** width) for _ in range(2 ** width)]
    for column in range(2 ** width):
        row = column
        if (column >> (width - control - 1)) & 1:
            row ^= 1 << (width - target - 1)
        result[row][column] = 1
    return result


H = [[1 / math.sqrt(2), 1 / math.sqrt(2)],
     [1 / math.sqrt(2), -1 / math.sqrt(2)]]


def hadamards(width: int) -> Matrix:
    result = [[1.0]]
    for _ in range(width):
        result = tensor(result, H)
    return result


def z_spider(inputs: int, outputs: int, angle: float) -> Matrix:
    # Two additive contributions are essential when both arities are zero.
    result = [[0j] * (2 ** inputs) for _ in range(2 ** outputs)]
    result[0][0] += 1
    result[-1][-1] += cmath.exp(1j * angle)
    return result


def x_spider(inputs: int, outputs: int, angle: float) -> Matrix:
    return multiply(multiply(hadamards(outputs), z_spider(inputs, outputs, angle)),
                    hadamards(inputs))


def wire_permutation(forward: list[int]) -> Matrix:
    """Old wire q moves to forward[q]; coordinate zero is the leading bit."""
    width = len(forward)
    assert sorted(forward) == list(range(width))
    result = [[0j] * (2 ** width) for _ in range(2 ** width)]
    for column in range(2 ** width):
        row = 0
        for old, new in enumerate(forward):
            bit = (column >> (width - old - 1)) & 1
            row |= bit << (width - new - 1)
        result[row][column] = 1
    return result


def pair_state(width: int, layout: str = "parallel") -> Matrix:
    """Independent pair matchings: block-parallel, nested, or adjacent pairs."""
    result = [[0j] for _ in range(2 ** (2 * width))]
    for word in range(2 ** width):
        bits = [(word >> (width - q - 1)) & 1 for q in range(width)]
        if layout == "parallel":
            joined = bits + bits
        elif layout == "nested":
            joined = bits + list(reversed(bits))
        elif layout == "adjacent":
            joined = [bit for value in bits for bit in (value, value)]
        else:
            raise ValueError(f"unknown pair layout: {layout}")
        row = 0
        for value in joined:
            row = 2 * row + value
        result[row][0] = 1
    return result


def process_to_state(a: Matrix) -> Matrix:
    """Input labels precede output labels; bending is bilinear, without conjugation."""
    return [[a[row][column]] for column in range(len(a[0])) for row in range(len(a))]


def state_to_process(state: Matrix, inputs: int, outputs: int) -> Matrix:
    assert len(state) == 2 ** (inputs + outputs) and len(state[0]) == 1
    return [[state[column * (2 ** outputs) + row][0]
             for column in range(2 ** inputs)] for row in range(2 ** outputs)]


def expected_matrices() -> dict[str, Matrix]:
    pi = math.pi
    asymmetric = multiply(z_spider(1, 1, pi / 3), H)
    rectangular = multiply(H, z_spider(2, 1, pi / 3))
    state_rectangle = tensor(z_spider(0, 1, pi / 7), x_spider(0, 2, pi / 3))
    bialgebra_zx = [[0.5, 0, 0, 0.5], [0, 0, 0, 0],
                    [0, 0, 0, 0], [0, 0.5, 0.5, 0]]
    forward = cnot(2, 0, 1)
    reverse = cnot(2, 1, 0)
    inverse_root = 1 / math.sqrt(2)
    phase_third = [[1, 0], [0, cmath.exp(1j * pi / 3)]]
    # Execution order is explicit: H0; phase(π/3)2; CX02; CX20; CX02.
    circuit = identity(8)
    for gate in [local_gate(3, 0, H), local_gate(3, 2, phase_third),
                 cnot(3, 0, 2), cnot(3, 2, 0), cnot(3, 0, 2)]:
        circuit = multiply(gate, circuit)
    return {
        "empty": [[1]],
        "wire": identity(2),
        "cup": [[1], [0], [0], [1]],
        "cap": [[1, 0, 0, 1]],
        "swap": wire_permutation([1, 0]),
        "hadamard": H,
        "z00_zero": [[2]],
        "z00_pi": [[0]],
        "x00_quarter": [[1 + cmath.exp(1j * pi / 4)]],
        "z_state_negative": [[1], [cmath.exp(-1j * pi / 3)]],
        "z_effect_pi": [[1, -1]],
        "z_rectangular": z_spider(2, 1, pi / 3),
        "x_rectangular": x_spider(1, 2, -pi / 2),
        "stack_asymmetric": tensor(z_spider(0, 1, pi / 3), H),
        "compose_asymmetric": asymmetric,
        "transpose_asymmetric": transpose(rectangular),
        "conjugate_asymmetric": conjugate(asymmetric),
        "adjoint_asymmetric": conjugate(transpose(rectangular)),
        "colorswap_asymmetric": multiply(multiply(H, asymmetric), H),
        "triangle": [[1, 0], [1, 1]],
        "triangle_left": [[1, 1], [0, 1]],
        "repeat_empty": [[1]],
        "repeat_hadamard": tensor(H, H),
        "cycle3": wire_permutation([1, 2, 0]),
        "cycle3_inverse": wire_permutation([2, 0, 1]),
        "cycle3_compose": wire_permutation([0, 2, 1]),
        "nonadjacent_swap": wire_permutation([3, 1, 2, 0]),
        "permutation_zero": [[1]],
        "permutation_one": identity(2),
        "block_unequal": wire_permutation([2, 0, 1]),
        "block_empty_left": identity(8),
        "block_empty_right": identity(8),
        "gap_unequal": wire_permutation([3, 2, 0, 1]),
        "middle_empty": wire_permutation([0, 3, 1, 2]),
        "scalar_zero_primitive": [[0]],
        "scalar_one_primitive": [[1]],
        "scalar_minus_one_primitive": [[-1]],
        "scalar_i_primitive": [[1j]],
        "scalar_inverse_root": [[1 / math.sqrt(2)]],
        "scalar_two": [[2]],
        "scalar_root": [[math.sqrt(2)]],
        "scalar_half": [[0.5]],
        "scalar_root_power_three": [[math.sqrt(2) ** 3]],
        "scalar_general_primitive": [[(1 + cmath.exp(1j * pi / 3) + cmath.exp(1j * pi / 5)
                                        - cmath.exp(1j * (pi / 3 + pi / 5))) / math.sqrt(2)]],
        "pair_state_zero": [[1]],
        "pair_effect_zero": [[1]],
        "pair_state_two": pair_state(2),
        "pair_effect_two": transpose(pair_state(2)),
        "nested_pair_state_two": pair_state(2, "nested"),
        "nested_pair_effect_two": transpose(pair_state(2, "nested")),
        "stacked_cups_two": pair_state(2, "adjacent"),
        "stacked_caps_two": transpose(pair_state(2, "adjacent")),
        "stacked_cups_three": pair_state(3, "adjacent"),
        "pair_closure_two": [[4]],
        "pair_yank_two": identity(4),
        "choi_rectangular": process_to_state(rectangular),
        "choi_rectangular_roundtrip": rectangular,
        "state_process_rectangular": state_to_process(state_rectangle, 1, 2),
        "state_roundtrip_rectangular": state_rectangle,
        "choi_effect_transpose": [[1], [1j]],
        "choi_effect_conjugate": [[1], [-1j]],
        "choi_zero_input": z_spider(0, 2, pi / 7),
        "choi_zero_output": transpose(z_spider(2, 0, pi / 7)),
        "choi_vacuum": [[1]],
        "state_zero": [[1], [0]],
        "state_one": [[0], [1]],
        "state_plus": [[1 / math.sqrt(2)], [1 / math.sqrt(2)]],
        "state_minus": [[1 / math.sqrt(2)], [-1 / math.sqrt(2)]],
        "state_basis_010": [[complex(index == 2)] for index in range(8)],
        "state_basis_vacuum": [[1]],
        "state_uniform_vacuum": [[1]],
        "state_uniform_three": [[1]] * 8,
        "hopf_zx_phased": [[value / 2 for value in row] for row in
                            multiply(x_spider(0, 1, -pi / 5), z_spider(1, 0, pi / 3))],
        "hopf_xz_phased": [[value / 2 for value in row] for row in
                            multiply(z_spider(0, 1, -pi / 5), x_spider(1, 0, pi / 3))],
        "red_pair_pi": [[0], [1], [1], [0]],
        "copy_green_state": [[1], [1]],
        "copy_red_state": [[math.sqrt(2)], [0]],
        "green_fusion_two_wires": [[1 + cmath.exp(1j * (pi / 3 - pi / 5))]],
        "red_fusion_three_wires": x_spider(1, 2, pi / 3 - pi / 5),
        "green_disconnected": [[1, cmath.exp(1j * pi / 3)],
                                [cmath.exp(-1j * pi / 5), cmath.exp(1j * (pi / 3 - pi / 5))]],
        "green_nullary_product": [[4]],
        "green_negative_period": z_spider(0, 2, pi / 3),
        "raw_copy_even_fanout": [[math.sqrt(2) if i == 0 else 0] for i in range(8)],
        "raw_copy_odd_fanout": [[math.sqrt(2) * cmath.exp(1j * pi / 3) if i == 7 else 0]
                                for i in range(8)],
        "raw_copy_odd_zero_outputs": [[math.sqrt(2) * cmath.exp(1j * pi / 3)]],
        "pi_copy_green_state": [[cmath.exp(1j * pi / 3)] if i == 0 else [1 if i == 7 else 0]
                                 for i in range(8)],
        "pi_copy_green_nullary": [[1 + cmath.exp(1j * pi / 3)]],
        "bialgebra_zx_expanded": bialgebra_zx,
        "bialgebra_phase_spectator": tensor(bialgebra_zx, z_spider(1, 1, pi / 3)),
        "hopf_three_internal": multiply(x_spider(3, 0, -pi / 5), z_spider(0, 3, pi / 3)),
        "hopf_four_internal": multiply(x_spider(4, 0, -pi / 5), z_spider(0, 4, pi / 3)),
        "basis_one_green_fanout": [[cmath.exp(1j * pi / 3) if i == 7 else 0] for i in range(8)],
        "triangle_spider_cancellation": identity(2),
        "gate_z": [[1, 0], [0, -1]],
        "gate_x": [[0, 1], [1, 0]],
        "gate_rz": phase_third,
        "source_hadamard_phase": scale(cmath.exp(1j * pi / 4), H),
        "cnot_raw": scale(inverse_root, forward),
        "cnot_r_raw": scale(inverse_root, forward),
        "cnot_reverse_raw": scale(inverse_root, reverse),
        "cnot_reverse_r_raw": scale(inverse_root, reverse),
        "cnot_hadamard_reverse_raw": scale(inverse_root, reverse),
        "cnot_normalized": forward,
        "cnot_reverse_normalized": reverse,
        "cnot_raw_double": scale(0.5, identity(4)),
        "three_cnots_raw": scale(1 / (2 * math.sqrt(2)), wire_permutation([1, 0])),
        "three_cnots_normalized": wire_permutation([1, 0]),
        "ingest_cnot_01": cnot(3, 0, 1),
        "ingest_cnot_02": cnot(3, 0, 2),
        "ingest_cnot_10": cnot(3, 1, 0),
        "ingest_cnot_12": cnot(3, 1, 2),
        "ingest_cnot_20": cnot(3, 2, 0),
        "ingest_cnot_21": cnot(3, 2, 1),
        "ingest_cnot_02_raw": scale(inverse_root, cnot(3, 0, 2)),
        "ingest_cnot_20_raw": scale(inverse_root, cnot(3, 2, 0)),
        "ingest_rational_pi": local_gate(3, 2, phase_third),
        "place_nonunitary_triangle": local_gate(3, 1, [[1, 0], [1, 1]]),
        "ingest_multiple_cnots": circuit,
        "ingest_multiple_cnots_raw": scale(inverse_root ** 3, circuit),
        "ingest_empty_vacuum": [[1]],
        "ingest_empty_two": identity(4),
        "bell_preparation": [[1], [0], [0], [1]],
        "bell_measurement_11": [[0, 1, -1, 0]],
        "teleportation_00": identity(2),
        "teleportation_01": identity(2),
        "teleportation_10": identity(2),
        "teleportation_11": identity(2),
        "teleportation_23": identity(2),
        "teleportation2_00": identity(2),
        "teleportation2_01": identity(2),
        "teleportation2_10": identity(2),
        "teleportation2_11": identity(2),
        "teleportation2_23": identity(2),
    }


def arithmetic(tree: object) -> complex:
    if isinstance(tree, (int, float)):
        return complex(tree)
    if isinstance(tree, str):
        return {"i": 1j, "pi": complex(math.pi)}[tree]
    if not isinstance(tree, list) or not tree:
        raise ValueError(f"invalid actual arithmetic tree: {tree!r}")
    op, *arguments = tree
    values = [arithmetic(arg) for arg in arguments]
    if op == "add":
        return values[0] + values[1]
    if op == "sub":
        return values[0] - values[1]
    if op == "mul":
        return values[0] * values[1]
    if op == "div":
        return values[0] / values[1]
    if op == "pow":
        return values[0] ** values[1]
    if op == "neg":
        return -values[0]
    if op == "inv":
        return 1 / values[0]
    if op == "conj":
        return values[0].conjugate()
    if op == "complex":
        assert abs(values[0].imag) < TOLERANCE and abs(values[1].imag) < TOLERANCE
        return complex(values[0].real, values[1].real)
    if op in ("sqrt", "sin", "cos", "exp"):
        return getattr(cmath, op)(values[0])
    raise ValueError(f"unknown actual arithmetic operation: {op!r}")


def check(output: str) -> tuple[int, int, float]:
    if any("error:" in line or "error(" in line for line in output.splitlines()):
        raise AssertionError("Lean exporter transcript contains an error")
    actual = {}
    for line in output.splitlines():
        if "ZXJSON " in line:
            record = json.loads(line.split("ZXJSON ", 1)[1])
            name = record["name"]
            if name in actual:
                raise AssertionError(f"duplicate actual fixture: {name}")
            actual[name] = record
    expected = expected_matrices()
    if actual.keys() != expected.keys():
        raise AssertionError(f"fixture coverage differs: missing={expected.keys() - actual.keys()}, "
                             f"extra={actual.keys() - expected.keys()}")
    entries = 0
    maximum = 0.0
    for name, want in expected.items():
        record = actual[name]
        assert 2 ** record["outputs"] == len(want), name
        assert 2 ** record["inputs"] == len(want[0]), name
        flat = [value for row in want for value in row]
        assert len(record["entries"]) == len(flat), name
        for index, (tree, value) in enumerate(zip(record["entries"], flat)):
            got = arithmetic(tree)
            if not (math.isfinite(got.real) and math.isfinite(got.imag)):
                raise AssertionError(f"{name}[{index}]: nonfinite actual entry {got}")
            error = abs(got - value)
            maximum = max(maximum, error)
            if error > TOLERANCE:
                raise AssertionError(f"{name}[{index}]: actual={got}, expected={value}, error={error}")
        entries += len(flat)
    # These independent expectations must distinguish composition from its reverse.
    reverse = multiply(H, z_spider(1, 1, math.pi / 3))
    assert any(abs(a - b) > 0.1 for ar, br in zip(expected["compose_asymmetric"], reverse)
               for a, b in zip(ar, br))
    actual_two = arithmetic(actual["z00_zero"]["entries"][0])
    actual_one = arithmetic(actual["empty"]["entries"][0])
    factor = actual_two / actual_one
    assert abs(factor - 2) <= TOLERANCE and abs(abs(factor) - 1) > 0.5
    assert abs(arithmetic(actual["z00_pi"]["entries"][0])) <= TOLERANCE
    assert abs(actual_one) > 0.5
    raw_cnot_factor = arithmetic(actual["cnot_raw"]["entries"][0])
    assert abs(raw_cnot_factor - 1 / math.sqrt(2)) <= TOLERANCE
    assert abs(abs(raw_cnot_factor) - 1) > 0.2
    circuit_factor = (arithmetic(actual["ingest_multiple_cnots_raw"]["entries"][0]) /
                      arithmetic(actual["ingest_multiple_cnots"]["entries"][0]))
    assert abs(circuit_factor - raw_cnot_factor ** 3) <= TOLERANCE
    assert expected["ingest_cnot_02"] != expected["ingest_cnot_20"]
    # This rational parameter denotes π/3, so radians-only import would be detected.
    assert abs(expected["ingest_rational_pi"][1][1] - cmath.exp(1j / 3)) > 0.5
    return len(actual), entries, maximum


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="read an existing Lean exporter transcript")
    arguments = parser.parse_args()
    if arguments.output:
        output = arguments.output.read_text()
    else:
        run = subprocess.run(["lake", "env", "lean", "scripts/vyzx/Export.lean"],
                             text=True, capture_output=True, check=False)
        if run.returncode:
            sys.stderr.write(run.stdout + run.stderr)
            return run.returncode
        output = run.stdout
    fixtures, entries, error = check(output)
    print(f"VyZX independent actual-output check passed: {fixtures} fixtures, "
          f"{entries} entries, maximum absolute error {error:.3g} (limit {TOLERANCE:g}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
