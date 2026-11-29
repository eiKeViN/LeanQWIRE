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


def expected_matrices() -> dict[str, Matrix]:
    pi = math.pi
    asymmetric = multiply(z_spider(1, 1, pi / 3), H)
    rectangular = multiply(H, z_spider(2, 1, pi / 3))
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
