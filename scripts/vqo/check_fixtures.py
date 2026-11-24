"""Check actual VQO native outputs against independent word/phase semantics.

All gates come from the Lean exporter. Classical expected results use Python
integer arithmetic and preserve every unmentioned coordinate. Symbolic OQASM
states use a separate product-amplitude interpretation, retaining global phase.
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
from pathlib import Path
from typing import Any

from scripts.shor.native import SparseSimulator, natural, require


def word(basis: int, positions: list[int]) -> int:
    return sum(((basis >> q) & 1) << i for i, q in enumerate(positions))


def put_word(basis: int, positions: list[int], value: int) -> int:
    for i, q in enumerate(positions):
        basis = (basis & ~(1 << q)) | (((value >> i) & 1) << q)
    return basis


def expected_basis(case: dict[str, Any], initial: int) -> int:
    kind = case["kind"]
    target = case.get("target", [])
    value = word(initial, target)
    modulus = 1 << len(target)
    if kind == "add":
        value += word(initial, case["addend"]) + ((initial >> case["carry"]) & 1)
    elif kind == "constant-add":
        value += case["constant"] + ((initial >> case["carry"]) & 1)
    elif kind == "controlled-add":
        if (initial >> case["control"]) & 1:
            value += word(initial, case["addend"]) + ((initial >> case["carry"]) & 1)
    elif kind == "controlled-constant-add":
        if (initial >> case["control"]) & 1:
            value += case["constant"]
    elif kind == "subtract":
        value -= word(initial, case["addend"])
    elif kind == "greater":
        return initial ^ (int(word(initial, case["left"]) > word(initial, case["right"])) << case["flag"])
    elif kind == "negate":
        value = modulus - 1 - value
    elif kind == "initialize":
        value ^= case["constant"]
    elif kind == "multiply":
        value += word(initial, case["left"]) * word(initial, case["right"])
    elif kind == "constant-multiply":
        value += word(initial, case["source"]) * case["constant"]
    elif kind == "fixed-constant-multiply":
        bits, constant = word(initial, case["source"]), case["constant"]
        first_half = (constant // 2) % modulus
        value += (constant % modulus) * (bits & 1)
        value += sum((first_half >> (i - 1)) * ((bits >> i) & 1)
                     for i in range(1, len(target)))
    elif kind == "fixed-multiply":
        a, b = word(initial, case["left"]), word(initial, case["right"])
        value += sum((a >> i) * ((b >> i) & 1) for i in range(len(target)))
    elif kind == "multiply-add-benchmark":
        a, b = word(initial, case["left"]), word(initial, case["right"])
        value += 3 * (a + b + 2 * a * b)
    elif kind == "modular-add":
        value = (value + word(initial, case["addend"])) % word(initial, case["modulusWord"])
    elif kind == "modular-multiply-in-place":
        value = value * case["constant"] % case["modulus"]
    elif kind == "modular-multiply":
        value = word(initial, case["source"]) * case["constant"] % case["modulus"]
        initial = put_word(initial, case["source"], 0)
    elif kind == "modular-accumulate":
        value = (value + word(initial, case["source"]) * case["constant"]) % case["modulus"]
    elif kind == "rotate-left":
        value = (value << 1) | (value >> (len(target) - 1))
    elif kind == "modular-double":
        source = value
        mod = word(initial, case["modulusWord"])
        value = (2 * source) % mod
        initial = (initial & ~(1 << case["flag"])) | (int(mod <= 2 * source) << case["flag"])
    elif kind == "divmod":
        quotient, value = divmod(value, case["modulus"]) if case["modulus"] else (0, value)
        initial = put_word(initial, case["quotient"], quotient)
    elif kind in ("quotient-oracle", "remainder-oracle"):
        source, mod = word(initial, case["source"]), case["modulus"]
        result = (source // mod if mod else 0) if kind == "quotient-oracle" else (source % mod if mod else source)
        value ^= result
    else:
        raise ValueError(f"unsupported independent arithmetic specification: {kind!r}")
    return put_word(initial, target, value % modulus)


def product_state(values: list[dict[str, Any]], layout: list[int], precision: int) -> dict[int, complex]:
    require(sorted(layout) == list(range(len(values))), "symbolic layout must be a complete permutation")
    result = {0: 1 + 0j}
    scale = 1 << precision
    for entry, q in zip(values, layout):
        phase = cmath.exp(2j * math.pi * entry["phase"] / scale)
        if entry["mode"] == "nor":
            b = int(entry["bit"])
            require(b in (0, 1), "invalid symbolic bit")
            result = {basis | (b << q): amp * phase for basis, amp in result.items()}
        else:
            require(entry["mode"] == "phi", "unsupported symbolic mode")
            relative = cmath.exp(2j * math.pi * entry["relative"] / scale)
            updated = {}
            for basis, amp in result.items():
                updated[basis] = amp * phase / math.sqrt(2)
                updated[basis | (1 << q)] = amp * phase * relative / math.sqrt(2)
            result = updated
    return result


def compare(actual: dict[int, complex], expected: dict[int, complex], budget: float, label: str) -> float:
    error = math.sqrt(sum(abs(actual.get(q, 0j) - expected.get(q, 0j)) ** 2
                          for q in actual.keys() | expected.keys()))
    require(error <= budget, f"{label}: complete state error {error:.3g} exceeds {budget:.3g}")
    return error


def run_case(case: dict[str, Any], tolerance: float) -> tuple[int, float]:
    width = natural(case["qubits"], "qubits")
    gates = case["gates"]
    require(isinstance(gates, list), "gates must be a list")
    require(case["gateCount"] == len(gates), "declared gate count differs from actual output")
    if case["kind"] == "oqasm":
        precision = natural(case["phaseBits"], "phaseBits")
        require(len(case["inputValues"]) == width == len(case["outputValues"]), "incomplete source state")
        initial = product_state(case["inputValues"], case["inputLayout"], precision)
        expected = product_state(case["outputValues"], case["outputLayout"], precision)
        samples = [(initial, expected)]
    else:
        inputs = case["inputs"]
        require(isinstance(inputs, list) and bool(inputs), "arithmetic fixture has no inputs")
        require(all(type(x) is int and 0 <= x < 1 << width for x in inputs), "invalid input basis")
        samples = [({x: 1 + 0j}, {expected_basis(case, x): 1 + 0j}) for x in inputs]
    maximum = 0.0
    for index, (initial, expected) in enumerate(samples):
        sim = SparseSimulator(width, 1e-14)
        sim.state = initial
        for i, gate in enumerate(gates):
            sim.step(gate, i)
        require(sim.dropped_l2_sum <= tolerance / 4, "pruning exceeded the independent error budget")
        maximum = max(maximum, compare(sim.state, expected, tolerance, f"{case['name']} input {index}"))
    return len(samples), maximum


def check(path: Path, tolerance: float = 1e-8) -> dict[str, Any]:
    data = json.loads(path.read_text())
    require(data.get("format") == "leanqwire-vqo-native-v1", "unsupported fixture format")
    cases = data["cases"]
    require(isinstance(cases, list) and bool(cases), "no VQO fixtures exported")
    names = [case["name"] for case in cases]
    require(len(names) == len(set(names)), "duplicate fixture names")
    total, maximum = 0, 0.0
    for case in cases:
        count, error = run_case(case, tolerance)
        total += count
        maximum = max(maximum, error)
    return {"cases": len(cases), "inputs": total, "maximumL2Error": maximum, "tolerance": tolerance}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("--tolerance", type=float, default=1e-8)
    args = parser.parse_args()
    print(json.dumps(check(args.fixtures, args.tolerance)))


if __name__ == "__main__":
    main()
