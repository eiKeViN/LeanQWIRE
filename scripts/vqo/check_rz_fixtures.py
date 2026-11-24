"""Check literal Fourier arithmetic native lists against independent arithmetic.

Expected values are Python integers, never Lean source evaluator outputs. Every
sample includes nonzero scalar phases and a coherent Fourier spectator. Complete
complex vectors are compared, without quotienting by global phase.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

from scripts.shor.native import SparseSimulator, natural, require, reverse_bits
from scripts.vqo.check_fixtures import compare, expected_basis, product_state, put_word, word


def arithmetic(case: dict[str, Any], initial: int) -> int:
    """Independent finite-word reference, preserving every unspecified bit."""
    kind = case["kind"]
    target = case.get("target", [])
    if kind == "add":
        return put_word(initial, target, word(initial, target) + word(initial, case["addend"]))
    if kind == "constant-add":
        return put_word(initial, target, word(initial, target) + case["constant"])
    if kind == "constant-subtract":
        return put_word(initial, target, word(initial, target) - case["constant"])
    if kind == "compare-lt":
        return initial ^ (int(word(initial, target) < case["constant"]) << case["flag"])
    if kind == "constant-modular-add":
        return put_word(initial, target, (word(initial, target) + case["constant"]) % case["modulus"])
    if kind == "controlled-constant-modular-add":
        if not ((initial >> case["control"]) & 1):
            return initial
        return put_word(initial, target, (word(initial, target) + case["constant"]) % case["modulus"])
    if kind == "source-fixed-multiply":
        a, b = word(initial, case["left"]), word(initial, case["right"])
        value = word(initial, target) + a * reverse_bits(b, len(target))
        initial = put_word(initial, case["right"], reverse_bits(b, len(target)))
        return put_word(initial, target, value)
    if kind == "highbit":
        high = bool(word(initial, target) & (1 << (len(target) - 1)))
        return initial ^ (int(high != case["complement"]) << case["flag"])
    if kind == "literal-xor-constant":
        return put_word(initial, target, word(initial, target) ^ case["constant"])
    return expected_basis(case, initial)


def place(state: dict[int, complex], layout: list[int]) -> dict[int, complex]:
    require(sorted(layout) == list(range(len(layout))), "layout is not a complete permutation")
    return {sum(((basis >> i) & 1) << q for i, q in enumerate(layout)): amp
            for basis, amp in state.items()}


def sample(case: dict[str, Any], basis: int) -> tuple[dict[int, complex], dict[int, complex]]:
    width = case["qubits"]
    values = [{"mode": "nor", "bit": bool((basis >> i) & 1), "phase": 2 * i + 1}
              for i in range(width)]
    for q in case["phiSpectators"]:
        values[q] = {"mode": "phi", "phase": 2 * q + 1, "relative": 1 << (case["phaseBits"] - 1)}
    logical = product_state(values, list(range(width)), case["phaseBits"])
    expected: dict[int, complex] = {}
    for b, amp in logical.items():
        result = arithmetic(case, b)
        expected[result] = expected.get(result, 0j) + amp
    return place(logical, case["inputLayout"]), place(expected, case["outputLayout"])


def simulate(case: dict[str, Any], initial: dict[int, complex], tolerance: float) -> dict[int, complex]:
    sim = SparseSimulator(case["qubits"], 1e-14)
    sim.state = initial
    for index, gate in enumerate(case["gates"]):
        sim.step(gate, index)
    require(sim.dropped_l2_sum <= tolerance / 4, "pruning exceeded independent error budget")
    return sim.state


def run_case(case: dict[str, Any], tolerance: float) -> tuple[int, float]:
    width = natural(case["qubits"], "qubits")
    require(width <= 16, "fixture exceeds the declared small-state validation scope")
    require(case["gateCount"] == len(case["gates"]), "incorrect exported gate count")
    require(case["typed"], "arithmetic fixture failed source mode checking")
    inputs = case["inputs"]
    require(isinstance(inputs, list) and bool(inputs), "arithmetic fixture has no inputs")
    require(all(type(x) is int and 0 <= x < 1 << width for x in inputs), "invalid input basis")
    require(bool(case["phiSpectators"]), "fixture omits its coherent spectator")
    maximum = 0.0
    for index, basis in enumerate(inputs):
        initial, expected = sample(case, basis)
        maximum = max(maximum, compare(simulate(case, initial, tolerance), expected, tolerance,
                                       f"{case['name']} input {index}"))
    return len(inputs), maximum


def fault_checks(cases: list[dict[str, Any]], tolerance: float) -> int:
    """Require sensitivity to wrong comparison polarity, global phase and frames."""
    comparison = next(case for case in cases if case["kind"] == "compare-lt")
    basis = comparison["inputs"][0]
    initial, expected = sample(comparison, basis)
    actual = simulate(comparison, initial, tolerance)
    mask = 1 << comparison["outputLayout"][comparison["flag"]]
    faults = [
        {b ^ mask: amp for b, amp in actual.items()},
        {b: 1j * amp for b, amp in actual.items()},
        {b: (-amp if (b >> comparison["outputLayout"][comparison["phiSpectators"][0]]) & 1 else amp)
         for b, amp in actual.items()},
    ]
    detected = 0
    for index, faulty in enumerate(faults):
        try:
            compare(faulty, expected, tolerance, f"injected fault {index}")
        except ValueError:
            detected += 1
    require(detected == len(faults), "checker failed its polarity/phase/spectator fault injections")
    return detected


def check(path: Path, tolerance: float = 1e-8) -> dict[str, Any]:
    require(math.isfinite(tolerance) and 0 < tolerance <= 1e-6, "invalid numerical tolerance")
    data = json.loads(path.read_text())
    require(data.get("format") == "leanqwire-vqo-rz-native-v1", "unsupported fixture format")
    cases, rejections = data["cases"], data["rejections"]
    require(isinstance(cases, list) and bool(cases), "no Fourier arithmetic fixtures exported")
    require(isinstance(rejections, list) and bool(rejections), "no invalid-source regressions exported")
    names = [case["name"] for case in cases + rejections]
    require(len(names) == len(set(names)), "duplicate fixture names")
    for rejection in rejections:
        require(rejection["rejected"], f"invalid source unexpectedly accepted: {rejection['name']}")
        require(rejection["stage"] in ("bounds", "mode"), "unknown rejection boundary")
    total, maximum = 0, 0.0
    for case in cases:
        count, error = run_case(case, tolerance)
        total += count
        maximum = max(maximum, error)
    return {"cases": len(cases), "inputs": total, "rejections": len(rejections),
            "faultsDetected": fault_checks(cases, tolerance),
            "maximumL2Error": maximum, "tolerance": tolerance}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("--tolerance", type=float, default=1e-8)
    args = parser.parse_args()
    print(json.dumps(check(args.fixtures, args.tolerance)))


if __name__ == "__main__":
    main()
