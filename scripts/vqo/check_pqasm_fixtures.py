"""Check actual PQASM native gates against independent complete-state matrices.

References are closed amplitude kernels, not exported symbolic evaluations or
copies of the native decomposition. Inverse references use conjugate transpose.
Nonzero scalar phases, arbitrary coherent spectators and both physical layouts
remain in every comparison; no quotient by global phase is taken.
"""

from __future__ import annotations

import argparse
import cmath
import copy
import json
import math
from pathlib import Path
from typing import Any

from scripts.shor.native import SparseSimulator, natural, require, reverse_bits
from scripts.vqo.check_fixtures import compare, product_state


def place(state: dict[int, complex], layout: list[int]) -> dict[int, complex]:
    require(sorted(layout) == list(range(len(layout))), "incomplete physical layout")
    return {sum(((basis >> i) & 1) << q for i, q in enumerate(layout)): amp
            for basis, amp in state.items()}


def kernel(case: dict[str, Any], y: int, x: int) -> complex:
    """Logical target-register matrix entry, including literal cutoff behavior."""
    width, kind = case["targetSize"], case["kind"]
    if kind == "identity":
        return complex(x == y)
    if kind == "many-cr":
        if x != y:
            return 0j
        target, count, cut = case["offset"], case["count"], case["cut"]
        angle = sum(((x >> (target + d)) & 1) * ((x >> target) & 1) / 2 ** (d + 1)
                    for d in range(max(1, cut), count))
        return cmath.exp(2j * math.pi * angle)
    if kind == "half-k":
        phase = sum(((y >> i) & 1) / 2 ** case["rotation"] for i in range(width))
        sign = (-1) ** ((x & y).bit_count())
        return sign * cmath.exp(2j * math.pi * phase) / math.sqrt(1 << width)
    if kind == "prefix-phase":
        active = case["prefix"]
        if x >> active != y >> active:
            return 0j
        phase = sum(((y >> entry["target"]) & 1) * entry["sign"] / 2 ** entry["power"]
                    for entry in case["rotations"])
        sign = (-1) ** ((x & y & ((1 << active) - 1)).bit_count())
        return sign * cmath.exp(2j * math.pi * phase) / math.sqrt(1 << active)
    if kind == "appx-qft":
        cut, stop, size = case["cut"], case["stop"], case["size"]
        # This complete transform has an independent DFT reference. The literal
        # increasing-source order reverses its input bits in this convention.
        if cut == 0 and stop == size == width:
            return cmath.exp(2j * math.pi * y * reverse_bits(x, width) / (1 << width)) / math.sqrt(1 << width)
        active = sum(1 << i for i in range(cut, stop))
        if (x & ~active) != (y & ~active):
            return 0j
        turns = sum(((x >> i) & 1) * ((y >> i) & 1) / 2
                    + sum(((x >> j) & 1) * ((y >> i) & 1) / 2 ** (j - i + 1)
                          for j in range(i + max(1, cut), size))
                    for i in range(cut, stop))
        return cmath.exp(2j * math.pi * turns) / math.sqrt(1 << max(0, stop - cut))
    if kind == "embedded-layout":
        # Source REV changes the logical register and output placement; X then
        # H on index zero is the two-by-two H X matrix on that reversed word.
        x = reverse_bits(x, width) ^ 1
        if x >> 1 != y >> 1:
            return 0j
        return (-1) ** (x & y & 1) / math.sqrt(2)
    raise ValueError(f"unknown independent PQASM kernel: {kind!r}")


def reference(case: dict[str, Any], state: dict[int, complex]) -> dict[int, complex]:
    count = 1 << case["targetSize"]
    mask = count - 1
    output: dict[int, complex] = {}
    for basis, amp in state.items():
        x, rest = basis & mask, basis & ~mask
        for y in range(count):
            coefficient = kernel(case, x, y).conjugate() if case.get("inverse", False) else kernel(case, y, x)
            if abs(coefficient) > 1e-15:
                output[rest | y] = output.get(rest | y, 0j) + coefficient * amp
    return output


def sample(case: dict[str, Any], basis: int) -> tuple[dict[int, complex], dict[int, complex]]:
    values = [{"mode": "nor", "bit": bool((basis >> i) & 1), "phase": 2 * i + 1}
              for i in range(case["qubits"])]
    for q in case["phiSpectators"]:
        values[q] = {"mode": "phi", "phase": 2 * q + 1, "relative": 37}
    state = product_state(values, list(range(case["qubits"])), case["phaseBits"])
    return place(state, case["inputLayout"]), place(reference(case, state), case["outputLayout"])


def simulate(case: dict[str, Any], initial: dict[int, complex], tolerance: float) -> dict[int, complex]:
    sim = SparseSimulator(case["qubits"], 1e-14)
    sim.state = initial
    for index, gate in enumerate(case["gates"]):
        sim.step(gate, index)
    require(sim.dropped_l2_sum <= tolerance / 4, "pruning exceeds independent error budget")
    return sim.state


def run_case(case: dict[str, Any], tolerance: float) -> tuple[int, float]:
    width = natural(case["qubits"], "qubits")
    require(width <= 10, "fixture exceeds declared small-state scope")
    require(case["targetSize"] + len(case["phiSpectators"]) == width, "incomplete source schema")
    require(case["phiSpectators"] == list(range(case["targetSize"], width)), "invalid spectator schema")
    require(bool(case["phiSpectators"]), "missing coherent spectator")
    require(case["gateCount"] == len(case["gates"]), "incorrect actual gate count")
    require(case["sourceAccepted"] == case["expectedSourceAccepted"], "source typing scope changed")
    require(len(case["inputReady"]) == len(case["inputs"]), "incomplete local-domain results")
    if case["requireReady"]:
        require(all(case["inputReady"]), "domain-safe fixture was rejected")
    maximum = 0.0
    for basis in case["inputs"]:
        require(type(basis) is int and 0 <= basis < 1 << case["targetSize"], "invalid input word")
        initial, expected = sample(case, basis)
        actual = simulate(case, initial, tolerance)
        maximum = max(maximum, compare(actual, expected, tolerance, f"{case['name']} input {basis}"))
        if "physicalDaggerGates" in case:
            dagger = dict(case, gates=case["physicalDaggerGates"])
            maximum = max(maximum, compare(simulate(dagger, initial, tolerance), actual, tolerance,
                                           f"{case['name']} syntax inverse versus physical dagger {basis}"))
    return len(case["inputs"]), maximum


def fault_checks(cases: list[dict[str, Any]], tolerance: float) -> int:
    case = next(c for c in cases if c["kind"] == "half-k" and not c.get("inverse", False))
    initial, expected = sample(case, case["inputs"][0])
    actual = simulate(case, initial, tolerance)
    spectator = case["outputLayout"][case["phiSpectators"][0]]
    faults = [{b: 1j * a for b, a in actual.items()},
              {b: (-a if b & (1 << spectator) else a) for b, a in actual.items()}]
    mutated = copy.deepcopy(case)
    angle_gate = next(g for g in mutated["gates"] if g["op"] == "u3" and g["theta"] == [0, 1]
                      and g["lambda"] != [0, 1])
    angle_gate["lambda"][0] += angle_gate["lambda"][1]
    faults.append(simulate(mutated, initial, tolerance))
    detected = 0
    for index, faulty in enumerate(faults):
        try:
            compare(faulty, expected, tolerance, f"injected phase/spectator/angle fault {index}")
        except ValueError:
            detected += 1
    require(detected == len(faults), "checker missed a phase/spectator/angle fault")
    return detected


def check(path: Path, tolerance: float = 1e-8) -> dict[str, Any]:
    require(math.isfinite(tolerance) and 0 < tolerance <= 1e-6, "invalid tolerance")
    data = json.loads(path.read_text())
    require(data.get("format") == "leanqwire-vqo-pqasm-native-v1", "unsupported fixture format")
    cases, rejections = data["cases"], data["rejections"]
    require(bool(cases) and bool(rejections), "missing fixtures or rejected-domain regressions")
    names = [case["name"] for case in cases + rejections]
    require(len(names) == len(set(names)), "duplicate fixture names")
    for entry in rejections:
        require(entry["rejected"], f"unsafe source accepted: {entry['name']}")
        require(entry["stage"] in ("bounds", "domain"), "unknown rejection scope")
    require(data["symbolicInverseCounterexample"], "lost general-Phi symbolic inverse counterexample")
    total, maximum = 0, 0.0
    for case in cases:
        count, error = run_case(case, tolerance)
        total += count
        maximum = max(maximum, error)
    return {"cases": len(cases), "inputs": total, "rejections": len(rejections),
            "sourceAcceptedCases": sum(case["sourceAccepted"] for case in cases),
            "domainSafeCases": sum(all(case["inputReady"]) for case in cases),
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
