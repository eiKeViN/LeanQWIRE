#!/usr/bin/env python3
"""Independently check exported *actual* Shor U3/CNOT instruction lists.

No multiplicative-order oracle, ideal modular gate or successful-outcome
postselection is used by the simulator.  Expected amplitudes come directly from
the modular-exponentiation Fourier sum.  Angles in JSON are exact rational
coefficients of pi; floating arithmetic is used only for this independent check.

Usage:
  python -B -m scripts.shor.check_shor_circuits --qasm fixture.json [...]
  python -B -m scripts.shor.check_shor_circuits --self-test
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Any

from .native import SparseSimulator, natural, pi_phase, require, reverse_bits
from .qasm import affine_pi, check_qasm


def expected_amplitudes(N: int, a: int, n: int, m: int) -> dict[int, complex]:
    Q = 1 << m
    powers = [pow(a, j, N) for j in range(Q)]
    result: dict[int, complex] = {}
    for y in range(Q):
        targets: dict[int, complex] = {}
        for j, target in enumerate(powers):
            targets[target] = targets.get(target, 0j) + pi_phase(Fraction(-2 * y * j, Q)) / Q
        for target, amp in targets.items():
            physical = reverse_bits(y, m) | (reverse_bits(target, n) << m)
            result[physical] = amp
    return result


def compare_output(data: dict[str, Any], simulator: SparseSimulator, tolerance: float) -> dict[str, Any]:
    N, a, n, m, w = (data[k] for k in ("modulus", "base", "dataWidth", "precision", "workspace"))
    expected = expected_amplitudes(N, a, n, m)
    actual = simulator.state
    keys = actual.keys() | expected.keys()
    max_error = max((abs(actual.get(k, 0j) - expected.get(k, 0j)) for k in keys), default=0.0)
    l2_error = math.sqrt(sum(abs(actual.get(k, 0j) - expected.get(k, 0j)) ** 2 for k in keys))
    norm = sum(abs(amp) ** 2 for amp in actual.values())
    expected_norm = sum(abs(amp) ** 2 for amp in expected.values())
    scratch_mask = ((1 << w) - 1) << (m + n)
    scratch_mass = sum(abs(amp) ** 2 for k, amp in actual.items() if k & scratch_mask)
    invalid_mass = sum(abs(amp) ** 2 for k, amp in actual.items()
                       if reverse_bits((k >> m) & ((1 << n) - 1), n) >= N)
    require(abs(norm - 1) <= tolerance, f"output norm {norm} differs from one")
    require(abs(expected_norm - 1) <= tolerance, f"reference norm {expected_norm} differs from one")
    require(scratch_mass <= tolerance ** 2, f"workspace was not cleared: mass={scratch_mass}")
    require(invalid_mass <= tolerance ** 2, f"invalid arithmetic residue mass={invalid_mass}")
    require(simulator.dropped_l2_sum <= tolerance / 4,
            f"excess numerical pruning: sum of dropped two-norms={simulator.dropped_l2_sum}")
    require(max_error <= tolerance and l2_error <= tolerance,
            f"full amplitude mismatch (global phase retained): max={max_error}, L2={l2_error}")
    return {"norm": norm, "maxAmplitudeError": max_error, "l2Error": l2_error,
            "workspaceMass": scratch_mass, "invalidResidueMass": invalid_mass,
            "numericalPruningL2Sum": simulator.dropped_l2_sum,
            "finalSupport": len(actual), "peakSupport": simulator.peak_support}


def check_file(path: Path, args: argparse.Namespace) -> dict[str, Any]:
    started = time.monotonic()
    with path.open() as handle:
        data = json.load(handle)
    require(data.get("format") == "leanqwire-shor-native-v1", f"{path}: unsupported format")
    if data.get("status") == "classical-factor":
        N = natural(data.get("modulus"), "modulus")
        a = natural(data.get("base"), "base")
        d = natural(data.get("factor"), "factor")
        require(1 < N and 0 < a < N and math.gcd(a, N) != 1, "invalid classical-factor base")
        require(1 < d < N and N % d == 0 and d == math.gcd(a, N), "incorrect reported classical factor")
        require("gates" not in data, "classical gcd branch unexpectedly contains quantum instructions")
        return {"file": str(path), "modulus": N, "base": a, "factor": d,
                "classicalFactorChecked": True, "nativeGates": 0,
                "seconds": round(time.monotonic() - started, 3)}
    for key in ("modulus", "base", "dataWidth", "workspace", "precision", "qubits"):
        natural(data.get(key), key)
    N, a, n, w, m, qubits = (data[k] for k in
                            ("modulus", "base", "dataWidth", "workspace", "precision", "qubits"))
    require(1 < N and 0 < a < N and math.gcd(a, N) == 1, "quantum fixture must use a valid unit base")
    require(N <= 1 << n and qubits == m + n + w, "inconsistent register layout")
    require(isinstance(data.get("gates"), list), "missing actual native gate list")
    native_count = len(data["gates"])
    if "gateCount" in data:
        require(natural(data["gateCount"], "gateCount") == native_count, "incorrect native gate-count metadata")
    for name, operation in (("singleCount", "u3"), ("cnotCount", "cx")):
        if name in data:
            require(natural(data[name], name) == sum(g.get("op") == operation for g in data["gates"]),
                    f"incorrect {name} metadata")
    if "provedGateUpperBound" in data:
        budget = natural(data["provedGateUpperBound"], "provedGateUpperBound")
        expected_budget = 1 + 15 * m * (276424 * n * n + 554805 * n + 8) + 3 * m * m + 4 * m
        require(budget == expected_budget and native_count <= budget,
                "exported resource budget disagrees with the proved formula or actual list")
    if args.qasm:
        check_qasm(path.with_suffix(".qasm"), data)
    simulator = SparseSimulator(qubits, args.prune_tolerance)
    for i, gate in enumerate(data["gates"]):
        simulator.step(gate, i)
    report = compare_output(data, simulator, args.tolerance)
    return {"file": str(path), "modulus": N, "base": a, "precision": m, "qubits": qubits,
            "nativeGates": len(data["gates"]), "qasmChecked": args.qasm,
            **report, "seconds": round(time.monotonic() - started, 3)}


def self_test() -> None:
    # A controlled-NOT basis permutation is simulated rather than replaced by
    # a modular arithmetic operation.
    sim = SparseSimulator(2, 1e-14)
    sim.state = {0: 0.5, 1: 0.5j, 2: -0.5, 3: -0.5j}
    sim.step({"op": "cx", "control": 0, "target": 1}, 0)
    require(sim.state == {0: 0.5, 3: 0.5j, 2: -0.5, 1: -0.5j}, "CNOT self-test")
    # N=3,a=1,Q=2: explicit preparation and H/H†, no modular-action shortcut.
    data = {"modulus": 3, "base": 1, "dataWidth": 2, "workspace": 0, "precision": 1}
    sim = SparseSimulator(3, 1e-14)
    for i, (target, theta, phi, lam) in enumerate([(2, [1, 1], [0, 1], [1, 1]),
                                                (0, [1, 2], [0, 1], [1, 1]),
                                                (0, [-1, 2], [-1, 1], [0, 1])]):
        sim.step({"op": "u3", "target": target, "theta": theta, "phi": phi, "lambda": lam}, i)
    compare_output(data, sim, 1e-8)
    sim.step({"op": "u3", "target": 0, "theta": [2, 1], "phi": [0, 1], "lambda": [0, 1]}, 3)
    try:
        compare_output(data, sim, 1e-8)
    except ValueError:
        pass
    else:
        raise ValueError("global-phase self-test: a spurious minus sign was accepted")
    require(affine_pi(ast.parse("((-3/7)*pi)", mode="eval").body) == (Fraction(-3, 7), Fraction(0)),
            "exact QASM expression self-test")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument("--qasm", action="store_true", help="also check matching .qasm files instruction by instruction")
    parser.add_argument("--tolerance", type=float, default=1e-8)
    parser.add_argument("--prune-tolerance", type=float, default=1e-14)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    require(0 < args.tolerance < 1 and 0 <= args.prune_tolerance < args.tolerance / 4,
            "invalid numerical tolerances")
    if args.self_test:
        self_test()
        print("Independent simulator self-tests passed (including rejection of global-phase error)")
    require(bool(args.files) or args.self_test, "provide at least one exported fixture")
    for path in args.files:
        print(json.dumps(check_file(path, args), sort_keys=True))


if __name__ == "__main__":
    main()
