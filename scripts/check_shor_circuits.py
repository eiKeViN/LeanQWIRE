#!/usr/bin/env python3
"""Independently check exported *actual* Shor U3/CNOT instruction lists.

No multiplicative-order oracle, ideal modular gate or successful-outcome
postselection is used by the simulator.  Expected amplitudes come directly from
the modular-exponentiation Fourier sum.  Angles in JSON are exact rational
coefficients of pi; floating arithmetic is used only for this independent check.

Usage:
  python -B scripts/check_shor_circuits.py --qasm fixture.json [...]
  python -B scripts/check_shor_circuits.py --self-test
"""

from __future__ import annotations

import argparse
import ast
import cmath
from fractions import Fraction
from functools import lru_cache
import json
import math
from pathlib import Path
import re
import time
from typing import Any


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def natural(value: Any, name: str) -> int:
    require(type(value) is int and value >= 0, f"{name} must be a natural integer")
    return value


def rational(value: Any, name: str) -> Fraction:
    require(isinstance(value, list) and len(value) == 2, f"{name}: expected [numerator,denominator]")
    require(type(value[0]) is int and type(value[1]) is int and value[1] > 0,
            f"{name}: expected signed integer numerator and positive denominator")
    return Fraction(value[0], value[1])


@lru_cache(maxsize=None)
def pi_phase(coefficient: Fraction) -> complex:
    coefficient %= 2
    special = {Fraction(0): 1 + 0j, Fraction(1, 2): 1j,
               Fraction(1): -1 + 0j, Fraction(3, 2): -1j}
    if coefficient in special:
        return special[coefficient]
    return cmath.exp(1j * math.pi * float(coefficient))


@lru_cache(maxsize=None)
def u3_matrix(coefficients: tuple[int, ...]) -> tuple[complex, complex, complex, complex]:
    theta = Fraction(coefficients[0], coefficients[1]) % 4
    phi = Fraction(coefficients[2], coefficients[3])
    lam = Fraction(coefficients[4], coefficients[5])
    exact = {Fraction(0): (1.0, 0.0), Fraction(1): (0.0, 1.0),
             Fraction(2): (-1.0, 0.0), Fraction(3): (0.0, -1.0)}
    c, s = exact.get(theta, (math.cos(math.pi * float(theta) / 2),
                              math.sin(math.pi * float(theta) / 2)))
    return c, -pi_phase(lam) * s, pi_phase(phi) * s, pi_phase(phi + lam) * c


class SparseSimulator:
    def __init__(self, qubits: int, prune_tolerance: float) -> None:
        self.qubits = qubits
        self.prune_tolerance = prune_tolerance
        self.state: dict[int, complex] = {0: 1 + 0j}
        self.peak_support = 1
        self.dropped_l2_sum = 0.0

    def step(self, gate: dict[str, Any], index: int) -> None:
        if gate.get("op") == "cx":
            c = natural(gate.get("control"), f"gate {index} control")
            t = natural(gate.get("target"), f"gate {index} target")
            require(c < self.qubits and t < self.qubits and c != t,
                    f"gate {index}: invalid/aliased CNOT operands")
            cmask, tmask = 1 << c, 1 << t
            self.state = {(basis ^ tmask if basis & cmask else basis): amp
                          for basis, amp in self.state.items()}
            return
        require(gate.get("op") == "u3", f"gate {index}: unsupported instruction {gate.get('op')!r}")
        target = natural(gate.get("target"), f"gate {index} target")
        require(target < self.qubits, f"gate {index}: out-of-range U3 target")
        coefficients: list[int] = []
        for name in ("theta", "phi", "lambda"):
            q = rational(gate.get(name), f"gate {index} {name}")
            coefficients.extend((q.numerator, q.denominator))
        a, b, c, d = u3_matrix(tuple(coefficients))
        mask = 1 << target
        if b == 0 and c == 0:
            if a == 1 and d == 1:
                return
            self.state = {basis: amp * (d if basis & mask else a)
                          for basis, amp in self.state.items()}
            return
        if a == 0 and d == 0:
            self.state = {basis ^ mask: amp * (b if basis & mask else c)
                          for basis, amp in self.state.items()}
            return
        result: dict[int, complex] = {}
        for basis, amp in self.state.items():
            low = basis & ~mask
            if basis & mask:
                result[low] = result.get(low, 0j) + b * amp
                result[low | mask] = result.get(low | mask, 0j) + d * amp
            else:
                result[low] = result.get(low, 0j) + a * amp
                result[low | mask] = result.get(low | mask, 0j) + c * amp
        # Remove numerical zeros, never measurement branches.  Record the sum of
        # discarded two-norms so the final comparison can reject excessive pruning.
        removed_sq = 0.0
        for basis in list(result):
            if abs(result[basis]) <= self.prune_tolerance:
                removed_sq += abs(result.pop(basis)) ** 2
        self.dropped_l2_sum += math.sqrt(removed_sq)
        self.state = result
        self.peak_support = max(self.peak_support, len(result))


def reverse_bits(value: int, width: int) -> int:
    result = 0
    for _ in range(width):
        result = (result << 1) | (value & 1)
        value >>= 1
    return result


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


def affine_pi(node: ast.AST) -> tuple[Fraction, Fraction]:
    """Interpret exact QASM arithmetic as coefficient*pi + rational constant."""
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return Fraction(0), Fraction(node.value)
    if isinstance(node, ast.Name) and node.id == "pi":
        return Fraction(1), Fraction(0)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        a, b = affine_pi(node.operand)
        return (-a, -b) if isinstance(node.op, ast.USub) else (a, b)
    if isinstance(node, ast.BinOp):
        a, b = affine_pi(node.left)
        c, d = affine_pi(node.right)
        if isinstance(node.op, ast.Add):
            return a + c, b + d
        if isinstance(node.op, ast.Sub):
            return a - c, b - d
        if isinstance(node.op, ast.Mult):
            require(a * c == 0, "non-affine pi expression in QASM")
            return a * d + b * c, b * d
        if isinstance(node.op, ast.Div):
            require(c == 0 and d != 0, "non-rational or zero QASM denominator")
            return a / d, b / d
    raise ValueError(f"unsupported/non-exact QASM expression: {ast.dump(node)}")


@lru_cache(maxsize=None)
def qasm_angle(expression: str) -> Fraction:
    a, b = affine_pi(ast.parse(expression, mode="eval").body)
    require(b == 0, "QASM angle is not a rational multiple of pi")
    return a


def check_qasm(path: Path, data: dict[str, Any]) -> None:
    require(path.exists(), f"matching QASM file not found: {path}")
    operation_count = 0
    measurements: list[tuple[int, int]] = []
    quantum_width = None
    classical_width = None

    def check_operation(actual: dict[str, Any]) -> None:
        nonlocal operation_count
        i = operation_count
        require(i < len(data["gates"]), "QASM contains extra native instructions")
        expected = data["gates"][i]
        require(actual.get("op") == expected.get("op") and actual.get("target") == expected.get("target")
                and actual.get("control") == expected.get("control"), f"QASM/JSON operands differ at gate {i}")
        if actual["op"] == "u3":
            require(all(rational(actual[k], k) == rational(expected[k], k)
                        for k in ("theta", "phi", "lambda")), f"QASM/JSON angle differs at gate {i}")
        operation_count += 1

    with path.open() as source:
        lines = enumerate(source, 1)
        for line_number, raw in lines:
            line = raw.split("//", 1)[0].strip()
            if not line or line.startswith("OPENQASM ") or line.startswith("include "):
                continue
            if match := re.fullmatch(r"qreg\s+q\[(\d+)\];", line):
                require(quantum_width is None, "multiple quantum registers in QASM")
                quantum_width = int(match[1])
                continue
            if match := re.fullmatch(r"creg\s+c\[(\d+)\];", line):
                require(classical_width is None, "multiple classical registers in QASM")
                classical_width = int(match[1])
                continue
            if match := re.fullmatch(r"U\((.*)\)\s+q\[(\d+)\];", line):
                args = match[1].split(",")
                require(len(args) == 3, f"QASM line {line_number}: U needs three exact parameters")
                gate: dict[str, Any] = {"op": "u3", "target": int(match[2])}
                for name, expression in zip(("theta", "phi", "lambda"), args):
                    a = qasm_angle(expression)
                    gate[name] = [a.numerator, a.denominator]
                check_operation(gate)
                continue
            if match := re.fullmatch(r"CX\s+q\[(\d+)\]\s*,\s*q\[(\d+)\];", line):
                check_operation({"op": "cx", "control": int(match[1]), "target": int(match[2])})
                continue
            if match := re.fullmatch(r"measure\s+q\[(\d+)\]\s*->\s*c\[(\d+)\];", line):
                measurements.append((int(match[1]), int(match[2])))
                continue
            raise ValueError(f"QASM line {line_number}: unsupported instruction {line!r}")
    require(quantum_width == data["qubits"], "QASM/JSON quantum register widths differ")
    m = data["precision"]
    require(classical_width == m if m else classical_width is None,
            "QASM/JSON estimator register widths differ")
    require(measurements == [(i, m - 1 - i) for i in range(m)],
            "QASM measurement order does not encode the big-endian estimator integer")
    require(operation_count == len(data["gates"]), "QASM/JSON native gate counts differ")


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
