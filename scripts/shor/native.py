"""Sparse native-gate simulation and exact-angle decoding for Shor tools."""

from __future__ import annotations

import cmath
from fractions import Fraction
from functools import lru_cache
import math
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
