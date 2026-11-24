"""Independent checks of actual OQIMP compiler outputs.

Native fixtures are actual checked U3/CNOT lists. Full complex vectors include
all scratch bits, nonzero scalar phase and a coherent spectator. Full 32-bit
ChaCha fixtures use the actual classical compiler AST's Boolean evaluation;
this is deliberately not a claim of 512-qubit amplitude simulation.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

from scripts.shor.native import natural, require
from scripts.vqo.check_fixtures import compare, product_state, put_word, word
from scripts.vqo.check_rz_fixtures import place, simulate


def rol(value: int, amount: int, width: int) -> int:
    amount %= width
    mask = (1 << width) - 1
    return ((value << amount) | (value >> ((width - amount) % width))) & mask


def quarter(a: int, b: int, c: int, d: int, width: int) -> tuple[int, int, int, int]:
    mask = (1 << width) - 1
    a = (a + b) & mask
    d = rol(d ^ a, 16, width)
    c = (c + d) & mask
    b = rol(b ^ c, 12, width)
    a = (a + b) & mask
    d = rol(d ^ a, 8, width)
    c = (c + d) & mask
    b = rol(b ^ c, 7, width)
    return a, b, c, d


def chacha(values: list[int], double_rounds: int) -> list[int]:
    values = values.copy()
    for _ in range(double_rounds):
        for a, b, c, d in [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                           (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]:
            values[a], values[b], values[c], values[d] = quarter(values[a], values[b], values[c], values[d], 32)
    return values


def arithmetic(case: dict[str, Any], basis: int) -> int:
    kind = case["kind"]
    target = case.get("target", [])
    value = word(basis, target)
    if kind == "identity":
        return basis
    if kind == "add":
        value += word(basis, case["addend"])
    elif kind == "subtract":
        value -= word(basis, case["addend"])
    elif kind == "xor":
        value ^= word(basis, case["addend"])
    elif kind == "constant-add":
        value += case["constant"]
    elif kind == "xor-plus-one-bit":
        value ^= word(basis, case["source"]) ^ 1
    elif kind == "program-increment-copy":
        new = (word(basis, case["source"]) + 1) % (1 << len(case["source"]))
        basis = put_word(basis, case["source"], new)
        value ^= new
    elif kind == "source-multiply-wrong-target":
        wrong = word(basis, case["left"]) + word(basis, case["right"]) * value
        return put_word(basis, case["left"], wrong)
    elif kind == "quotient-oracle":
        value ^= word(basis, case["source"]) // case["modulus"]
    elif kind == "source-quotient-zero-over-three":
        value ^= 2
    elif kind == "quarter-round":
        regs = [case[name] for name in "abcd"]
        result = quarter(*(word(basis, reg) for reg in regs), case["wordWidth"])
        for reg, value in zip(regs, result):
            basis = put_word(basis, reg, value)
        return basis
    else:
        raise ValueError(f"unknown OQIMP reference operation: {kind}")
    return put_word(basis, target, value)


def sample(case: dict[str, Any], basis: int) -> tuple[dict[int, complex], dict[int, complex]]:
    n = case["qubits"]
    values = [{"mode": "nor", "bit": bool((basis >> i) & 1), "phase": 2 * i + 1} for i in range(n)]
    for q in case["phiSpectators"]:
        values[q] = {"mode": "phi", "phase": 2 * q + 1, "relative": 1 << (case["phaseBits"] - 1)}
    logical = product_state(values, list(range(n)), case["phaseBits"])
    expected: dict[int, complex] = {}
    for b, amp in logical.items():
        result = arithmetic(case, b)
        expected[result] = expected.get(result, 0j) + amp
    return place(logical, case["inputLayout"]), place(expected, case["outputLayout"])


def check_native(case: dict[str, Any], tolerance: float) -> tuple[int, float]:
    n = natural(case["qubits"], "qubits")
    require(n <= 16, "native fixture exceeds explicit small-state scope")
    require(case["origin"] == "actual-oqimp-compiler", "fixture omitted its compiler origin")
    require(case["typed"] and case["gateCount"] == len(case["gates"]), "untyped or miscounted fixture")
    require(bool(case["phiSpectators"]), "fixture lacks coherent spectator")
    require(bool(case["inputs"]), "fixture lacks samples")
    error = 0.0
    for i, basis in enumerate(case["inputs"]):
        require(type(basis) is int and 0 <= basis < 1 << n, "invalid basis sample")
        initial, expected = sample(case, basis)
        actual = simulate(case, initial, tolerance)
        error = max(error, compare(actual, expected, tolerance, f"{case['name']} sample {i}"))
    return len(case["inputs"]), error


def integer_cuberoot(value: int) -> int:
    low, high = 0, 1 << ((value.bit_length() + 2) // 3)
    while low + 1 < high:
        mid = (low + high) // 2
        if mid**3 <= value:
            low = mid
        else:
            high = mid
    return low


def check_constants(data: dict[str, Any]) -> int:
    primes: list[int] = []
    n = 2
    while len(primes) < 64:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    mask = (1 << 32) - 1
    # Exact integer roots avoid floating rounding at the constant boundary.
    expected_k = [integer_cuberoot(p << 96) & mask for p in primes]
    expected_iv = [math.isqrt(p << 128) & mask for p in primes[8:16]]
    require(data["sha256K"] == expected_k, "source SHA round constant list differs from exact prime roots")
    require(data["sha256Initial"] == expected_iv, "source SHA-224 initial list differs from exact prime roots")
    return 72


def check_boolean(cases: list[dict[str, Any]]) -> int:
    require(len(cases) == 2, "missing double-round/full20-round Boolean fixtures")
    for case in cases:
        require(case["kind"] == "classical-ast-boolean" and case["width"] == 32, "wrong full-word scope")
        require(case["scratchClean"], "full-word classical circuit retained dirty scratch")
        require(case["output"] == chacha(case["input"], case["doubleRounds"]), "actual classical AST differs from independent ChaCha")
    # RFC 8439 §§2.1.1 and 2.3.2: the core stops before feed-forward.
    require(quarter(0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567, 32) ==
            (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb), "quarter reference fails RFC vector")
    rfc_initial = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
                   0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
                   0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c,
                   0x00000001, 0x09000000, 0x4a000000, 0x00000000]
    rfc_after = [0x837778ab, 0xe238d763, 0xa67ae21e, 0x5950bb2f,
                 0xc4f2d0c7, 0xfc62bb2f, 0x8fa018fc, 0x3f5ec7b7,
                 0x335271c2, 0xf29489f3, 0xeabda8fc, 0x82e46ebd,
                 0xd19c12b4, 0xb04e16de, 0x9e83d0cb, 0x4e3c50a2]
    full = next(c for c in cases if c["doubleRounds"] == 10)
    require(full["input"] == rfc_initial and full["output"] == rfc_after, "actual full32 classical AST fails RFC vector")
    return len(cases)


def fault_checks(cases: list[dict[str, Any]], tolerance: float) -> int:
    case = next(c for c in cases if c["kind"] == "add")
    initial, expected = sample(case, case["inputs"][0])
    actual = simulate(case, initial, tolerance)
    spectator = case["outputLayout"][case["phiSpectators"][0]]
    faults = [{basis: 1j * amp for basis, amp in actual.items()},
              {basis: (-amp if (basis >> spectator) & 1 else amp) for basis, amp in actual.items()},
              {basis ^ (1 << case["outputLayout"][case["target"][0]]): amp for basis, amp in actual.items()}]
    caught = 0
    for faulty in faults:
        try:
            compare(faulty, expected, tolerance, "injected error")
        except ValueError:
            caught += 1
    require(caught == len(faults), "checker missed phase, spectator or arithmetic fault")
    return caught


def check(path: Path, tolerance: float = 1e-8) -> dict[str, Any]:
    require(math.isfinite(tolerance) and 0 < tolerance <= 1e-6, "invalid tolerance")
    data = json.loads(path.read_text())
    require(data.get("format") == "leanqwire-vqo-oqimp-native-v1", "unsupported OQIMP fixture format")
    cases, rejections = data["cases"], data["rejections"]
    require(bool(cases) and bool(rejections), "missing fixtures/rejections")
    names = [c["name"] for c in cases + rejections + data["booleanCases"]]
    require(len(names) == len(set(names)), "duplicate fixture name")
    for rejection in rejections:
        require(rejection["rejected"], f"invalid source accepted: {rejection['name']}")
        require(rejection["stage"] in ("source", "bounds", "mode", "guard"), "unknown rejection boundary")
    partial = data["partialCases"]
    for case in partial:
        op = case["op"].rsplit(".", 1)[-1]
        a, b = case["left"], case["right"]
        expected = {"nadd": a+b, "nsub": max(0, a-b), "ndiv": a//b, "nmod": a%b}[op]
        require(case["circuitAbsent"] and case["value"] == expected % (1 << case["width"]),
                "classical partial evaluation differs from independent integer arithmetic")
    require(len(partial) == 4, "missing classical partial arithmetic cases")
    counterexamples = [case for case in cases if case.get("counterexample")]
    require(len(counterexamples) == 3, "missing literal source arithmetic counterexamples")
    for case in counterexamples:
        def intended(basis: int) -> int:
            if case["kind"] == "source-multiply-wrong-target":
                return put_word(basis, case["target"], word(basis, case["target"]) +
                                word(basis, case["left"]) * word(basis, case["right"]))
            return basis  # Zero dividend has quotient zero for divisor three.
        require(any(arithmetic(case, b) != intended(b) for b in case["inputs"]),
                "exported source counterexample does not witness its intended arithmetic failure")
    count, error = 0, 0.0
    for case in cases:
        n, current = check_native(case, tolerance)
        count += n
        error = max(error, current)
    return {"nativeCases": len(cases), "nativeInputs": count, "maximumL2Error": error,
            "boolean32Cases": check_boolean(data["booleanCases"]), "constants": check_constants(data),
            "partialCases": len(partial), "sourceCounterexamples": len(counterexamples),
            "rejections": len(rejections), "faultsDetected": fault_checks(cases, tolerance), "tolerance": tolerance}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("--tolerance", type=float, default=1e-8)
    args = parser.parse_args()
    print(json.dumps(check(args.fixtures, args.tolerance)))


if __name__ == "__main__":
    main()
