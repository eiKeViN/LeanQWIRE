"""Exact Shor QASM/JSON instruction and measurement-map validation."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import re
from typing import Any

from .native import rational, require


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
