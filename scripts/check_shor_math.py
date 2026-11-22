"""Independent exact-arithmetic checks of actual exported Shor math implementations.

The reference computes convergents by the forward numerator/denominator recurrence,
independently of Lean's nested reciprocal definition. All checks use integers/Fraction.
"""
import argparse
from fractions import Fraction
import json
from math import gcd
from pathlib import Path


def convergent_denominators(y, q, count):
    p0, p1, d0, d1 = 0, 1, 1, 0
    a, b = y, q
    result = []
    last = Fraction(0)
    for _ in range(count):
        if b:
            digit, rem = divmod(a, b)
            p0, p1 = p1, digit*p1+p0
            d0, d1 = d1, digit*d1+d0
            a, b = b, rem
            last = Fraction(p1, d1)
        result.append(last.denominator)
    return result


def true_order(a, n):
    if gcd(a, n) != 1:
        return None
    return next(r for r in range(1, n+1) if pow(a, r, n) == 1)


def source_factor(a, n, r):
    # Small reference exponentiation deliberately differs from modular optimized execution.
    for x in (a**(r//2)-1, a**(r//2)+1):
        d = gcd(x, n)
        if 1 < d < n:
            return d
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures', type=Path)
    fixtures = json.loads(parser.parse_args().fixtures.read_text())
    exact_orders = proper_factors = noncoprime_phases = ties = 0
    for row in fixtures:
        a, n, m = row['base'], row['modulus'], row['precision']
        r, j = row['phaseDenominator'], row['phaseNumerator']
        q = 1 << m
        x = Fraction(j*q, r)
        sample = (x + Fraction(1, 2)).numerator // (x + Fraction(1, 2)).denominator
        assert row['sample'] == sample
        assert 0 <= sample < q
        assert row['registerValue'] == sample
        assert Fraction(-1, 2*q) <= Fraction(j, r)-Fraction(sample, q) < Fraction(1, 2*q)
        ties += x.denominator == 2
        expected = convergent_denominators(sample, q, 2*m+2)
        assert row['denominators'] == expected, row
        accepted = [d for d in expected if d > 0 and pow(a, d, n) == 1]
        recovered = min(accepted) if accepted else None
        assert row['recovered'] == recovered, row
        # A finite regression, not a replacement for a general list-ordering theorem.
        assert recovered == (accepted[0] if accepted else None)
        factor = source_factor(a, n, recovered) if recovered is not None else None
        assert row['factor'] == factor, row
        if factor is not None:
            assert 1 < factor < n and n % factor == 0
            proper_factors += 1
        if r*r < q:
            assert r//gcd(j, r) in expected, row
            if r == true_order(a, n):
                if gcd(j, r) == 1:
                    assert recovered == r
                    exact_orders += 1
                else:
                    noncoprime_phases += 1
    assert len(fixtures) > 1000
    assert exact_orders and proper_factors and noncoprime_phases
    # Power-of-two grids with r <= Q have no exact half-integer grid points.
    # Generic non-dyadic tie behavior is covered separately by kernel regressions.
    assert ties == 0
    print(f'Passed {len(fixtures)} exact fixtures: {exact_orders} guaranteed order recoveries, '
          f'{proper_factors} proper factor outputs, {noncoprime_phases} noncoprime phases, {ties} ties')


if __name__ == '__main__':
    main()
