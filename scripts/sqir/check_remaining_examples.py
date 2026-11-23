"""Independent checks of actual emitted SQIR algorithm and measured-program fixtures.

Only Python's standard library is needed. Angles and native instructions are interpreted
by the independent U3/CNOT simulator; expected vectors/distributions are specified here.
Computational bit q is (index >> q)&1. Fourier integer labels are explicitly big-endian.
"""
import argparse
import cmath
import json
import math
from pathlib import Path
from fractions import Fraction

from scripts.native_simulation import execute, u3


def basis(n, j):
    return [complex(i == j) for i in range(1 << n)]


def reverse(j, n):
    return sum(((j >> q) & 1) << (n - q - 1) for q in range(n))


def program_branches(n, program, state):
    kind = program['kind']
    if kind == 'skip':
        return [state]
    if kind == 'unitary':
        return [execute(n, program['gates'], state)]
    if kind == 'seq':
        return [v for u in program_branches(n, program['first'], state)
                for v in program_branches(n, program['second'], u)]
    assert kind == 'measure'
    q = program['q']
    assert 0 <= q < n
    branches = []
    for bit, name in [(1, 'true'), (0, 'false')]:
        projected = [a if ((i >> q) & 1) == bit else 0j for i, a in enumerate(state)]
        if sum(abs(a)**2 for a in projected) > 1e-24:
            branches += program_branches(n, program[name], projected)
    return branches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures', type=Path)
    fixtures = json.loads(parser.parse_args().fixtures.read_text())
    covered = set()
    comparisons = 0
    maximum_error = 0.0

    def compare(actual, intended):
        nonlocal maximum_error, comparisons
        err = max(abs(a-b) for a,b in zip(actual,intended))
        assert err < 1e-11, (spec, err)
        maximum_error = max(maximum_error, err)
        comparisons += 1

    for fixture in fixtures:
        spec = fixture['spec']
        name, n = spec['name'], spec['width']
        covered.add(name)
        gates = fixture.get('gates')
        if name == 'wiesner':
            d, a, b = spec['data'], spec['alice'], spec['bob']
            expected = []
            for x in range(1 << n):
                v = 1
                for q in range(n):
                    dq, xq = (d>>q)&1, (x>>q)&1
                    if ((a ^ b)>>q)&1:
                        v *= (-1 if dq and xq else 1) / math.sqrt(2)
                    else:
                        v *= int(dq == xq)
                expected.append(v)
            result = execute(n, gates, basis(n, 0))
            compare(result, expected)
            assert abs(abs(result[d])**2 - 2**(-(a ^ b).bit_count())) < 1e-12
        elif name == 'superdense':
            compare(execute(n, gates, basis(n, 0)), basis(n, spec['b1'] + 2*spec['b2']))
        elif name == 'simon':
            state = execute(n, gates, basis(n, 0))
            k = n//2
            probabilities = [sum(abs(state[y + (z<<k)])**2 for z in range(1<<k))
                             for y in range(1<<k)]
            expected = [1/(1<<k)]*(1<<k) if spec['oracle'] == 'identity' else [0.5,0,0,0.5]
            compare(probabilities, expected)
        elif name in ('qft_unreversed', 'qft', 'iqft'):
            for j in range(1<<n):
                expected = []
                for x in range(1<<n):
                    y = x if name == 'qft_unreversed' else reverse(x,n)
                    sign = -1 if name == 'iqft' else 1
                    expected.append(cmath.exp(sign*2j*math.pi*reverse(j,n)*y/(1<<n))/math.sqrt(1<<n))
                compare(execute(n,gates,basis(n,j)),expected)
        elif name == 'dj':
            m, oracle = n-1,spec['oracle']
            expected = [0j]*(1<<n)
            for x in range(1<<m):
                total = 0
                for y in range(1<<m):
                    f = [False,True,bool(y&1),bool((y&1) and (y&2))][oracle]
                    total += (-1)**(int(f)+(x&y).bit_count())
                expected[1+(x<<1)] = total/(1<<m)
            compare(execute(n,gates,basis(n,0)),expected)
        elif name in ('grover','grover_padded'):
            w = n if name == 'grover' else 2
            i = spec['iterations']
            theta = math.asin(1/math.sqrt(1<<w))
            data = [(-1)**i * (math.sin((2*i+1)*theta) if x==(1<<w)-1 else
                              math.cos((2*i+1)*theta)/math.sqrt((1<<w)-1)) for x in range(1<<w)]
            expected = data if name == 'grover' else [v/math.sqrt(2) for v in data]+[-v/math.sqrt(2) for v in data]
            compare(execute(n,gates,basis(n,0)),expected)
        elif name == 'qpe':
            k = spec['precision']
            compare(execute(n,gates,basis(n,1<<k)),basis(n,reverse(spec['phase'],k)+(1<<k)))
            compare(execute(n,gates,basis(n,0)),basis(n,0))
        elif name in ('nine_discrete', 'nine_unitary'):
            block, q = spec['block'], spec['q']
            phase_mask = [72, 8, 64][block]
            bit_mask = [6, 2, 4][q] << (3*block)
            masks = [0, bit_mask, phase_mask, bit_mask | phase_mask]
            if name == 'nine_discrete':
                weights = [int(k == spec['kind']) for k in ('none','x','z','xz')]
            else:
                matrix = u3(*(math.pi*float(Fraction(spec[k])) for k in ('theta','phi','lam')))
                a,b = matrix[0]
                c,d = matrix[1]
                weights = [(a+d)/2,(b+c)/2,(a-d)/2,(c-b)/2]
            for alpha,beta in [(1,0),(0,1),(1,1j),(0.3+0.4j,-0.2+0.7j)]:
                initial = [0j]*512
                initial[0],initial[1] = alpha,beta
                expected = [0j]*512
                for mask,weight in zip(masks,weights):
                    expected[mask] += weight*alpha
                    expected[mask+1] += weight*beta
                compare(execute(n,gates,initial),expected)
        elif name == 'teleport':
            for alpha,beta in [(1,0),(0,1),(1,1j),(0.3+0.4j,-0.2+0.7j)]:
                initial = [0j]*8
                initial[0],initial[1] = alpha,beta
                branches = program_branches(3, fixture['program'], initial)
                assert len(branches) == 4
                expected = [0j]*8
                expected[0],expected[4] = alpha/2,beta/2
                for branch in branches:
                    compare(branch,expected)
                # Sum unnormalized branch outer products, retaining imaginary coherence.
                actual_density = [sum(v[x]*v[y].conjugate() for v in branches)
                                  for x in range(8) for y in range(8)]
                output = [0j]*8
                output[0],output[4] = alpha,beta
                compare(actual_density,[output[x]*output[y].conjugate() for x in range(8) for y in range(8)])
        else:
            raise AssertionError(spec)
    assert {'wiesner','superdense','simon','teleport','qft','iqft','qft_unreversed','nine_discrete','nine_unitary','dj','grover','grover_padded','qpe'} <= covered, covered
    print(f'Passed {len(fixtures)} native/measurement fixtures, {comparisons} comparisons; '
          f'maximum error {maximum_error:.3g}, tolerance 1e-11')


if __name__ == '__main__':
    main()
