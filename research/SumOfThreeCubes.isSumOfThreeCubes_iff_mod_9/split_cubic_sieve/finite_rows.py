"""Regenerate the listed necessary reductions for split cubic third coordinates."""
import argparse
import json
from pathlib import Path

import numpy as np
import sympy as sy

PRIMES = (7, 13, 31, 37, 43, 67, 73, 79, 97, 103, 109, 127, 139)
N = 114
HERE = Path(__file__).resolve().parent
T = sy.Symbol('T')


def power(arr, exp, prime):
    result = np.array([1], dtype=np.int64)
    while exp:
        if exp % 2:
            result = np.convolve(result, arr) % prime
        exp //= 2
        if exp:
            arr = np.convolve(arr, arr) % prime
    return result


def singular(matrix, p):
    a = matrix.tolist()
    for i in range(5):
        pivot = next((k for k in range(i, 5) if a[k][i] % p), None)
        if pivot is None:
            return True
        a[i], a[pivot] = a[pivot], a[i]
        inv = pow(a[i][i] % p, -1, p)
        for k in range(i + 1, 5):
            multiple = a[k][i] * inv % p
            for j in range(i + 1, 5):
                a[k][j] = (a[k][j] - multiple * a[i][j]) % p
    return False


def power_mod(value, exp, poly, p):
    result = sy.Poly(1, T, modulus=p)
    while exp:
        if exp % 2:
            result = result * value % poly
        exp //= 2
        if exp:
            value = value * value % poly
    return result


def compute(p, specific=None):
    assert p % 3 == 1 and pow(N, (p - 1) // 3, p) != 1
    trace = p - 2 - sum((x**3 + y**3 - 1) % p == 0
                        for x in range(p) for y in range(p))
    primitive = int(sy.primitive_root(p))
    zeta = pow(primitive, (p - 1) // 3, p)
    orbit = [1, zeta, zeta**2 % p]
    mixed = sorted({min(a * z % p for z in orbit) for a in range(1, p)})
    monomial = [1, primitive, primitive**2 % p]
    rows = []
    indices = np.array([[(i + 1)*p - j - 1 for j in range(5)]
                        for i in range(5)])
    trace_matrix = trace * np.eye(5, dtype=np.int64)
    sets = [(1, mixed), (0, monomial)] if specific is None else [(1, [specific])]
    for b, leading in sets:
        for a in leading:
            for c in range(p):
                h = np.array([c, b, 0, a], dtype=np.int64)
                f = -power(h, 3, p)
                f[0] += N
                block = power(f, 2 * (p - 1) // 3, p)[indices]
                if not singular(trace_matrix - block, p):
                    continue
                factors = sy.Poly((a*T**3+b*T+c)**3-N, T, modulus=p).factor_list()[1]
                if len(factors) != 3 or any(f.degree() != 3 or m != 1 for f, m in factors):
                    continue
                polys = [f for f, m in factors]
                if not all(power_mod(polys[(i+1)%3], (p**3-1)//3, polys[i], p) ==
                           power_mod(polys[(i+2)%3], (p**3-1)//3, polys[i], p)
                           for i in range(3)):
                    continue
                if b and specific is None:
                    rows.extend((a*z % p, 1, c*z % p) for z in orbit)
                else:
                    rows.append((a, b, c))
    return sorted(set(rows))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('primes', nargs='*', type=int)
    parser.add_argument('--leading', nargs=2, type=int, metavar=('NUMERATOR', 'DENOMINATOR'))
    args = parser.parse_args()
    expected = json.loads((HERE/'rows.json').read_text())
    for prime in args.primes or PRIMES:
        if args.leading is not None:
            a, b = args.leading
            assert a % prime and b % prime
            coefficient = a * pow(b, -1, prime) % prime
            print(prime, coefficient, compute(prime, coefficient), flush=True)
            continue
        result = compute(prime)
        assert [list(row) for row in result] == expected[str(prime)]
        print(prime, len(result), flush=True)
