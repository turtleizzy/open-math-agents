"""Verify the fixed-center secant restrictions for the nine tangent planes."""
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
import json

from verify import add, cubic, det, mul, scale

CENTER = (55956937, -14232281, -55648340, 2)
SURFACE = (1, 1, 1, -114)
DIAGONAL = tuple(p * e for p, e in zip(CENTER, SURFACE))
INERT_PRIMES = (31, 11, 5, 17, 79, 11, 43, 11, 7)
CONIC_OBSTRUCTIONS = (None, 3, 3, 3, 3, 3, 3, 929, 3)
CONIC_POINT = (159695112033199, 117652239039835, -148673447952077)



def down(f, p):
    """Normalize a descending coefficient list over the prime field."""
    f = [i % p for i in f]
    for i, c in enumerate(f):
        if c:
            return f[i:]
    return []


def remainder(f, g, p):
    f, g = down(f, p), down(g, p)
    while len(f) >= len(g):
        k = f[0] * pow(g[0], -1, p) % p
        f = down([a - k * b for a, b in zip(f, g)] + f[len(g):], p)
    return f


def gcd_degree(f, g, p):
    while g:
        f, g = g, remainder(f, g, p)
    return len(f) - 1


def modular_power(f, n, g, p):
    out = [1]
    while n:
        if n % 2:
            out = remainder(mul(out, f), g, p)
        f = remainder(mul(f, f), g, p)
        n //= 2
    return out


def minus_x(f, p):
    f = [0] * max(0, 2 - len(f)) + f
    f[-2] -= 1
    return down(f, p)


def plane_forms(row):
    h, u, v = (row[k] for k in ('P', 'U', 'V'))
    w = [[a, 6 * b] for a, b in zip(u, v)]
    c = add(*(scale(cubic(y), e) for e, y in zip(SURFACE, w)))
    m = add(*(scale(mul(y, y), e * h0) for e, h0, y in zip(SURFACE, h, w)))
    return [add(scale([z // 3 for z in c], h0), scale(mul(m, y), -1))
            for h0, y in zip(h, w)]


def verify_sextic(row, p):
    q = plane_forms(row)
    a = add(*(scale(y, e * t**2) for e, t, y in zip(SURFACE, CENTER, q)))
    b = add(*(scale(mul(y, y), d) for d, y in zip(DIAGONAL, q)))
    forms = [add(scale(b, c), scale(mul(a, y), -1)) for c, y in zip(CENTER, q)]
    content = gcd(*(c for f in forms for c in f))
    forms = [[c // content for c in f] for f in forms]
    assert add(*(scale(cubic(f), e) for e, f in zip(SURFACE, forms))) == [0] * 19
    f = down(forms[-1], p)
    assert len(f) == 7 and not minus_x(modular_power([1, 0], p**6, f, p), p)
    for n in (2, 3):
        assert gcd_degree(f, minus_x(modular_power([1, 0], p**n, f, p), p), p) == 0
    assert any(gcd_degree(f, down(g, p), p) == 0 for g in forms[:3])


def conic(plane):
    basis = [[plane[3] * int(i == j) if j < 3 else -plane[i]
              for j in range(4)] for i in range(3)]
    matrix = [[sum(d * a * b for d, a, b in zip(DIAGONAL, v, w))
               for v in basis] for w in basis]
    h = gcd(*(x for row in matrix for x in row))
    return basis, [[x // h for x in row] for row in matrix]


def valuation(a, p):
    assert a
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k, a


def verify_anisotropic(matrix, p):
    # Successive symmetric pivots give a rational diagonalization.
    a = matrix[0][0]
    b = det([r[:2] for r in matrix[:2]])
    c = det(matrix)
    entries = [Fraction(a), Fraction(b, a), Fraction(c, b)]
    reduced = []
    for f in entries:
        j, u = valuation(f.numerator, p)
        k, v = valuation(f.denominator, p)
        reduced.append(((j - k) % 2, u * pow(v, -1, p) % p))
    # Multiplication by p followed by square rescalings interchanges parities.
    flip = sum(j for j, _ in reduced) == 2
    units = [u for j, u in reduced if (j + flip) % 2 == 0]
    assert len(units) == 2
    assert pow(-units[0] * pow(units[1], -1, p) % p, (p - 1) // 2, p) == p - 1


def conic_parameter(basis, matrix):
    z = CONIC_POINT
    assert sum(matrix[i][j] * z[i] * z[j] for i, j in product(range(3), repeat=2)) == 0
    v = [[0, 0], [1, 0], [0, 1]]
    vv = add(*(scale(mul(x, y), c) for x, row in zip(v, matrix) for y, c in zip(v, row)))
    vz = add(*(scale(t, sum(z[i] * matrix[i][j] for i in range(3)))
               for j, t in enumerate(v)))
    t = [add(scale(vv, d), scale(mul(vz, w), -2)) for d, w in zip(z, v)]
    y = [add(*(scale(f, basis[j][k]) for j, f in enumerate(t))) for k in range(4)]
    g = gcd(*(c for f in y for c in f))
    y = [[c // g for c in f] for f in y]
    assert add(*(scale(mul(y0, y0), d) for y0, d in zip(y, DIAGONAL))) == [0] * 5
    return y


def verify_octic(basis, matrix):
    y = conic_parameter(basis, matrix)
    a = add(*(scale(y0, d * c) for y0, c, d in zip(y, CENTER, DIAGONAL)))
    c = add(*(scale(cubic(y0), e) for y0, e in zip(y, SURFACE)))
    f = down(scale(mul(a, c), -3), 13)
    assert f == [10, 7, 10, 8, 0, 11, 10, 7, 5]
    assert gcd_degree(f, down([x * (8 - i) for i, x in enumerate(f[:-1])], 13), 13) == 0


def audit():
    rows = json.loads(Path(__file__).with_name('certified.json').read_text())['families']
    for row, p, obstruction in zip(rows, INERT_PRIMES, CONIC_OBSTRUCTIONS, strict=True):
        verify_sextic(row, p)
        plane = [e * o**2 for e, o in zip(SURFACE, row['P'])]
        assert sum(l * c for l, c in zip(plane, CENTER))
        basis, matrix = conic(plane)
        if obstruction:
            verify_anisotropic(matrix, obstruction)
        else:
            verify_octic(basis, matrix)
    print('Verified nine irreducible sextic denominators with no common projective coordinate root.')
    print('Verified eight local conic obstructions and one squarefree degree-eight double cover.')


if __name__ == '__main__':
    audit()
