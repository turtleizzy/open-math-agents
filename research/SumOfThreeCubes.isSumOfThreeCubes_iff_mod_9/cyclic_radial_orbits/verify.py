"""Check each retained normal with exact rational matrices and finite local tests."""
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path

from sympy import factorint


def extended_gcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = extended_gcd(b, a % b)
    return g, y, x - a // b * y


def dot(v, w):
    return sum(x * y for x, y in zip(v, w))


def basis(a, b, c):
    g, r, s = extended_gcd(a, b)
    assert gcd(g, c) == 1
    v, w = (b // g, -a // g, 0), (-r * c, -s * c, g)
    while True:
        if dot(w, w) < dot(v, v):
            v, w = w, v
        nearest = (2 * dot(v, w) + dot(v, v)) // (2 * dot(v, v))
        if nearest == 0:
            return v, w
        w = tuple(x - nearest * y for x, y in zip(w, v))


def cubic(v, w):
    return tuple(mult * sum(x**(3-i) * y**i for x, y in zip(v, w))
                 for i, mult in enumerate((1, 3, 3, 1)))


def value(f, x, y):
    a, b, c, d = f
    return ((a*x+b*y)*x+c*y*y)*x+d*y**3


def valuation(z, q):
    assert z != 0
    k = 0
    while z % q == 0:
        z //= q
        k += 1
    return k


def orbit_exclusion(f, root, expected_index):
    a, b, c, d = f
    P, Q, H = b*b-3*a*c, b*c-9*a*d, c*c-3*b*d
    disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    assert disc == root**2
    rot = [Fraction(z, 2*root) for z in (-root-Q, -2*H, 2*P, Q-root)]
    index = lcm(*(z.denominator for z in rot))
    assert index == expected_index
    matrix = [int(index*z) for z in rot]
    for q, e in factorint(index).items():
        m = q**e
        row = matrix[:2] if any(r % q for r in matrix[:2]) else matrix[2:]
        a, b, c, d = f
        r, s = row
        if s % q == 0:
            r, s = s, r
            a, b, c, d = d, c, b, a
        slope = -r*pow(s, -1, m) % m
        coefficients = (value((a,b,c,d), 1, slope), m*(b+2*c*slope+3*d*slope**2),
                        m*m*(c+3*d*slope), m**3*d)
        k = valuation(gcd(*coefficients), q)
        assert k >= 2*e + int(q == 3)
        difference = k-valuation(114, q)
        if k < 3*e and (difference < 0 or difference % 3):
            return q, e, k
    return None


def passes_at_prime(f, q):
    exponent = 6 if q == 2 else 4 if q == 3 else 3 if q < 40 else 1
    modulus = q**exponent
    if modulus > 80000:
        return True  # Skip this modulus; no conclusion at this prime.
    targets = {114*z**3 % modulus for z in range(modulus)}
    return (any(value(f, x, 1) % modulus in targets for x in range(modulus)) or
            any(value(f, 1, y) % modulus in targets for y in range(0, modulus, q)))


def main():
    rows = Path(__file__).with_name('normals_130000.txt').read_text().splitlines()
    assert len(rows) == len(set(rows)) == 67
    orbit_pass = []
    ordinary_pass = []
    for row in rows:
        a, b, c, d = map(int, row.split())
        assert 0 < a < b < c <= 130000 and gcd(a,b,c) == 1
        assert d > 0 and d*d == 3*(4*a**3*b**3-(c**3-a**3-b**3)**2)
        f = cubic(*basis(a, b, c))
        bad_orbit = orbit_exclusion(f, 3*d, d//gcd(d, 3*a*b*c))
        bad_local = next((q for q in sorted(factorint(114*d)) if not passes_at_prime(f, q)), None)
        assert bad_orbit or bad_local
        if not bad_local:
            ordinary_pass.append(((a,b,c), bad_orbit))
        if not bad_orbit:
            orbit_pass.append(((a,b,c), bad_local))
    print('After ordinary local tests:', ordinary_pass)
    print('After orbit lattice tests:', orbit_pass)
    assert len(ordinary_pass) == 3 and len(orbit_pass) == 5


if __name__ == '__main__':
    main()
