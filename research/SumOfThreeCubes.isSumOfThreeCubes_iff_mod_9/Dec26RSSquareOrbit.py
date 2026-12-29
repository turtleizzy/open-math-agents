"""Finite local checks for Dec26RSSquareOrbit.md. Python standard library."""

from fractions import Fraction
from math import gcd, isqrt


def seed(n, k, u, v):
    c = 3 if n % 3 == 0 else 1
    m = n * u**2 * v**2
    x = Fraction(c * k * u**4 - (k**2 - 3) * m, 3)
    y = Fraction(n**2 * (k**3 - 6*k - 6) * v**4, 3*c) - Fraction((k**2 - 3) * m, 3)
    z = m - x - y
    d = u * v * (m + k * (x + y))
    assert x**3 + y**3 + z**3 == n * d**2
    return x, y, z, d


def rotation(n, point, h, s, t):
    x, y, z, d = point
    pair = x + y
    delta = x - y
    m = n * h**2
    a = (m - z) / pair
    b = (d / h - z) / pair
    aa = (4*a**3 - 1) / 3
    bb = 2*m*((b-a)**2 - 3*a**2) / 3
    g = s**2 - aa*t**2
    k = 4*s*t*(s**2 + aa*t**2)
    shift = 8*s**2*t**2*(aa*pair + bb) + k*delta
    new_sum = g**2 * pair + shift
    new_diff = (g**2 + 8*aa*s**2*t**2) * delta + k*(aa*pair + bb)
    xx = (new_sum + new_diff) / 2
    yy = (new_sum - new_diff) / 2
    zz = m * g**2 - a * new_sum
    dd = g * (g**2 * d + h*(b-a)*shift)
    assert xx**3 + yy**3 + zz**3 == n * dd**2
    return xx, yy, zz, dd


def residue(x, modulus):
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


def three_checks():
    for n in range(1, 28):
        if n % 3 == 0 or n % 9 in (4, 5):
            continue
        k, v = {1: (0, 1), 2: (2, 1), 7: (1, -1), 8: (0, -1)}[n % 9]
        x, y, z, d = seed(n, k, 1, v)
        assert all(t.denominator == 1 for t in (x, y, z, d))
        assert d % 9 == 1
    rows = {}
    for m in (1, 2, 4, 5, 7, 8):
        n = 3 * m
        point = seed(n, 2 if m % 3 == 1 else 1, 1, 1)
        x, y, z, d = point
        assert (x + y) % 3 != 0
        row = [int(d % 9)]
        for j in (1, 2):
            pp = rotation(n, point, Fraction(j, 3), 1, 9)
            assert all(t.denominator % 3 != 0 for t in pp)
            row.append(residue(pp[-1], 9))
        assert 1 in row
        rows[m] = row
    print("At three, multiplier residues", rows)


def unit_checks():
    cases = 0
    for p in range(5, 211):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        exp = (p - 1) // gcd(6, p - 1)
        for c in (1, 3):
            for n in range(1, p):
                def works(k, v):
                    w = n * v**2 % p
                    f = c**2 * k**2 + c*(3-2*k**3+6*k)*w + k*(k**3-6*k-6)*w**2
                    d = f * v * pow(3*c, -1, p) % p
                    return pow(d, exp, p) == 1

                assert any(works(k, v) for v in range(1, p)
                           for k in range(p)), (p, c, n)
                cases += 1
    print("Small prime unit checks", cases)


if __name__ == "__main__":
    three_checks()
    unit_checks()
