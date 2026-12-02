"""Construct cube-ratio rational triples integral at a specified finite set of primes."""

import re
import sys
from ast import literal_eval
from fractions import Fraction
from functools import reduce
from math import gcd, prod
from pathlib import Path

from sympy import Poly, integer_nthroot, isprime, primerange, symbols

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled to check the certificates.")


def primitive(point):
    content = gcd(*point)
    if not content:
        raise ValueError("zero projective point")
    if point[3] < 0:
        content = -content
    return tuple(u // content for u in point)


def factors(x, y, z):
    u, v, w = y + z, x + z, x + y
    A, B = u - v, w - v
    H = A * A - A * B + B * B
    P, Q = v * H + A * B * B, v * H + A * A * B
    return H, P, Q


def triple(point):
    x, y, z, d = point
    H, P, Q = factors(x, y, z)
    scale = H * P * Q
    total = x + y + z
    k = (x + y) * (y + z) * (x + z)
    return (
        total * scale - P**3,
        total * scale - Q**3,
        total * scale - k * H**3,
        d * scale,
    )


def tangent(point, b, c):
    x, y, z, _ = point
    V = (-z * z * c - y * y * b, x * x * b, x * x * c)
    C = sum(v**3 for v in V)
    B = 3 * sum(q * v * v for q, v in zip(point, V))
    return tuple(C * q - B * v for q, v in zip(point, (*V, 0)))


def richmond(n, s, t):
    k = 3 * n * t**3
    h = s**6 - k * s**3 + k * k
    return (
        (s**3 + k) * h,
        3 * k * s**6 - s**9 - k**3,
        3 * k * s**3 * (s**3 - k),
        3 * t * s * s * h,
    )


def chord(n, p, q):
    def polar(a, b):
        return sum(i * i * j for i, j in zip(a[:3], b[:3])) - n * a[3] ** 2 * b[3]

    a, b = polar(q, p), polar(p, q)
    return tuple(a * i - b * j for i, j in zip(p, q))


def power_order(z, p):
    assert z
    e = 0
    while z % p == 0:
        z //= p
        e += 1
    return e


def seed_tables():
    source = (Path(__file__).parent / "SeedCoefficients.lean").read_text()
    return {
        j: literal_eval(
            re.search(rf"def family{j}\b.*?\n  !(\[.*?\]\])\n", source, re.DOTALL)[1]
        )
        for j in [3, 6, 12]
    }


def evaluate(coeffs, z):
    return reduce(lambda acc, e: acc * z + e, coeffs, 0)


def seed_selection(n):
    for s in sorted(range(-13, 14), key=abs):
        for j, mod in [(3, 243), (6, 81), (12, 81)]:
            if s % 3 and (n * s**3 - j) % mod == 0:
                return j, s
    raise AssertionError("3-adic seed missing")


def good(q, p, b, c):
    h = (1 - q + q * q) % p
    point = ((1 + q) * h, 3 * q - 1 - q**3, 3 * q * (1 - q), h)
    T = tangent(tuple(i % p for i in point), b, c)
    return triple(tuple(i % p for i in T))[3] % p != 0


def local_choice(n, p):
    k = 3 * n
    for b, c in [(0, 1), (1, 0), (1, 2), (1, 1)]:
        for s in range(1, min(p, 568)):
            if good(k * pow(s, -3, p) % p, p, b, c):
                return s, b, c
    raise AssertionError("local tangent missing")


def combine(congruences):
    result, mod = 0, 1
    for r, m in congruences:
        result += mod * ((r - result) * pow(mod, -1, m) % m)
        mod *= m
    return result, mod


def construct(n, primes):
    if n % 9 not in (3, 6):
        raise ValueError(
            "The construction takes a target congruent to 3 or 6 modulo 9."
        )
    if not all(isprime(p) for p in primes):
        raise ValueError("The denominator constraints must be primes.")
    c, is_cube = integer_nthroot(abs(n) // 3, 3)
    if is_cube:
        c = int(c) * (1 if n > 0 else -1)
        return (c, c, c, 1), Fraction(1)
    away = sorted({2, *primes} - {3})
    locals_ = [(p, *local_choice(n, p)) for p in away]
    s, b, c = (combine([(row[i], row[0]) for row in locals_])[0] for i in [1, 2, 3])
    if not c:
        c = prod(away)
    j, z = seed_selection(n)
    rows = seed_tables()[j]

    def seed(t):
        P = [evaluate(row, n * (z * t) ** 3) for row in rows]
        P[3] *= z * t
        return tuple(P)

    def path(t):
        return chord(n, seed(t), tangent(richmond(n, s, 1 - t), b, c))

    zero, one = (triple(path(t)) for t in (0, 1))
    assert primitive(one)[3] % 3 and all(primitive(zero)[3] % p for p in away)
    residues = [(0, p ** (1 + power_order(zero[3], p))) for p in away]
    residues.append((1, 3 ** (1 + power_order(one[3], 3))))
    # Test small specializations before using the explicit CRT precision bound.
    # Reducing the two inputs individually is valid for these projective evaluations.
    required = 3 * prod(away)

    def attempt(t):
        first = seed(t)
        second = richmond(n, s, 1 - t)
        if not any(first) or not any(second):
            return None
        second = tangent(primitive(second), b, c)
        if not any(second):
            return None
        raw = chord(n, primitive(first), primitive(second))
        if not any(raw):
            return None
        point = primitive(raw)
        raw = triple(point)
        if not raw[3]:
            return None
        out = primitive(raw)
        if gcd(out[3], required) != 1:
            return None
        return point, out

    found = None
    modulus = required // 3
    for exponent in range(1, 17):
        t, _ = combine([(0, modulus), (1, 3**exponent)])
        found = attempt(t)
        if found:
            break
    if not found:
        t, _ = combine(residues)
        found = attempt(t)
    assert found is not None
    point, out = found
    x, y, z, d = out
    _, P, Q = factors(*point[:3])
    ratio = Fraction(P, Q)
    assert d > 0 and all(d % p for p in {*away, 3})
    assert x**3 + y**3 + z**3 == n * d**3
    assert x + z and Fraction(y + z, x + z) == ratio**3
    return out, ratio


def verify():
    # The default tangent constructor has at most 188 bad values of q.
    q = symbols("q")
    h = 1 - q + q * q
    nonlinear = tangent(((1 + q) * h, 3 * q - 1 - q**3, 3 * q * (1 - q), h), 0, 1)
    # Use degrees of the factors separately to avoid expanding the composite map.
    x, y, z, D = (Poly(i, q) for i in nonlinear)
    H, P, Q = factors(x, y, z)
    assert sum(F.degree() for F in (H, P, Q, D)) <= 188
    assert abs((H * P * Q * D).eval(0)) == 3
    # An integer polynomial f(s)=s^(3*deg F) F(k/s³) has at most 564 roots.
    # For p>565, at least one integer s in 1..565 works. For smaller primes,
    # test one representative of every coset of nonzero cubes, including 0.
    for p in primerange(2, 566):
        if p == 3:
            continue
        cubes = {s**3 % p for s in range(1, p)}
        remaining = set(range(p))
        while remaining:
            q0 = min(remaining)
            coset = {q0 * a % p for a in cubes}
            remaining -= coset
            assert any(
                good(q, p, b, c)
                for q in coset
                for b, c in [(0, 1), (1, 0), (1, 2), (1, 1)]
            )
    # The three seed paths in FiniteDenominators.lean are already kernel-checked.
    # Here we additionally check the pairwise congruence used by the tripling map.
    tables = seed_tables()
    for j, mod, scale in [
        (3, 243, 22876792454961),
        (6, 81, 68630377364883),
        (12, 81, 847288609443),
    ]:
        X, Y, Z, D = (Poly.from_list(row, q) for row in tables[j])
        assert X**3 + Y**3 + Z**3 == Poly(q, q) * D**3
        assert X.eval(0) == -Y.eval(0) != 0 and Z.eval(0) == 0
        residues = []
        for coord in (X, Y, Z, D):
            poly = coord.shift(j).transform(Poly(mod * q, q), Poly(1, q))
            assert all(int(v) % scale == 0 for v in poly.all_coeffs())
            assert all(int(v) // scale % 9 == 0 for v in poly.all_coeffs()[:-1])
            residues.append(int(poly.eval(0)) // scale % 9)
        x, y, z, d = residues
        assert x == y and x % 3 == z % 3 != 0 and d % 3 != 0
    for n in range(243):
        if n % 9 in (3, 6):
            seed_selection(n)
    print(
        "Checked the degree bound, constant term, finite-prime cases, seed congruences, and seed residue cover."
    )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        verify()
    else:
        target = int(sys.argv[1])
        primes = list(map(int, sys.argv[2:]))
        pt, r = construct(target, primes)
        if sys.get_int_max_str_digits():
            sys.set_int_max_str_digits(0)
        for name, v in zip(
            ["x numerator", "y numerator", "z numerator", "common denominator"], pt
        ):
            print(name, v)
        print("cube root of pair-sum ratio", r)
