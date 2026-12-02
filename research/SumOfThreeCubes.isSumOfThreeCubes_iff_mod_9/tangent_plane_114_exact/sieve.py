"""Exhaust the divisor filters using direct primitive-modulus checks and lattice certificates.
Each necessary congruence is invariant under simultaneous scaling by a unit.
"""

import math, itertools, json
from sympy import Matrix, isprime
from pathlib import Path

data = json.loads(Path(__file__).with_name("data.json").read_text())
rows = [
    (12979356273280078000, -7807883059677849750),
    (15763160154060336250, 16855537386376077500),
]


def cubic(f, u, v):
    a, b, c, d = f
    return a * u**3 + b * u * u * v + c * u * v * v + d * v**3


def quadratic(f, u, v):
    a, b, c = f
    return a * u * u + b * u * v + c * v * v


def subform(f, V, W):
    a = cubic(f, *V)
    d = cubic(f, *W)
    bplus = cubic(f, V[0] + W[0], V[1] + W[1]) - a - d
    bminus = cubic(f, V[0] - W[0], V[1] - W[1]) - a + d
    b = (bplus - bminus) // 2
    c = bplus - b
    assert 2 * b == bplus - bminus
    return (a, b, c, d)


P = (-6251, 4045, 5626)
Y = (1700, -336, -1925)
Z = (3209, -19253, 5991)
F = (-752753727, 29300822687, -176134009249, -2296196330559)
Q = (17048003, -766492342, 8615529422)
R = 1799215452890756921456415503663281250


def firsts(p, m):
    # Primitive input can be normalized to (u,1) or (1,pv), since scaling by l
    # replaces the required integer t in the tangent formula by t/l locally.
    vals = set()
    for u, v in itertools.chain(
        ((i, 1) for i in range(m)), ((1, i) for i in range(0, m, p))
    ):
        f = cubic(F, u, v)
        q = 190 * quadratic(Q, u, v)
        gcd = math.gcd(f, m)
        if q % gcd:
            continue
        if p == 5:
            # The tangent coordinates also prescribe t mod 5. Combine with the single
            # linear equation by direct testing the five possible residues.
            if not any(
                all((a + t * (b * u + c * v)) % 5 == 0 for a, b, c in zip(P, Y, Z))
                and (q + t * f) % math.gcd(5 * f, m) == 0
                for t in range(5)
            ):
                continue
        vals.add(f % m)
    cubes = {pow(l, 3, m) for l in range(m) if l % p}
    return {z * l % m for z in vals for l in cubes}


def second(r, p, m):
    k, V, W, A, h = r
    e = math.gcd(k, m)
    for s, t in itertools.chain(
        ((i, 1) for i in range(m)), ((1, i) for i in range(0, m, p))
    ):
        u, v = V[0] * s + W[0] * t, V[1] * s + W[1] * t
        if u % p == v % p == 0:
            continue
        f = cubic(A, s, t)
        q = 190 * quadratic(Q, u, v)
        if q % e:
            continue
        g = math.gcd(f, m)
        if h % g:
            continue
        if m // g == 1:
            r = 0
        else:
            r = h // g * pow(f // g, -1, m // g) % (m // g)
        for z in range(r, m, m // g):
            if z % p == 0:
                continue
            if p % 3 == 1 and pow(z, (p - 1) // 3, p) != 1:
                continue
            if p == 5 and not all(
                (k * a - z * q * (b * u + c * v)) % math.gcd(5 * k, m) == 0
                for a, b, c in zip(P, Y, Z)
            ):
                continue
            return True
    return False


def run():
    d = {2: 1, 5: 8, 19: 1, 509: 1, 1103: 1, 25256731: 1, 105895003: 1, 80722321: 1}
    assert all(map(isprime, d)) and math.prod(p**e for p, e in d.items()) == R
    ld = [1]
    for p, e in d.items():
        ld = [x * p**j for x in ld for j in range(e + 1)]
    for p, m in [(2, 64), (3, 81), (7, 49), (19, 19), (5, 25), (5, 125)]:
        vals = firsts(p, m)
        ld = [z for z in ld if z % m in vals]
        print("raw congruence", m, len(ld), flush=True)
    assert len(ld) == 32
    T = [x * 190 for x in Q]
    G = Matrix([list(F) + [0], [0] + list(F), T + [0, 0], [0] + T + [0], [0, 0] + T]).T
    for a, b in rows:
        for w in ([a, b, 0, 0, 0], [0, 0, 0, a, b]):
            sol = G.inv() * Matrix(w)
            assert all(x.q == 1 for x in sol) and G * sol == Matrix(w)
    # Thus k divides u^3 L and v^3 L, so it divides L for either row L.
    out = []
    for k in ld:
        V, W, S, T = data["basis"][str(k)]
        for i in (0, 1):
            for j in (0, 1):
                assert (V[i] * S[j] + W[i] * T[j]) * k + sum(
                    (V[i] * S[l + 2] + W[i] * T[l + 2]) * rows[l][j] for l in (0, 1)
                ) == k * (i == j)
        f = subform(F, V, W)
        g = math.gcd(k, *f)
        A = tuple(x // g for x in f)
        h = k // g
        if all(
            second((k, V, W, A, h), p, m)
            for p, m in ((5, 5), (5, 125), (19, 361), (5, 3125))
        ):
            out.append((k, V, W, A, h))
    print("remaining", [(r[0], r[-1]) for r in out], flush=True)
    assert {str(r[0]) for r in out} == set(data["targets"])
    return {str(r[0]): r[3] for r in out}


if __name__ == "__main__":
    run()
