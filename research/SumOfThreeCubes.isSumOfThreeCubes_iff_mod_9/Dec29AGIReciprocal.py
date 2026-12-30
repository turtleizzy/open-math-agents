"""Finite checks for Dec29AGIReciprocal.md. Python 3.9+, standard library only.

Run python3 -B Dec29AGIReciprocal.py without optimization.
The script needs no point search, primality heuristic or descent package.
"""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def remainder(f, g, p):
    """Ascending coefficients, over F_p."""
    h = [a % p for a in f]
    while h and h[-1] == 0:
        h.pop()
    while len(h) >= len(g):
        u = h[-1] * pow(g[-1], -1, p) % p
        for i, c in enumerate(reversed(g)):
            h[-1-i] = (h[-1-i] - u*c) % p
        while h and h[-1] == 0:
            h.pop()
    return h


def collision_checks():
    for f in ([-11, 42, -75, 96, -81, 18, 9],
              [1, -18, 105, -264, 279, -90, 9]):
        for d in range(1, 4):
            for coef in product(range(7), repeat=d):
                assert remainder(f, list(coef) + [1], 7)
        g = [a % 11 * pow(9, -1, 11) % 11 for a in f]
        roots = []
        for x in range(11):
            if sum(c * x**i for i, c in enumerate(g)) % 11 == 0:
                roots.append(x)
        assert len(roots) == 2
        for x in roots:
            assert not remainder(g, [-x, 1], 11)
            h = [g[-1]]
            for c in reversed(g[1:-1]):
                h.append((c + x*h[-1]) % 11)
            g = list(reversed(h))
        assert len(g) == 5
        for d in range(1, 3):
            for coef in product(range(11), repeat=d):
                assert remainder(g, list(coef) + [1], 11)
        print("collision sextic", f, "irreducible mod 7, roots mod 11", roots,
              "irreducible quartic", g)


# Integral power-basis coefficients in K = Q[r], r^3 = 2.
one, minus, r, e, s = (1, 0, 0), (-1, 0, 0), (0, 1, 0), (-1, 1, 0), (1, 1, 0)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(x, c):
    return tuple(c*a for a in x)


def mul(x, y):
    a, b, c = x
    d, f, g = y
    return a*d+2*(b*g+c*f), a*f+b*d+2*c*g, a*g+b*f+c*d


def power(x, n):
    y = one
    for _ in range(n):
        y = mul(y, x)
    return y


def reduced(x):
    return x[0] % 8, x[1] % 4, x[2] % 4


units2 = list(product(range(1, 8, 2), range(4), range(4)))
squares2 = {reduced(mul(x, x)) for x in units2}
assert len(units2) == 64
assert squares2 == {(1, 0, 0), (5, 0, 3), (1, 2, 2), (1, 2, 1)}
assert reduced(e) not in squares2


@lru_cache(None)
def c2(x):
    assert any(x)
    v = 0
    while x[0] % 2 == 0:
        x = x[1], x[2], x[0]//2
        v += 1
    return v % 2, min(reduced(mul(x, y)) for y in squares2)


@lru_cache(None)
def c3(x):
    assert any(x)
    v = 0
    while (x[0]-x[1]+x[2]) % 3 == 0:
        x = mul(x, (1, -1, 1))
        assert all(a % 3 == 0 for a in x)
        x = tuple(a//3 for a in x)
        v += 1
    return v % 2, (x[0]-x[1]+x[2]) % 3


def torsion_image(d, c):
    return {(c(one), c(one)), (c(minus), c(scale(d, -1))),
            (c(d), c((2, 0, 0))), (c(scale(d, -1)), c(scale(d, -2)))}


def local2(d):
    # Here d has r-adic valuation one after scaling both d and X by r^-2.
    marks = torsion_image(d, c2)

    def trial(x, parameter):
        y, z = add(x, scale(parameter, -1)), add(x, parameter)
        if c2(mul(mul(x, y), z)) == c2(one):
            marks.add((c2(x), c2(y)))

    for u in units2:
        for j in [0, 2, 4]:
            trial(u, mul(d, power(r, j)))
        for j in [2, 4, 6]:
            trial(mul(u, power(r, j)), d)
        for j in [5, 7, 9]:
            for sign in [1, -1]:
                trial(add(scale(d, sign), mul(u, power(r, j))), d)
    assert len(marks) == 32
    return marks


def cls(i):
    y = one
    for bit, x in enumerate((minus, e, r, s)):
        if (i >> bit) & 1:
            y = mul(y, x)
    return y


def descent(unit):
    d = scale(unit, 6)
    l2 = local2(mul(scale(unit, 3), r))
    l3 = torsion_image(d, c3)
    assert len(l3) == 4
    marks = set()
    for i, j in product(range(16), repeat=2):
        if (i ^ j) & 1:
            continue
        a, b = cls(i), cls(j)
        if (c3(a), c3(b)) in l3 and (c2(a), c2(b)) in l2:
            marks.add((i, j))
    tors = [(1, 15), (14, 4)] if unit == one else [(1, 13), (12, 4)]
    known = [(11, 1), (14, 6)] if unit == one else [(11, 1)]
    span = {(0, 0)}
    for a, b in tors + known:
        span |= {(i ^ a, j ^ b) for i, j in span}
    assert len(span) == 2**(len(tors) + len(known))
    assert span == marks
    print("d =", d, "surviving pairs", sorted(marks))

# The split prime. Coordinates are simultaneous at all three embeddings.
p = 127
roots = [32, 100, 122]
lifts = [2699, 100, 13330]
assert [a for a in range(p) if pow(a, 3, p) == 2] == roots
assert [a % p for a in lifts] == roots
assert all(pow(a, 3, p*p) == 2 for a in lifts)


def plus(P, Q, d, m):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if (y+v) % m == 0:
            return None
        assert y == v
        slope = (3*x*x-d*d)*pow(2*y, -1, m) % m
    else:
        slope = (v-y)*pow(u-x, -1, m) % m
    a = (slope*slope-x-u) % m
    return a, (slope*(x-a)-y) % m


def parameter(a, case):
    return 6*(a-1 if case == "A" else 1)


def gens(a, case):
    if case == "A":
        return [(-3*(a-1)**2, -3*a*a+21*a-21)]
    return [(-3, 9), (12*a*a+12*a+6, 60*a*a+48*a+96)]


def signed_roots(c):
    return [x for x in range(p) if (x*x-c) % p == 0]


def quartic(w, a, case):
    """All image points over one residue w. None as input means infinity."""
    if case == "A":
        A, B, C, D = -3+7*a-a*a, -10+6*a+3*a*a, -6+3*a+6*a*a, 2*a+a*a
        q, beta = 1, 2-a-2*a*a
        x = 0 if w is None else None if w == 0 else pow(w, -1, p)
    else:
        A, B, C, D = 1+a+a*a, -2-4*a-5*a*a, 9*a+9*a*a, -18*a-9*a*a
        q, beta = 3*(1+a), -3*a-3*a*a
        x = None if w is None else (w+2) % p
    ell = (1+a)*pow(a, -1, p) % p
    assert A*q*ell % p

    def image(X, Y):
        U = (X-beta)*pow(ell, -2, p) % p
        V = Y*pow(ell, -3, p) % p
        assert (V*V-U**3+parameter(a, case)**2*U) % p == 0
        return U, V

    if x is None:
        for y in signed_roots(A):
            X = 2*q*y % p
            Y = (D*X+2*B*q*q)*pow(2*q, -1, p) % p
            yield image(X, Y)
        return
    for y in signed_roots((((A*x+B)*x+C)*x+D)*x+q*q):
        if x == 0:
            if y == q % p:
                yield None
                continue
            X = (D*D*pow(4*q*q, -1, p)-C) % p
        else:
            X = (2*q*(y+q)+D*x)*pow(x, -2, p) % p
        Y = ((X*X-4*A*q*q)*x-D*X-2*B*q*q)*pow(2*q, -1, p) % p
        yield image(X, Y)


def logarithm(P, d):
    """Compute z(128 P)/127 mod 127 at a chosen lift of r."""
    x, y = (coord % (p*p) for coord in P)
    d %= p*p
    assert (y*y-x**3+d*d*x) % (p*p) == 0
    for i in range(7):
        if y % p == 0:
            return (2**(6-i)*2*(y//p)*pow(3*x*x-d*d, -1, p)) % p
        x, y = plus((x, y), (x, y), d, p*p)
    raise AssertionError("128 P did not reduce to zero")


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * x * det([row[:i]+row[i+1:] for row in rows[1:]])
               for i, x in enumerate(rows[0]))


def split_prime(case):
    ds = [parameter(a, case) % p for a in roots]

    def add3(P, Q):
        return tuple(plus(x, y, d, p) for x, y, d in zip(P, Q, ds))

    def red(P):
        return tuple(x % p for x in P)

    G = list(zip(*[[red(P) for P in gens(a, case)] for a in roots]))
    zero = (None,)*3
    two = [((0, 0),)*3, tuple((d, 0) for d in ds)]
    subgroup = {zero}
    for g in G + two:
        enlarged = set(subgroup)
        u = g
        for _ in range(128):
            if u in subgroup:
                break
            enlarged.update(add3(u, v) for v in subgroup)
            u = add3(u, g)
        assert u in subgroup
        subgroup = enlarged

    if case == "A":
        known = {None: {zero, G[0]}}
    else:
        known = {
            p-2: {zero, G[0]},
            p-1: {G[1], add3(G[0], tuple((x, -y % p) for x, y in G[1]))},
            1: {two[1], add3(G[0], two[1])},
        }
    raw = []
    passed = {}
    for w in list(range(p)) + [None]:
        candidates = [list(quartic(w, a, case)) for a in roots]
        if not all(candidates):
            continue
        assert all(len(L) == len(set(L)) for L in candidates)
        raw.append(w)
        matches = set(product(*candidates)) & subgroup
        if matches:
            passed[w] = matches
    assert len(raw) == 32
    assert len(subgroup) == (128 if case == "A" else 4096)
    assert passed == known and all(len(v) == 2 for v in passed.values())
    print(case, "subgroup size", len(subgroup), "residue counts",
          {k:len(v) for k, v in passed.items()})

    logs = list(zip(*[[logarithm(P, parameter(a, case)) for P in gens(a, case)]
                      for a in lifts]))
    ell = [(1+a)*pow(a, -1, p) % p for a in roots]
    denoms = [[1]*3] if case == "A" else [
        [3*(1+a) for a in roots],
        [a*pow(a-1, -1, p) for a in roots],
        [3*a*(1+a) for a in roots],
    ]
    columns = len(logs)+1
    results = []
    for yy in denoms:
        v = [l*pow(y, -1, p) % p for l, y in zip(ell, yy)]
        results.append((v, det([row[:columns] for row in logs + [v]]) % p))
    assert [u for _, u in results] == ([122] if case == "A" else [63, 45, 112])
    print(case, "logarithms", logs, "tangent rows and determinants", results)


if __name__ == "__main__":
    collision_checks()
    descent(e)
    descent(one)
    split_prime("A")
    split_prime("B")
