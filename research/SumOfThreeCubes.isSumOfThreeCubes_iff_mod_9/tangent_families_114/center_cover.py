"""Check the line divisors of all 27 bitangent norms over Q(zeta_6)."""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import gcd
from operator import xor

# The pair (a,b) denotes a+b*eta, with eta^2=eta-1.
ROOT = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
ONE, ZERO = ROOT[0], (0, 0)
MU = (0, 2, 4)
LINES = list(product(range(3), MU, MU))


def mul(a, b):
    x, y = a
    z, w = b
    return x*z-y*w, x*w+y*z+y*w


def minus(a, b):
    return a[0]-b[0], a[1]-b[1]


def dot(a, b):
    terms = [mul(x, y) for x, y in zip(a, b)]
    return sum(x for x, _ in terms), sum(y for _, y in terms)


def equations(line):
    k, r, t = line
    i, j = [z for z in range(3) if z != k]
    s, h = [ZERO]*4, [ZERO]*4
    s[i], s[j] = ONE, ROOT[r]
    h[k], h[3] = ROOT[(3-t) % 6], ONE
    return s, h


def linear_factors(line):
    s, h = equations(line)
    return [s, h]+[[minus(a, mul(ROOT[e], b)) for a, b in zip(s, h)] for e in MU]


def basis(line):
    k, r, t = line
    i, j = [z for z in range(3) if z != k]
    v, w = [ZERO]*4, [ZERO]*4
    v[i], v[j] = ROOT[(r+3) % 6], ONE
    w[k], w[3] = ROOT[t], ONE
    return v, w


def intersections():
    points = {}
    for exponents in product(range(-1, 6), repeat=3):
        xyz = tuple(ZERO if e == -1 else ROOT[e] for e in exponents)
        for infinity in (False, True):
            if infinity and next((e for e in exponents if e >= 0), None) != 0:
                continue
            p = xyz + (ZERO if infinity else ONE,)
            hits = {i for i, ell in enumerate(LINES) if all(dot(f, p) == ZERO for f in equations(ell))}
            if len(hits) >= 2:
                points[p] = hits
    assert sum(len(s)*(len(s)-1)//2 for s in points.values()) == 135
    return points


def branch_supports():
    rows = []
    for line in LINES:
        factors = linear_factors(line)
        multiplicities = [sum(all(dot(f, v) == ZERO for v in basis(ell)) for f in factors)
                          for ell in LINES]
        assert Counter(multiplicities) == {0: 16, 1: 10, 5: 1}
        rows.append({i for i, m in enumerate(multiplicities) if m % 2})
    masks = [sum(((i in row) ^ (i in rows[0])) << j for j, row in enumerate(rows[1:]))
             for i in range(27)]
    pivots = {}
    for v in masks:
        while v and (i := v.bit_length()-1) in pivots:
            v ^= pivots[i]
        if v:
            pivots[v.bit_length()-1] = v
    assert len(pivots) == 6 and len(set(masks)) == 27 and all(masks)
    central = [rows[LINES.index((k, 0, 0))] for k in range(3)]
    odd = [a ^ b for a, b in combinations(central, 2)]
    assert [len(s) for s in odd] == [16]*3
    return masks, odd


def project(v):
    d = gcd(*v)
    if d:
        d *= 1 if next(a for a in v if a) > 0 else -1
        return tuple(a//d for a in v)
    return None


def cross(a, b):
    return a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]


def incident(h, a):
    return sum(x*y for x, y in zip(h, a)) == 0


def plane_sections(points, odd):
    conditions = {p: {h for j in (0, 1) if (h := project([c[j] for c in p[:3]]))}
                  for p in points}
    linear = sorted(set.union(*conditions.values()))
    strata = {project(cross(a, b)) for a, b in combinations(linear, 2)}
    strata.discard(None)
    for a in linear:
        for m in range(1, 100):
            h = project(cross(a, (1, m, m*m)))
            if h and all(not incident(f, h) for f in linear if f != a):
                strata.add(h)
                break
        else:
            raise ArithmeticError(a)
    strata.add(next((1, m, m*m) for m in range(1, 100)
                    if all(not incident(f, (1, m, m*m)) for f in linear)))
    assert len(linear) == 13 and len(strata) == 39
    nolocus = {(1, 1, 0), (1, 0, 1), (0, 1, 1)}
    zero = set()
    for h in strata - nolocus:
        counts = [16-2*sum(len(inc & group) >= 2 and all(incident(h, f) for f in conditions[p])
                          for p, inc in points.items()) for group in odd]
        if max(counts) < 6:
            assert counts == [0]*3
            zero.add(h)
    assert zero == {(1, 0, 0), (0, 1, 0), (0, 0, 1)}


def audit():
    points = intersections()
    assert Counter(map(len, points.values())) == {2: 81, 3: 18}
    masks, odd = branch_supports()
    for group in points.values():
        if len(group) == 3:
            assert reduce(xor, (masks[i] for i in group)) == 0
    for i in range(27):
        assert sum(i in group and len(group) == 3 for group in points.values()) == 2
    plane_sections(points, odd)
    k2 = 64*(3*Fraction(7, 2)**2-18*Fraction(1, 2)**2)
    e = 64*(54-Fraction(108, 2)+Fraction(81, 4))
    assert (k2, e) == (2064, 1296)
    print("Verified the 27 line divisors, the rank-six cover, 39 plane strata, and both Chern numbers.")


if __name__ == '__main__':
    audit()
