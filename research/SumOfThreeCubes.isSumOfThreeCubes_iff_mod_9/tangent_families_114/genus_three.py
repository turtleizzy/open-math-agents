"""Verify the partial two-cover descent and its local integral witnesses."""
from fractions import Fraction
from functools import reduce
from math import comb, gcd, prod
from pathlib import Path
import json
import sympy as sp

from secants import CENTER, DIAGONAL, SURFACE, conic, conic_parameter
from verify import add, cubic, mul, scale, value

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / 'genus_three.json').read_text())
X = sp.Symbol('X')
SUPPORT = sorted({int(q) for q in DATA['resultant']} | {2, 3})


def forms():
    row = json.loads((ROOT / 'certified.json').read_text())['families'][0]
    plane = [e*p*p for e, p in zip(SURFACE, row['P'])]
    y = conic_parameter(*conic(plane))
    a = add(*(scale(f, d*q) for f, d, q in zip(y, DIAGONAL, CENTER)))
    c = add(*(scale(cubic(f), e) for f, e in zip(y, SURFACE)))
    assert gcd(*a) == 54 and gcd(*c) == 243
    A = [v//54 for v in a]
    B = [-3*54*z for z in c]
    assert A[0] > 0 and A[1]**2 < 4*A[0]*A[2]
    assert gcd(*y[3]) == 1
    return y, a, c, A, B


Y, POLAR, SURFACE_VALUE, A, B = forms()


def valuation(n, p):
    if n == 0:
        return float('inf')
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def tag(n, p):
    k = valuation(n, p)
    assert n
    unit = n//p**k
    character = unit % 8 // 2 if p == 2 else int(pow(unit % p, (p-1)//2, p) != 1)
    return (k % 2) | (character << 1)


def chart(f, t, p):
    """Substitute X=pU+t into the dehomogenized form."""
    n = len(f)-1
    return [sum(f[j]*comb(n-j, n-i)*t**(i-j) for j in range(i+1))*p**(n-i)
            for i in range(n+1)]


def square_type(f, p):
    """A fixed quadratic character on nonroots if f is a scalar times a square."""
    leading, factors = f.sqf_list()
    if all(e % 2 == 0 for _, e in factors):
        return int(pow(int(leading) % p, (p-1)//2, p) != 1)
    return None


def local_upper(p):
    def odd(f, g, depth):
        assert depth < 60
        v, w = (valuation(gcd(*a), p) for a in (f, g))
        f0, g0 = [k//p**v for k in f], [k//p**w for k in g]
        F, G = (sp.Poly.from_list(a, X, modulus=p) for a in (f0, g0))
        allowed = set()
        if p <= 353:
            roots = set()
            for t in range(p):
                a, b = value(f0, t, 1) % p, value(g0, t, 1) % p
                if a == 0 or b == 0:
                    roots.add(t)
                elif v % 2 == w % 2 and tag(a, p) == tag(b, p):
                    allowed.add(v % 2 | tag(a, p))
        else:
            ca, cb, cab = (square_type(z, p) for z in (F, G, F*G))
            if v % 2 == w % 2 and cab != 1:
                for ch in (0, 1):
                    if ca in (None, ch) and cb in (None, ch):
                        allowed.add(v % 2 | ch << 1)
            roots = {int(t) % p for z in (F, G) for t in z.ground_roots()}
        for t in roots:
            stable = [k % 2 | tag(unit, p) for form, k in ((f0, v), (g0, w))
                      if (unit := value(form, t, 1) % p)]
            # A unit factor fixes the only possible class on this ball.
            # Stopping early gives a superset, sufficient for an upper bound.
            if stable and (stable[0] in allowed or depth > 1):
                allowed.add(stable[0])
            else:
                allowed.update(odd(chart(f, t, p), chart(g, t, p), depth+1))
        return allowed

    def two(f, g, depth):
        assert depth < 60
        def stable(a):
            k = valuation(a[-1], 2)
            if min(valuation(z, 2) for z in a[:-1]) >= k+3 and a[-1]:
                return tag(a[-1], 2)
            return None
        a, b = stable(f), stable(g)
        if a is not None and b is not None:
            return {a} if a == b else set()
        if depth >= 15 and (a is not None or b is not None):
            return {a if a is not None else b}
        return two(chart(f, 0, 2), chart(g, 0, 2), depth+1) | two(
            chart(f, 1, 2), chart(g, 1, 2), depth+1)

    visit = two if p == 2 else odd
    return visit(A, B, 0) | visit(chart(A[::-1], 0, p), chart(B[::-1], 0, p), 0)


def possible_deltas():
    primes = sorted(set(SUPPORT) | {7, 17, 199, 601, 1447, 13313, 38671})
    allowed = {p: local_upper(p) for p in primes}
    pivots = {}
    for p, classes in allowed.items():
        columns = [tag(q, p) for q in SUPPORT]
        for w in range(1, 8 if p == 2 else 4):
            targets = {(w & c).bit_count() % 2 for c in classes}
            if len(targets) != 1:
                continue
            v = sum(1 << i for i, c in enumerate(columns) if (w & c).bit_count() % 2)
            b = targets.pop()
            while v and (j := v.bit_length()-1) in pivots:
                old, rhs = pivots[j]
                v, b = v ^ old, b ^ rhs
            if v:
                pivots[v.bit_length()-1] = (v, b)
            elif b:
                return []
    free = [i for i in range(len(SUPPORT)) if i not in pivots]
    deltas = []
    for subset in range(1 << len(free)):
        v = sum(1 << i for j, i in enumerate(free) if (subset >> j) & 1)
        for i, (row, b) in sorted(pivots.items()):
            if ((v & row).bit_count() ^ b) & 1:
                v |= 1 << i
        d = prod(q for j, q in enumerate(SUPPORT) if (v >> j) & 1)
        if all(tag(d, p) in classes for p, classes in allowed.items()):
            deltas.append(d)
    return sorted(deltas)


def square_exceptions(f):
    """An odd prime of scalar-square reduction divides the integer returned."""
    f = [v//gcd(*f) for v in f]
    n, m = len(f)-1, (len(f)-1)//2
    def bound(t):
        a = chart(f, t, 1)[::-1]
        h = [Fraction(1)]
        for i in range(1, m+1):
            h.append((Fraction(a[i], a[0])-sum(h[j]*h[i-j] for j in range(1, i)))/2)
        remainders = [Fraction(a[i], a[0])-sum(h[j]*h[i-j] for j in range(i-m, m+1))
                      for i in range(m+1, n+1)]
        return 2*abs(a[0])*gcd(*(k.numerator for k in remainders))
    return gcd(*(bound(t) for t in range(m+2)))


def audit():
    proven = {2}
    for pstr, (w, factors) in sorted(DATA['primality'].items(), key=lambda row: int(row[0])):
        p = int(pstr)
        assert len(factors) == len(dict(factors))
        assert all(q in proven and e > 0 for q, e in factors)
        assert prod(q**e for q, e in factors) == p-1 and pow(w, p-1, p) == 1
        assert all(gcd(pow(w, (p-1)//q, p)-1, p) == 1 for q, _ in factors)
        proven.add(p)
    factors = [(int(q), e) for q, e in DATA['resultant'].items()]
    assert all(q in proven and e > 0 for q, e in factors)
    primitive_b = sp.Poly.from_list(B, X).primitive()[1]
    assert abs(sp.Poly.from_list(A, X).resultant(primitive_b)) == prod(q**e for q, e in factors)
    assert possible_deltas() == DATA['deltas']
    small = set(sp.primerange(3, 401)) | set(SUPPORT) | {601, 1447, 13313, 38671}
    small.discard(2)
    assert set(map(int, DATA['local'])) == small
    for f in (A, B, mul(A, B)):
        n = square_exceptions(f)
        for p in small | {2}:
            while n % p == 0:
                n //= p
        assert n == 1
    for p in small:
        witnesses = DATA['local'][str(p)]
        assert set(map(int, witnesses)) == {tag(d, p) for d in DATA['deltas']}
        for ch, (x, y) in witnesses.items():
            assert gcd(x, y) == 1 and tag(value(A, x, y), p) == int(ch) == tag(value(B, x, y), p)
            vals = [valuation(value(f, x, y), p) for f in Y]
            a, c = value(POLAR, x, y), value(SURFACE_VALUE, x, y)
            assert vals[3] == min(vals) or valuation(3*a, p) + 2*min(vals) >= valuation(c, p)
    x, y = 7, 1
    a, c = value(POLAR, x, y), value(SURFACE_VALUE, x, y)
    assert all(tag(d, 2) == tag(value(A, x, y), 2) == tag(value(B, x, y), 2) for d in DATA['deltas'])
    k = valuation(-3*a*c, 2)//2
    assert all(min(valuation(3*a*value(f, x, y), 2), k+valuation(p, 2)) >= 1 for f, p in zip(Y, CENTER))
    assert valuation(3*a*value(Y[3], x, y), 2) == 1 < k+valuation(CENTER[3], 2)
    assert value(mul(A, B), 0, 1) > 0
    print("Verified eight global squareclasses and local integral witnesses for all eight coverings.")


if __name__ == '__main__':
    audit()
