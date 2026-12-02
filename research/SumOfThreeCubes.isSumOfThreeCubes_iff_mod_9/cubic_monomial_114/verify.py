"""Exact point counts for the two Picard quotients in the cubic monomial sieve."""

from math import gcd


class Field:
    """Base-p coefficient encoding with modulus X^d + A X + B, d <= 3."""

    def __init__(self, p, d):
        self.p = p
        self.d = d
        self.size = p**d
        self.coeff = [(v % p, v // p % p, v // (p*p)) for v in range(self.size)]
        if d > 1:
            self.A, self.B = next((a, b) for a in range(p) for b in range(1, p)
                                  if all((x**d+a*x+b) % p for x in range(p)))

    def mul(self, x, y):
        p = self.p
        if self.d == 1:
            return x*y % p
        a, b, c = self.coeff[x]
        u, v, w = self.coeff[y]
        if self.d == 2:
            bv = b*v
            return (a*u-self.B*bv) % p + p*((a*v+b*u-self.A*bv) % p)
        hi = b*w+c*v
        hh = c*w
        return ((a*u-self.B*hi) % p +
                p*((a*v+b*u-self.A*hi-self.B*hh) % p) +
                p*p*((a*w+b*v+c*u-self.A*hh) % p))

    def const_minus(self, n, x):
        a, b, c = self.coeff[x]
        p = self.p
        return (n-a) % p + p*((-b) % p) + p*p*((-c) % p)

    def affine(self, x, c, k):
        a, b, z = self.coeff[x]
        p = self.p
        return (k*(a-c)) % p + p*((k*b) % p) + p*p*((k*z) % p)


class Counts:
    def __init__(self, p, d):
        self.field = f = Field(p, d)
        cube = [f.mul(x, f.mul(x, x)) for x in range(f.size)]
        self.residual = [f.const_minus(114, x) for x in cube]
        self.roots = [0]*f.size
        for v in cube:
            self.roots[v] += 1

    def traces(self, c, K):
        f = self.field
        inv = pow(K, -1, f.p)
        first = second = 0
        for x, residual in enumerate(self.residual):
            v = f.affine(x, c, inv)
            w = f.mul(v, residual)
            first += self.roots[w]
            second += self.roots[f.mul(v, w)]
        # Each completion has one rational point at infinity; its repeated
        # finite branch point in the second equation has just one preimage.
        return f.size-first, f.size-second


def add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if (y+v) % p == 0:
            return None
        slope = 3*x*x*pow(2*y, -1, p) % p
    else:
        slope = (v-y)*pow(u-x, -1, p) % p
    s = (slope*slope-x-u) % p
    return s, (slope*(x-s)-y) % p


def multiples(P, p):
    result = [None]
    Q = P
    while Q is not None:
        result.append(Q)
        Q = add(Q, P, p)
    return result


def trace_elliptic(p, k):
    return p-sum(1 for x in range(p) for y in range(p)
                 if (y*y-x**3+432*k*k) % p == 0)


def divisible_by_elliptic(traces, p, tr):
    a, s2, s3 = traces
    assert (a*a-s2) % 2 == 0 and (a**3-3*a*s2+2*s3) % 6 == 0
    b = (a*a-s2)//2
    c = (a**3-3*a*s2+2*s3)//6
    # Horner division modulo X^2 - tr X + p.
    u = v = 0
    for coefficient in [1,-a,b,-c,p*b,-p*p*a,p**3]:
        u, v = v+tr*u, coefficient-p*u
    return (u,v) == (0,0)


def inspect(p):
    n = 114
    assert pow(n, (p-1)//3, p) != 1
    target_trace = trace_elliptic(p, 1)
    assert target_trace != trace_elliptic(p, n)
    counts = [Counts(p, d) for d in (1,2,3)]
    P = (-48 % p,312 % p)
    T = (0,456 % p)
    orbit = multiples(P, p)
    torsion = multiples(T, p)
    assert len(torsion) == 3
    rows = [[], []]
    cache = {}
    for j, Q in enumerate(torsion):
        accepted = [[], []]
        for k, R in enumerate(orbit):
            W = add(R, Q, p)
            if W is None or W[0] == 0:
                continue
            x, y = W
            r = (1-y*pow(4*n,-1,p))*pow(2,-1,p) % p
            v = -x*pow(4*n,-1,p) % p
            assert (r*(1-r)-n*v**3) % p == 0
            m = -(r**3+3*r*r-6*r+1)*pow(27*(r-1),-1,p) % p
            K = 9*(r-1)*pow(v*(r*r-r+1),-1,p) % p
            c = K*m % p
            assert (n-c**3) % p
            # Multiplying v by a cube root of unity rescales K,c by the
            # same cube root; the two curves are individually isomorphic
            # by the matching change of u. Check directly for each c,K.
            if (c,K) not in cache:
                t = [f.traces(c, K) for f in counts]
                cache[c,K] = [divisible_by_elliptic(s, p, target_trace) for s in zip(*t)]
            for i, ok in enumerate(cache[c,K]):
                if ok:
                    accepted[i].append(k)
        for i in (0,1):
            rows[i].append(accepted[i])
    return len(orbit), rows


if __name__ == "__main__":
    results = {p: inspect(p) for p in (13,31,37)}
    assert [results[p][0] for p in (13,31,37)] == [2,21,39]
    assert results[13][1][0] == [[],[],[]]
    assert results[31][1][1] == [[9,15,18], [1,4,16], [2,8,11]]
    assert results[37][1][1] == [[2,5,32], [6,15,18], [19,28,31]]
    for j in range(3):
        first = results[31][1][1][j]
        second = results[37][1][1][j]
        assert all((u-v) % gcd(21,39) for u in first for v in second)
    print("Passed all three Frobenius and reduction checks.")
