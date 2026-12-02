"""Recover all integral elliptic halves on the old fixed-total fiber."""

from argparse import ArgumentParser
from math import gcd
from sympy import divisors, factorint


def square_divisors(value):
    """All positive integers whose squares divide a nonzero integer."""
    if value == 0:
        raise ValueError("the divisor argument must be nonzero")
    root = 1
    for p, exponent in factorint(abs(value)).items():
        root *= p ** (exponent // 2)
    return list(map(int, divisors(root)))


def halves(d, w, u):
    if d % 3 == 0 or u % 3 == 0 or w % 3:
        raise ValueError("d and u must be prime to three and w divisible by three")
    b0, c0 = 3*w+18*d-u, 3*w+9*d+u
    total = w+9*d
    n = w**3+3*d*(u*u-9*d*u+81*d*d)
    assert (u+9*d)**3+(18*d-u)**3+(3*w)**3 == 27*n
    triples = set()
    for r in square_divisors(c0):
        for s0 in square_divisors(b0):
            for s in [s0,-s0]:
                rs = r+s
                if not rs or rs % 3 or gcd(r,s) != 1:
                    continue
                v = rs//3
                if d % (v*v):
                    continue
                D, B, C = d//(v*v), b0//(s*s), c0//(r*r)
                if B+C != -3*D:
                    continue
                xyz = (total+B*r*v, total-D*r*s, total+C*s*v)
                assert sum(xyz) == total and sum(x**3 for x in xyz) == n
                triples.add(tuple(sorted(xyz)))
    return sorted(triples)


def quartic_halves(d, w, u):
    """Independent check by division polynomial and exact rational coordinates."""
    from fractions import Fraction
    from math import isqrt
    from sympy import Poly, Symbol
    S = w+9*d
    b, c = 3*w+18*d-u, 3*w+9*d+u
    K, x0 = d*b*c,-3*d*b
    X = Symbol("X")
    f = Poly(X**4-2*S*K*X**2-2*K**2*X-x0*(4*X**3+4*S**2*X**2+4*S*K*X+K**2),X)
    outs = set()
    for root in f.ground_roots():
        x = int(root)
        assert x == root
        if x % 3 == 0:
            continue
        b2 = (2*S*x+K)**2+4*x**3
        if b2 < 0 or isqrt(b2)**2 != b2:
            continue
        # Opposite elliptic signs permute the complementary coordinates.
        y = (-2*S*x-K+isqrt(b2))//2
        coord = [-Fraction(y,x),Fraction(x*x,y),-Fraction(K,x)]
        assert all(a.denominator == 1 for a in coord)
        outs.add(tuple(sorted(S-a.numerator for a in coord)))
    return sorted(outs)


def audit():
    inputs = {(d,w,u) for d in [-2,-1,1,2] for w in [-3,0,6] for u in range(-5,6) if u % 3}
    inputs.update((d,w,-22*d-5*w) for d in [-4,-1,1,5] for w in [-12,0,3,15])
    for D in [-2,1,4]:
        for j in [-11,-7,-1,1,5,13]:
            u = D*(72+27*j-j**3)//2
            inputs.add((8*D,-45*D,u))
    numbers = [0,0]
    for params in sorted(inputs):
        first = halves(*params)
        assert first == quartic_halves(*params)
        numbers[bool(first)] += 1
    print(f"{len(inputs)} independent exact comparisons, {numbers[1]} inputs with integral halves")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("numbers", metavar="INT", nargs="*", type=int)
    vals = parser.parse_args().numbers
    if not vals:
        audit()
    elif len(vals) == 3:
        print(halves(*vals))
    else:
        parser.error("provide d w u, or no arguments for the audit")
