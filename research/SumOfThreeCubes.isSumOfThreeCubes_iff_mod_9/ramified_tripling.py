"""Decide whether a boundary translate of the old point has a rational third."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import permutations
from math import gcd
from sympy import Poly, Symbol, integer_nthroot


def cube_root(value):
    value = Fraction(value)
    n, ok1 = integer_nthroot(abs(value.numerator), 3)
    d, ok2 = integer_nthroot(value.denominator, 3)
    if not (ok1 and ok2):
        return None
    return Fraction(n if value >= 0 else -n, d)


def norm_cube_test(S,g,h):
    """Primitive Eisenstein norm test, independent of polynomial factorization."""
    real, omega = 2*S-3*h,3*(g-h)
    assert real.denominator == omega.denominator == 1
    a,b = int(real),int(omega)
    content = gcd(a,b)
    if not content:
        raise ValueError("singular Fourier coordinates")
    a,b = a//content,b//content
    norm = a*a-a*b+b*b
    if norm % 3:
        return b % 3 == 0 and integer_nthroot(norm,3)[1]
    return (b-2*a) % 9 == 0 and integer_nthroot(norm//3,3)[1]


def third_complements(a,b,c):
    l = a*a+b*b+c*c-a*b-b*c-c*a
    m = a*a*b+b*b*c+c*c*a-3*a*b*c
    n = a*a*c+c*c*b+b*b*a-3*a*b*c
    if l*m*n == 0:
        return None
    return (Fraction(m*m,n*l), Fraction(n*n,m*l), Fraction(a*b*c*l*l,m*n))


def solve(d,w,u):
    if d%3 == 0 or w%3 or u%3 == 0:
        raise ValueError("d and u must be units at three, w a multiple of three")
    S = w+9*d
    old = (Fraction(9*d),Fraction(3*w+18*d-u,3),Fraction(3*w+9*d+u,3))
    K = int(old[0]*old[1]*old[2])
    target = w**3+3*d*(u*u-9*d*u+81*d*d)
    assert 3*K == S**3-target
    if 9*target == S**3:
        return [((S//3,)*3,"equal coordinates on the singular fiber")]
    t = Symbol("t")
    answers = {}
    for A,B,C in [old,old[1:]+old[:1],old[2:]+old[:2]]:
        m,h = cube_root(A*A*B),cube_root(B*B*A)
        if m is None or h is None:
            continue
        coeff = 2*S*(m+h)-3*(m*m-m*h+h*h)
        if coeff.denominator != 1:
            continue
        roots = Poly(t**3-2*S*t*t+int(coeff)*t-K,t).ground_roots()
        abc = [int(v) for v,mult in roots.items() for _ in range(mult)]
        assert norm_cube_test(S,m,h) == (len(abc) == 3)
        if len(abc) != 3:
            continue
        assert sum(abc)==2*S and abc[0]*abc[1]*abc[2]==K
        xyz = tuple(sorted(S-a for a in abc))
        assert sum(x**3 for x in xyz)==target
        third = any(third_complements(*p)==(A,B,C) for p in permutations(abc))
        answers[xyz] = answers.get(xyz,False) or third
    return sorted((xyz, "rational third" if third else "split cubic") for xyz,third in answers.items())


def audit():
    count = 0
    for r in [-4,-2,1,2,5]:
        for s in [-5,-2,1,4,7]:
            if 3*r == s or 3*r+s == 0:
                continue
            S = 3*r*s*(3*r+s)
            d,w,u = 4*r**3, S-36*r**3, 3*S-36*r**3-4*s**3
            xyz = tuple(sorted(r*s*t for t in [-15*r+7*s,3*r+s,21*r-5*s]))
            assert (xyz,"rational third") in solve(d,w,u)
            count += 1
    for d,w,u in [(1,3,17),(1,0,1),(-2,6,-7)]:
        for xyz, _ in solve(d,w,u):
            assert sum(x**3 for x in xyz)==w**3+3*d*(u*u-9*d*u+81*d*d)
    for d in [-5,-2,-1,1,2,5]:
        for w in range(-18,19,3):
            for k in [-5,-2,-1,1,2,4,7]:
                u = 3*w+18*d-d*k**3
                solve(d,w,u)
    print(f"{count} constructed thirds replayed; Eisenstein test checked against cubic splitting on 546 cube-ratio inputs")


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("numbers",metavar="INT",nargs="*",type=int)
    args = parser.parse_args().numbers
    if not args:
        audit()
    elif len(args)==3:
        print(solve(*args))
    else:
        parser.error("provide d w u, or no arguments for the audit")
