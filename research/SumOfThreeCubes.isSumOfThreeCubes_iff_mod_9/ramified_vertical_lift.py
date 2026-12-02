"""Lift a fixed primitive pair at 3 or decide exact membership in its rational curve."""

import argparse
from fractions import Fraction


def parameters(u, d):
    if not (u % 3 and d % 3):
        raise ValueError("u and d must both be prime to 3")
    a = 2*u - 9*d
    return a, 243*d*d + 2*a*a


def coordinates(u, d, ell):
    """Return rational coordinates with cube sum 3d(u²−9du+81d²)."""
    a, j = parameters(u, d)
    ell = Fraction(ell)
    m = 3 + d*d*ell**6/j
    v = (j - d*d*m**5)/(6*a)
    r = (m*v - a)/ell if ell else Fraction(0)
    q = ((d*m*m+v)/2, (d*m*m-v)/2, (-d*ell*ell+r)/2, (-d*ell*ell-r)/2)
    assert sum(x**3 for x in q) == 3*d*(u*u - 9*d*u + 81*d*d)
    return q


def at(u, d, b):
    a, j = parameters(u, d)
    q = coordinates(u, d, 2*a*j*(1+3*b))
    assert all(x.denominator == 1 for x in q)
    q = tuple(x.numerator for x in q)
    indices = [i for i, x in enumerate(q) if x % 3 == 0]
    assert len(indices) == 1 and indices[0] < 2
    i, = indices
    return -q[i], q[:i]+q[i+1:]


def lift(u, d, w, k):
    """Find a polynomial parameter b whose actual old W matches w modulo 3^k."""
    if w % 3 or k < 0:
        raise ValueError("w must be a multiple of three and k nonnegative")
    b = 0
    modulus = 3
    for _ in range(1, k):
        digit_values = [b + i*(modulus//3) for i in range(3)]
        modulus *= 3
        b, = [candidate for candidate in digit_values if (at(u,d,candidate)[0]-w) % modulus == 0]
    W, xyz = at(u, d, b)
    assert (W-w) % 3**k == 0
    return b, W, xyz


def exact(u, d, w):
    """Find all integral representatives on this chart at the specified old w."""
    from sympy import Poly, Symbol, integer_nthroot
    a, j = parameters(u, d)
    if w % 3:
        raise ValueError("w must be a multiple of three")
    X = Symbol("X")
    answers = set()
    for s in [1, -1]:
        p = Poly(d*d*X**5 - 6*s*a*d*X**2 - 12*s*a*w - j, X)
        for root in p.ground_roots():
            sixth = j*(Fraction(int(root.p), int(root.q))-3)/(d*d)
            if sixth < 0:
                continue
            top, ok_top = integer_nthroot(sixth.numerator, 6)
            bottom, ok_bottom = integer_nthroot(sixth.denominator, 6)
            if not ok_top or not ok_bottom:
                continue
            ell = Fraction(int(top), int(bottom))
            q = coordinates(u, d, ell)
            if not all(e.denominator == 1 for e in q):
                continue
            i = 0 if s == 1 else 1
            if q[i] == -w:
                xyz = tuple(x.numerator for x in q[:i]+q[i+1:])
                assert sum(x**3 for x in xyz) == w**3 + 3*d*(u*u-9*d*u+81*d*d)
                answers.add((ell, tuple(sorted(xyz))))
    return sorted(answers)


def audit():
    for d in [1, 2, -1, -2, 4]:
        for u in [1, 2, -1, -2, 4, 5]:
            assert {at(u,d,b)[0] % 81 for b in range(27)} == set(range(0,81,3))
            _, W, xyz = lift(u, d, -18, 12)
            assert sum(x**3 for x in xyz) == W**3 + 3*d*(u*u-9*d*u+81*d*d)
    for u, d, b in [(4,1,0), (2,-1,-1), (5,2,2)]:
        w, xyz = at(u, d, b)
        assert tuple(sorted(xyz)) in [triple for _, triple in exact(u,d,w)]
    assert not exact(4,1,0)
    print("Checked 30 primitive pairs modulo 81, 30 prescribed lifts modulo 3^12, and four exact tests.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["audit","lift","exact"])
    parser.add_argument("input", type=int, nargs="*", metavar="INT")
    args = parser.parse_args()
    if args.mode == "audit" and not args.input:
        audit()
    elif args.mode == "lift" and len(args.input) == 4:
        print(lift(*args.input))
    elif args.mode == "exact" and len(args.input) == 3:
        print(exact(*args.input))
    else:
        parser.error("use audit, lift U D0 W K, or exact U D0 W")
