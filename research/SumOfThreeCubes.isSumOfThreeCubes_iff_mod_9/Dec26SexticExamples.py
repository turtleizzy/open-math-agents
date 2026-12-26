"""Exact polynomial verification for the five cases at three.

Run with Python 3 and SymPy. Substitute the printed step in the formulas
to recover each integral family. The variable t is unrestricted.
"""

from math import lcm
from sympy import Poly, QQ, Rational as Q, symbols


def family(n, u, w, d, h):
    """Return the fixed multiplier, then the three polynomials."""
    g = 1 + d*h
    e = d**2 + Q(3, 4)
    k = g**2 + 3*h**2/4
    a = (n*(2*d+e*h)*(k+1) - u**3*d)/u
    p = n - u**3
    z = -(a**2 + Q(3, 4)*u**4 + 6*n*u*g*k)/(3*p)
    s = (-a**2*u**2 + 3*a*h*n*u*k - 2*n**2*k**3 - 5*g**3*n*u**3
         + 9*g*h**2*n*u**3/4 + Q(u**6, 4))
    b = (2*a**3/9 + 2*a*n*g*u*k - a*u**4/2
         + 9*g**2*h*n*u**3/2 + 3*h**3*n*u**3/8)
    return p*w**2, (s+b)/(2*p**2*w), (s-b)/(2*p**2*w), z


def check(n, u, w, d, h0, modulus=27):
    t = symbols("t")
    m, *forms = family(n, u, w, d, h0+t)
    x, y, z = (Poly(f, t, domain=QQ) for f in forms)
    assert m.is_Integer and m != 0
    assert (z**3 + m*(x**2 - x*y + y**2) - n).is_zero
    assert (x.degree(), y.degree(), z.degree(), (x+y).degree()) == (9, 9, 6, 6)

    # Enforce integrality and the pair-sum congruence coefficientwise.
    step = lcm(*(int(c.q) for f in [x, y, z, (x+y-m).mul_ground(Q(1, modulus))]
                 for c in f.all_coeffs()))
    for f in [x, y, z, (x+y-m).mul_ground(Q(1, modulus))]:
        assert f.eval(0).q == 1
        assert all((c * step**i).q == 1 for (i,), c in f.terms())
    print("n", n, "m", m, "step", step, "gap at zero", (x+y-m).eval(0))


if __name__ == "__main__":
    check(15, 149, Q(1), -Q(3, 2), Q(1))
    check(511, 9, Q(1), -Q(3, 2), Q(1))
    check(17, 7, Q(1), -Q(3, 2), Q(1))
    check(-279, -1, Q(1), Q(943725, 2), -Q(2183273, 3))
    check(108, -42, Q(1, 3), -Q(401891, 46), Q(0))
