"""Recompute the two coefficient equations for a transverse equivariant cubic."""

from sympy import Poly, cancel, symbols


def cusp(a, b, t, n):
    return (a*(t**3-n*(a**3+2*b**3)), b*(t**3+n*(2*a**3+b**3)),
            -3*a*b*n*t, t**3+n*(b**3-a**3))


def check():
    a, b, t, k = symbols('a b t k')
    A, B = a**3, b**3
    n = A+B
    old = cusp(a, b, t, n)
    source_a = cancel(old[0].subs(t, 0)/old[3].subs(t, 0))
    source_b = cancel(old[1].subs(t, 0)/old[3].subs(t, 0))
    new = cusp(source_a, source_b, k*t, n)
    polar = Poly(sum(w*y*y*z for w, y, z in zip((1,1,1,-n), old, new)), t)
    assert set(e for (e,), coeff in polar.terms() if coeff) == {3,6}
    d, p, e = (A-B)**2, (2*A+B)*(A+2*B), A**2+A*B+B**2
    coeff6 = -9*A*B*n**2/(A-B)**3
    coeff3 = 27*A*B*n**3/(A-B)**4
    assert cancel(polar.nth(6) - coeff6*(2*d*k**3-p)) == 0
    assert cancel(polar.nth(3) - coeff3*(d*p*k-2*e**2)) == 0
    print('the two nonzero polar coefficients give the asserted scale equations')


if __name__ == '__main__':
    check()
