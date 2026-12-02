"""A base-point-free moving-plane section and exact open-condition checks."""

from fractions import Fraction
from math import lcm

from sympy import Matrix, Poly, ZZ, symbols

T = symbols('t')
N = 20
WEIGHTS = (1, 1, 1, -N)


def polynomial(expr):
    return Poly(expr, T, domain=ZZ)


def surface(vector):
    return sum(w*a**3 for w, a in zip(WEIGHTS, vector))


def polar(first, second):
    return sum(w*a*a*b for w, a, b in zip(WEIGHTS, first, second))


def tangent(center, direction):
    f, b = surface(direction), polar(direction, center)
    return tuple(f*y-3*b*v for y, v in zip(center, direction))


def common_gcd(polys):
    result = polys[0]
    for p in polys[1:]:
        result = result.gcd(p)
    return result


def evaluate(vector, t):
    return tuple(Fraction(entry.eval(t)) for entry in vector)


def affine(vector):
    return tuple(x/vector[3] for x in vector[:3])


def denominator(vector):
    return lcm(*(x.denominator for x in affine(vector)))


def theta(t):
    h, s, c, d = Fraction(36, 7), Fraction(6), Fraction(-45, 49), Fraction(-40, 21)
    m = h*d-s*c
    e = h*m-s*d
    return -(d*t*t+2*m*t+e)/(c*t*t+2*d*t+m)


def check():
    p = polynomial
    initial = tuple(map(p, (-2, 3, 1, 1)))
    old_dir = tuple(map(p, (T, 1, -4*T-9, 0)))
    y = tangent(initial, old_dir)
    gradients = [weight*coord**2 for weight, coord in zip(WEIGHTS, y)]
    quadratic_system = Matrix([[gradient.nth(k-j) if k>=j else 0
                                for gradient in gradients for j in range(3)]
                               for k in range(9)])
    assert quadratic_system.rank() == 9
    v = tuple(map(p, (-312*T**2-1452*T-1496, 7*T**2-58*T-34, 177*T**2+1146*T+1762, 76)))
    assert polar(y, v).is_zero
    assert not polar(initial, v).is_zero
    z = tangent(y, v)
    assert surface(z).is_zero and polar(y, z).is_zero
    assert not polar(initial, z).is_zero
    assert max(poly.degree() for poly in z) == 9
    assert common_gcd(z).degree() == 0
    assert z[3].degree() == 9 and z[3].gcd(z[3].diff()).degree() == 0
    # The degree-nine condition also excludes a common root at infinity.
    for t in (Fraction(1), Fraction(3, 2), Fraction(-3, 2)):
        y0 = evaluate(y, t)
        x1 = evaluate(y, theta(t))
        x2 = evaluate(y, theta(theta(t)))
        z0 = evaluate(z, t)
        assert polar(y0, x1) == 0 and polar(x1, x2) == 0
        assert polar(x2, z0) and polar(z0, x2)
        assert polar(z0, x1) and polar(x1, z0)
    print('transverse degree 9, no projective base point, squarefree degree-nine denominator')
    print('the two ordinary connecting secants are generically nondegenerate')
    # A single exact case also checks the ordering called for by the degree argument.
    t = Fraction(13, 17)
    points = (evaluate(y, theta(theta(t))), evaluate(z, t), evaluate(y, theta(t)), evaluate(y, t))
    ds = tuple(map(denominator, points))
    assert all(d>e for d, e in zip(ds, ds[1:]))
    assert ds == (8329192892919598064130174890,292852477141124924515570,45223898063110,8608015)
    print('at input 13/17 the four reduced denominators are', ds)


if __name__ == '__main__':
    check()
