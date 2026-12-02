"""Exact coordinate degrees on both one-parameter slices of the biquadratic trace."""
from functools import reduce

from sympy.polys.domains import ZZ
from sympy.polys.rings import ring

polynomials, t = ring("t", ZZ)
source = (1, 8, 3)


def exact_divide(polynomial, denominator):
    quotient = polynomial.quo_ground(denominator)
    assert denominator * quotient == polynomial
    return quotient


def endpoints(direction):
    leading = exact_divide(sum(v**3 for v in direction), 9)
    middle = exact_divide(sum(p*v**2 for p, v in zip(source, direction)), 3)
    constant = exact_divide(sum(p**2*v for p, v in zip(source, direction)), 3)
    discriminant = middle**2 - 4*leading*constant
    point = tuple((2*leading*p - middle*v, v) for p, v in zip(source, direction))
    return leading, discriminant, point + ((6*leading, polynomials(0)),)


def verify(variable_first):
    first = (polynomials(-5), -7 + (3*t if variable_first else polynomials(0)), polynomials(9))
    second = (polynomials(2), 10 + (polynomials(0) if variable_first else 3*t), polynomials(-9))
    g1, d1, a = endpoints(first)
    g2, d2, c = endpoints(second)
    square_factors = (1, d1, d2, d1*d2)
    zero = polynomials(0)

    def multiply(x, y):
        result = [zero, zero, zero, zero]
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                if a and b:
                    result[i ^ j] += square_factors[i & j] * a * b
        return tuple(result)

    def polar(x, y):
        terms = [multiply(multiply(a, a), b) for a, b in zip(x, y)]
        return tuple(sum(v[:3]) - 20*v[3] for v in zip(*terms))

    def chord(x, y):
        s, t = polar(y, x), polar(x, y)
        return tuple(tuple(a-b for a,b in zip(multiply(s,u), multiply(t,v))) for u,v in zip(x,y))

    def conjugate(point, generators):
        return tuple(tuple(-x if (i & generators).bit_count() % 2 else x
                           for i, x in enumerate(coordinate)) for coordinate in point)

    a = tuple((x, y, zero, zero) for x, y in a)
    c = tuple((x, zero, y, zero) for x, y in c)
    m = chord(a, (c[1], c[2], c[0], c[3]))
    u = chord(m, conjugate(m, 3))
    raw = chord(u, conjugate(u, 1))
    assert all(not any(coordinate[:3]) for coordinate in raw)
    coefficients = [coordinate[3] for coordinate in raw]
    assert all(p.degree() == 94 for p in coefficients)
    common = reduce(lambda x, y: x.gcd(y), coefficients)
    expected = ((34*t-87)**3 * g1**16 * d1 if variable_first else
                (59*t+87)**3 * g2**16 * d2)
    primitive = common.primitive()[1]
    assert primitive in (expected.primitive()[1], -expected.primitive()[1])
    solution = [p.exquo(common) for p in coefficients]
    denominator = solution[3]
    assert all(p.degree() == 39 for p in solution)
    assert sum(p**3 for p in solution[:3]) == 20*denominator**3
    assert denominator.gcd(denominator.diff(t)).degree() == 0
    assert [(p.degree(), e) for p, e in denominator.factor_list()[1]] == [(39, 1)]
    print("variable first" if variable_first else "variable second",
          "raw degree 94, common degree 55, squarefree irreducible denominator degree 39")


if __name__ == "__main__":
    verify(False)
    verify(True)
