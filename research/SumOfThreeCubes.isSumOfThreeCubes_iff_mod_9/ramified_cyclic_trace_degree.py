"""Exact polynomial degree and coprimality calculation for the target 20 skew trace."""
from functools import reduce
from math import gcd
from sympy import Poly, QQ, symbols

t = symbols("t")


def polynomial(value):
    return Poly(value, t, domain=QQ)


def main():
    one = polynomial(1)
    zero = polynomial(0)
    direction = tuple(map(polynomial, (-7, 1 + 3*t, 9)))
    source = (1, 8, 3)
    leading = sum(v**3 for v in direction) * QQ(1, 9)
    middle = sum(p*v**2 for p, v in zip(source, direction)) * QQ(1, 3)
    constant = sum(p**2*v for p, v in zip(source, direction)) * QQ(1, 3)
    discriminant = middle**2 - 4*leading*constant

    def add(x, y):
        return x[0] + y[0], x[1] + y[1]

    def subtract(x, y):
        return x[0] - y[0], x[1] - y[1]

    def multiply(x, y):
        return x[0]*y[0] + discriminant*x[1]*y[1], x[0]*y[1] + x[1]*y[0]

    def polar(x, y):
        terms = [multiply(multiply(a, a), b) for a, b in zip(x, y)]
        return reduce(add, terms[:3], (-20*terms[3][0], -20*terms[3][1]))

    def chord(x, y):
        first, second = polar(y, x), polar(x, y)
        return tuple(subtract(multiply(first, a), multiply(second, b)) for a, b in zip(x, y))

    def conjugate(x):
        return tuple((a, -b) for a, b in x)

    first = tuple((2*leading*p - middle*v, v) for p, v in zip(source, direction))
    first += ((6*leading, zero),)
    second = conjugate(first)
    mixed = chord(first, (second[1], second[2], second[0], second[3]))
    raw = chord(mixed, conjugate(mixed))
    assert all(not real for real, _ in raw)
    coefficients = [imaginary for _, imaginary in raw]
    assert [coordinate.degree() for coordinate in coefficients] == [46]*4
    common = reduce(lambda a, b: a.gcd(b), coefficients)
    expected = polynomial(t+1)**3 * leading**8 * discriminant
    assert common == expected.monic()

    reduced = [p.exquo(common) for p in coefficients]
    denominator_lcm = 1
    for coordinate in reduced:
        den, _ = coordinate.clear_denoms()
        denominator_lcm = denominator_lcm * int(den) // gcd(denominator_lcm, int(den))
    integral = [p * denominator_lcm for p in reduced]
    content = reduce(gcd, (abs(int(value)) for p in integral for value in p.all_coeffs()))
    coordinates = [p * QQ(1, content) for p in integral]
    assert [p.degree() for p in coordinates] == [15]*4
    assert reduce(lambda a, b: a.gcd(b), coordinates) == one
    assert sum(p**3 for p in coordinates[:3]) == 20*coordinates[3]**3
    fourth = coordinates[3]
    assert fourth.gcd(fourth.diff()) == one
    assert fourth.is_irreducible
    print("raw degree 46, common degree 31, primitive coordinate degree 15")
    print("last-coordinate coefficients, descending powers:", fourth.all_coeffs())


if __name__ == "__main__":
    main()
