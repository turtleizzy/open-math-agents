"""Recheck the six affine-linear lifts for the moving Fermat elliptic pole."""

from itertools import product

from sympy import Poly, QQ, expand, groebner, symbols


def check_affine_lifts():
    t, u = symbols("t u")
    a, b, v, c, d, e = variables = symbols("a b v c d e")
    boundary = (1 + t, 1 - t, -2 * u)
    denominator = 1 + 3 * t**2 - 4 * u**3
    assert expand(sum(x**3 for x in boundary) - 2 * denominator) == 0

    slope_cases = ((v, -v, 0), (2 * v, 0, v), (0, 2 * v, v))
    for slopes, sign in product(slope_cases, (-1, 1)):
        h = tuple(
            a_i * t + slope * u + constant
            for a_i, slope, constant in zip((a, sign * a, b), slopes, (c, d, e))
        )
        ah = sum(x**2 * y for x, y in zip(boundary, h))
        ha = sum(x * y**2 for x, y in zip(boundary, h))
        equation = 2 * denominator * (sum(y**3 for y in h) - t) - 9 * ah * ha
        equations = Poly(equation, t, u).coeffs()
        basis = groebner(equations, *variables, domain=QQ, order="grevlex")
        assert list(basis) == [1], (slopes, sign)


if __name__ == "__main__":
    check_affine_lifts()
    print("All six affine-linear lift ideals have unit basis over the rationals.")
