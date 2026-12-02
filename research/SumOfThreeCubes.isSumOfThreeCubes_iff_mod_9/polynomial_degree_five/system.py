"""Derive the degree-five coefficient system over the rationals."""

from sympy import Poly, expand, symbols


def coefficient_system():
    t, a, b, c, d, u, v, w, z, i, j, k = symbols("t A B C D u v w z i j k")
    variables = (a, u, v, w, z)
    first = t**5 + a*t**3 + b*t**2 + c*t + d
    pair_sum = i*t**2 + j*t + k
    third = t**4 + u*t**3 + v*t**2 + w*t + z
    total = Poly(3*pair_sum*first**2 - 3*pair_sum**2*first + pair_sum**3 + third**3,t)
    solved = {}
    for degree, unknown in zip(range(12, 6, -1), (i, j, k, b, c, d)):
        eq = Poly(expand(total.nth(degree).subs(solved)), unknown)
        assert eq.degree() == 1 and eq.nth(1).is_Rational and eq.nth(1) != 0
        solved[unknown] = expand(-eq.nth(0) / eq.nth(1))

    def primitive_coefficient(degree):
        coeff = Poly(expand(total.nth(degree).subs(solved)), *variables)
        return coeff.clear_denoms()[1].primitive()[1].as_expr()

    return variables, [primitive_coefficient(n) for n in range(2, 7)], solved


if __name__ == "__main__":
    variables, equations, solved = coefficient_system()
    print("Variables", variables)
    for name, expr in solved.items():
        print(name, "=", expr)
    for i, eq in enumerate(equations, 2):
        print("Primitive coefficient of t^" + str(i), eq)
