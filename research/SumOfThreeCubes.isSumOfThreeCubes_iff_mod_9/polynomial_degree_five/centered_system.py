"""Coefficient equations for the centered pair-sum normalization, in both charts."""

from sympy import Poly, Rational, expand, symbols


def centered_system(nonzero):
    t, a, v, w, z, h, u = symbols("t a v w z h u")
    variables = a, v, w, z
    e = symbols("e0:5")
    pair_difference = t**5 + sum(e[i]*t**i for i in range(5))
    pair_sum = t**2+a
    third = t**4 + u*t**3 + v*t**2 + w*t + z
    coefficients = Poly(third**3-pair_sum*pair_difference**2-h*pair_sum**3,t)
    determined = {}
    for j in range(4, -1, -1):
        equation = Poly(expand(coefficients.nth(j+7).subs(determined)),e[j])
        assert equation.degree() == 1 and equation.nth(1) == -2
        determined[e[j]] = expand(equation.nth(0)/2)
    remaining = [expand(coefficients.nth(i).subs(determined)) for i in range(2,7)]
    if nonzero:
        remaining = [expand(p.subs(u,1)) for p in remaining]
        top = Poly(remaining.pop(), h)
        assert top.degree() == 1 and top.nth(1) == -1
        shape = expand(512*top.nth(0))
        remaining = [expand(p.subs(h,top.nth(0))) for p in remaining]
    else:
        shape = None
        remaining = [expand(p.subs({u:0, h:Rational(1,108)})) for p in remaining]
    equations = [Poly(p,*variables).clear_denoms()[1].primitive()[1] for p in remaining]
    return variables, equations, Poly(shape,*variables) if nonzero else None
