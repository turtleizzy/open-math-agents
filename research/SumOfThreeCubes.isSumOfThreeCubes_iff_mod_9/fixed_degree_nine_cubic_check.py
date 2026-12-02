"""Check the fixed-target degree-nine case with cubic pair sum.

For noncube n and maximum degree nine, let S=3(x+y), Q=(x-y)/2, P=-z
as in fixed_degree_six_check.py. Suppose S has degree three. Then P has
degree seven and Q has degree nine. These coprime degrees make the map
birational. Picard rank one makes its image a cubic section on the cubic
surface. Its defining cubic restricts on the plane Fermat cubic at infinity
to the cube of the tangent line. Subtract a multiple of the ambient cubic
equation to get leading form S^3. On the normalized curve the monomials
Q^2, QP, P^2, QS and PS then have distinct degrees (18, 16, 14, 12, 10),
higher than S^3. Their coefficients vanish successively. Thus the defining
relation, after dividing by leading coefficients and translating T, reads

    S=T^3+e*T+f,  Q=S^3 + A*P + b*S^2 + c*S+d,
    S*Q^2-P^3+k*S^3=N.

The constants k and N are nonzero. The original constant f of the depressed
monic cubic S is nonzero since a rational root of S would make n a cube.
If A is nonzero, extend coefficients by sqrt(A), replace T by sqrt(A)*T
and divide S,P,Q by the corresponding powers 3,7,9 of sqrt(A). This sets
A=1. The A=1 exclusion below applies over any characteristic-zero field.
When A=0 the original parameters are rational and the univariate resultant
can be tested modulo 2. The degree-nine case with deg S=6 is separate.

Run `python fixed_degree_nine_cubic_check.py` with SymPy installed.
"""

import sympy as sp
from fixed_degree_six_check import (
    B, C, E, F, K, coefficients, eliminate_linear,
    homogeneous_obstruction, verify_integer_identity,
)

D = sp.symbols('d')


def substitute(polys, variable, value):
    return [sp.factor(poly.subs(variable, value)) for poly in polys]


def eliminate(poly, variable):
    p = sp.Poly(poly, variable)
    assert p.degree() == 1
    return sp.factor(-p.TC()/p.LC()), sp.factor(p.LC())


def equations(chart):
    raw = coefficients(chart, degree=9)
    raw = substitute(raw, D, eliminate_linear(raw[12], D))
    k = eliminate_linear(raw[9], K)
    return substitute(raw, K, k), k


def chart_one():
    raw, kvar = equations(1)
    special = substitute(raw, E, -1)
    assert sp.factor(special[13] + (B+2*F)**2/9) == 0
    assert sp.factor(special[7].subs(B, -2*F) + 4*(27*C-27*F**2+4)**2/6561) == 0
    assert sp.factor(kvar.subs({E: -1, B: -2*F, C: F**2-sp.Rational(4, 27)})) == 0
    cval, divisor = eliminate(raw[13], C)
    assert sp.factor(divisor/(E+1)).is_Rational and divisor != 0
    tail = substitute(raw, C, cval)
    k = sp.factor(kvar.subs(C, cval))

    def primitive(expr):
        return sp.Poly(expr, B, F, E).clear_denoms(convert=True)[1].primitive()[1]

    polys = [primitive(v.as_numer_denom()[0]) for v in tail[1:] if v != 0]
    numerator, denominator = sp.factor(k*tail[0]*(E+1)).as_numer_denom()
    assert set(denominator.free_symbols) <= {E}
    assert all(sp.factor(v/(E+1)).is_Rational for v, _ in sp.factor_list(denominator)[1])
    verify_integer_identity('fixed_degree_nine_cubic_identity.json.gz', polys, primitive(numerator))
    print('A=1: checked the characteristic-zero obstruction in both cases')


def chart_zero():
    raw, k = equations(0)
    cval, divisor = eliminate(raw[13], C)
    assert sp.factor(divisor/E).is_Rational and divisor != 0
    generic = substitute(raw, C, cval)
    assert sp.factor(generic[10] + E**4*(2*B+7*F)/81) == 0
    assert sp.factor(generic[7].subs(F, -2*B/7) - E**7/729) == 0
    special = substitute(raw, E, 0)
    u, v = sp.symbols('u v')
    scale = {B: u*F, C: v*F**2}
    first = sp.cancel(special[6].subs(scale)/F**5)
    second = sp.cancel(special[3].subs(scale)/F**6)
    obstruction = sp.Poly(3*u**7-8*u**6-21*u**5-171*u**4-513*u**3-633*u**2-375*u-91, u)
    result = sp.resultant(first, second, v)
    assert sp.factor(result + 2*(u+2)**6*obstruction.as_expr()/14348907) == 0
    homogeneous_obstruction(obstruction, 2)
    assert sp.factor(special[6].subs(B, -2*F) - 2*F*(C-F**2)**2/3) == 0
    assert sp.factor(k.subs({E: 0, B: -2*F, C: F**2})) == 0
    print('A=0: checked the two cases and the rational-root obstruction modulo 2')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without Python -O so all checks are enabled')
    chart_zero()
    chart_one()
