"""Exact eliminations for the reciprocal-total theorem. Requires SymPy."""
import sympy as s

X, W, v, L = s.symbols('X W v L')
a, b, c, d, e, g = s.symbols('a b c d e g')
K = s.Matrix([
    [a, b, c, d],
    [e, -s.Rational(1, 2)-a, g, c],
    [-6, -6-2*e, -s.Rational(1, 2)-a, b],
    [-6, -6, e, a],
])
J = s.Matrix(4, 4, lambda i, j: int(i+1 == j))
residual = (W*s.eye(4)+X*J+v*K).det(method="berkowitz") - W**4 + v*(2*X**3+(W+L*v-2*X)**3)
p = s.Poly(residual, v, X, W)
assert p.monoms() == [(4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2)]
equations = p.coeffs()
matrix, rhs = s.linear_eq_to_matrix(equations[3:], c, d, g)
assert matrix.det().is_zero is False and matrix.det().is_Integer
solved = dict(zip([c, d, g], matrix.inv()*rhs))
h = [s.Poly(expr.subs(solved), b, a, e, L, domain=s.QQ).clear_denoms(convert=True)[1]
     for expr in equations[:3]]


def weight(poly, weights):
    return max(sum(t*r for t, r in zip(monomial, weights)) for monomial in poly.monoms())


assert [f.degree(b) for f in h] == [3, 2, 2]
assert [weight(f, [4, 3, 2, 4]) for f in h] == [12, 8, 9]
U = h[1].resultant(h[2])
V = h[1].resultant(h[0])
assert (U.gens, V.gens) == ((a, e, L), (a, e, L))
assert (U.degree(a), V.degree(a)) == (6, 8)
assert (weight(U, [3, 2, 4]), weight(V, [3, 2, 4])) == (18, 24)

# At L=1 the two leading coefficients in a remain nonzero.
P, Q = U.eval(L, 1), V.eval(L, 1)
assert (P.degree(a), Q.degree(a)) == (6, 8)
R = P.resultant(Q)
degrees = sorted((f.degree(e), power) for f, power in R.factor_list()[1])
assert degrees == [(12, 1), (24, 1), (36, 1)]

t, z = s.symbols('t z')
D = 32*t**6+96*t**5-360*t**3-540*t**2-324*t-81
H = 16*t**3+24*t**2-9
E = -243*t*(t+1)/8
M = 27*H**3/256
assert s.gcd(D, E*M) == 1
assert s.gcd(D, D.diff(t)) == 1
assert s.gcd(H, H.diff(t)) == 1
# Test generic birationality by specialization at t=1.
# The degrees in z of both cross-products stay maximal.
p = (E.subs(t, z)*D-E*D.subs(t, z)).subs(t, 1)
q = (M.subs(t, z)*D**2-M*D.subs(t, z)**2).subs(t, 1)
assert (s.degree(p, z), s.degree(q, z), s.degree(s.gcd(p, q), z)) == (6, 12, 1)
for i in [1, 9]:
    crit = s.Poly(256*i*M+27*D**2, t)
    assert crit.degree() == 12
    assert sum(f.degree() for f, m in crit.factor_list()[1] if m%2) == 4


def specialized(poly, bound, denom, enum, lnum):
    """Substitute e=enum/denom, L=lnum/denom^2, then multiply by denom^bound."""
    coeffs = [0]*(poly.degree(a)+1)
    for (k, i, j), coeff in poly.terms():
        coeffs[k] += int(coeff)*enum**i*lnum**j*denom**(bound-i-2*j)
    return s.Poly.from_list(coeffs[::-1], gens=a, domain=s.ZZ)


# D^72 R(E/D,M/D^2) has degree at most 432 in t.
for r in range(1, 434):
    denom, enum, lnum = (int(F.subs(t, r)) for F in (256*D, 256*E, 256**2*M))
    assert denom
    U0 = specialized(U, 9, denom, enum, lnum)
    V0 = specialized(V, 12, denom, enum, lnum)
    assert (U0.degree(), V0.degree()) == (6, 8)
    assert U0.resultant(V0) == 0

print("Verified linear elimination, resultant factors, degree-12 parametrization and branch counts.")
