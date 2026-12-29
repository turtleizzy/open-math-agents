"""Exact elimination used in Dec27GEQuartic.md, over rational polynomials."""

import sympy as S

U, A, B, n, u, d = S.symbols('U A B n u d')
T = U - u/2
v = u**2/4 - d
k = u**2 - v
Q = U**2 - d
M = T**3 - n
R = A*Q + B
G = A*U*((A + 2)*Q + A*k)
b = -3*A*u/2 - u
f = 9*A**2*u**2/8 - 3*A**2*v/2 - 3*A*B/2 + A*u**2 - 5*A*v/2 - 3*B/2 - v
H = T**2 - b*T - f
E0 = 3*(A + 1)*A*B**2 - A**4*k**2 - 2*A**3*k*(A + 2)*d
C1 = -A**2*(3*A + 4)
C0 = 3*A**2*(A + 1)*B - A**2*(A + 2)*(2*A*k + (A + 2)*d)
Y = S.Poly(M*(C0 + C1*Q) + 3*(A + 1)*T*R**2 - 2*G*H, U)
J = S.Poly((A + 1)*(Q**2 + 3*T**2*R) - H**2, U)
D = M*G + Q**2*H
K = A**4*k**2*d - (A+1)*B**3
residual = (A+1)*(Q**6 + 3*T**2*R*Q**4 + 3*T*M*R**2*Q**2 + M**2*R**3) + K*M**2 - D**2
assert S.expand(residual - M**2*Q*E0 - Q**2*(M*Y.as_expr() + Q**2*J.as_expr())) == 0
P, E = Y.div(S.Poly(Q, U))
assert S.expand(A*E.nth(1)-E0) == 0
P2, E2 = (P*S.Poly(M, U)).div(S.Poly(Q, U))
R2 = P2 + J
assert R2.degree() == 1
eqs = [S.factor(y) for y in [E.nth(1), E.nth(0), R2.nth(1), R2.nth(0)]]
assert S.factor(eqs[2].subs(u, 0) - (A+1)*A*n*(3*A+4)) == 0
exceptional = {A: -S.Rational(4,3), u: 0}
assert S.expand(eqs[0].subs(exceptional) + B**2) == 0

eqs = [e.subs(u, 1) for e in eqs]
exceptional = {A: -S.Rational(4,3)}
assert S.expand(eqs[2].subs(exceptional) - (3*B+4)/9) == 0
assert S.expand(eqs[0].subs(exceptional) - (-9*B**2+16*d+12)/9) == 0

# Generic case A*(A+1)*(3*A+4) nonzero.
assert S.factor(eqs[2].diff(n) - (A+1)*A*(3*A+4)) == 0
ns = S.factor(-eqs[2].subs(n, 0)/eqs[2].diff(n))
L = [S.fraction(S.factor(eqs[i].subs(n, ns)))[0] for i in [0, 1, 3]]
assert S.expand(S.Poly(L[0], B).LC() - 48*(A+1)) == 0
X = [S.factor(S.rem(p, L[0], B)) for p in L[1:]]
Y = [S.resultant(L[0], p, B) for p in X] + [S.resultant(*X, B)]
# Remove only constants and factors excluded above.
J = []
for poly in Y:
    _, factors = S.factor_list(poly)
    J.append(S.prod(g**i for g,i in factors if g not in [A, A+1, 3*A+4]))
z = S.gcd(S.resultant(J[0], J[2], d), S.resultant(J[1], J[2], d))
roots = set(S.ground_roots(z, A))
assert roots - {0, -1, -S.Rational(4,3)} == {-S.Rational(8,9)}
subs = {A: -S.Rational(8,9)}
assert S.gcd(S.gcd(*[g.subs(subs) for g in J[:2]]), J[2].subs(subs)) == 1
print("No rational aligned chart with real quadratic conjugate nonflex poles.")
