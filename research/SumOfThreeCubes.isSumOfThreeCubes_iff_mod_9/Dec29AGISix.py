"""Exact eliminations for Dec29AGISix.md. Run with Python 3 and SymPy."""
import sympy as s

x, v, k, h, u, t, c0, c1, e, b, d = s.symbols("x v k h u t c0 c1 e b d")
q = s.Rational
c = -q(4, 3)*x**3 + k*x**2 + c1*x + c0
D = -q(9, 16)*c.subs(x, -x)
R, X = x*x+t, x+d
T, V = (3-2*v)*x+b, v*x+h
U = c+(3-v)*x**2+u-c0
B = 4*X**3+3*V**2+e
A = s.Poly(6*U*V-B*T+12*R*X**2+4*D, x).nth
J = s.Poly(c*B+3*U**2+4*D*T+12*R**2*X, x).nth
P4 = -8*c1/3-k**2-16*t/3
P2 = c1**2-2*k*c0-16*t**2/3
assert s.expand(R**3-c*D-(t**3+q(9,16)*c0**2) + q(9,16)*(P4*x**4+P2*x**2)) == 0
replace = {}

def reduced(f):
    for a, y in replace.items():
        f = f.subs(a, y)
    return s.factor(f)

def solve(f, a, pivot):
    f = reduced(f)
    assert s.cancel(s.diff(f, a)-pivot) == 0
    replace[a] = s.factor(-f.subs(a, 0)/pivot)

solve(J(5), d, -16)
solve(A(3), b, -4)
solve(J(4), c1, -4)
solve(P4, t, -q(16, 3))
solve(J(3), e, -q(4, 3))
solve(A(1), u, -6*(v-3))
assert reduced(A(2)) == 0
print("Six linear eliminations verified")

# At k=0 the two reflection equations force t=c1=0.
F0 = s.cancel(reduced(A(0))*128*(v-3))
G0 = s.cancel(reduced(J(0))*4096*(v-3)**2)
for sub, z in [({k:0, h:-(v**3-4*v**2+10*v-6)/8}, v), ({k:0, v:0}, h)]:
    f = s.cancel(F0.subs(sub))
    g = s.cancel(G0.subs(sub))
    assert s.Poly(g, c0).degree() == 2
    assert not s.Poly(g, c0).LC().free_symbols
    res = s.factor(s.resultant(f, g, c0))
    assert res != 0 and res.free_symbols == {z}
    print("k zero, resultant in", z, res)

solve(P2, c0, -2*k)
assert reduced(J(1)) == 0 and reduced(J(2)) == 0
F = s.cancel(reduced(A(0))*128*k*(v-3))
H = s.cancel(reduced(J(0))*4096*k**2*(v-3)**2)
assert s.Poly(F, h).degree() == 3 and s.Poly(F, h).LC() == 768*v**2
assert s.Poly(H, h).degree() == 4
assert s.expand(H.subs(v,0)-1728*k**4*(4*h-2*k-3)**2) == 0
for sub, expected, z in [
        ({v:2}, 4*h+3, k),
        ({k:v*(v-2)/2}, v*(8*h+3*v**3-12*v**2+18*v-6)**2, v)]:
    g = s.gcd(s.Poly(F.subs(sub),z,h,domain=s.QQ), s.Poly(H.subs(sub),z,h,domain=s.QQ))
    assert g.monic() == s.Poly(expected,z,h,domain=s.QQ).monic()
print("Exceptional factors verified")

res = s.Poly(s.resultant(F, H, h), k,v,domain=s.ZZ)
factor = 2**40*3**9*k**4*v**8*(v-2)**2*(v-3)**4*(2*k-v**2+2*v)**4
G = res.exquo(s.Poly(factor,k,v,domain=s.ZZ)).as_expr()
if s.Poly(G,k,v).LC() < 0:
    G = -G
p = s.Poly(G,k)
assert p.degree() == 10 and s.degree(G,v) == 20
assert s.factor(p.LC()) == 8192*(v-3)**2*(v-1)
assert s.expand(p.TC()-v**8*(v-2)**8*(4*v**2-33*v+66)**2) == 0
mod = s.Poly(G.subs(v,4), k, modulus=13).monic()
assert mod.as_expr() == k**10+5*k**9+4*k**8-2*k**7+k**5+5*k**4+k**3+3*k+5
assert mod.is_irreducible
print("Degree-ten factor and irreducibility verified")

disc = s.Poly(s.discriminant(G, k), v, modulus=13)
common = s.gcd(disc, disc.diff())
rad = disc.exquo(common)
simple = rad.exquo(s.gcd(rad, common*s.Poly(p.LC(),v,modulus=13)))
assert simple.degree() == 32
print("Verified 32 simple discriminant roots away from the leading coefficient")
