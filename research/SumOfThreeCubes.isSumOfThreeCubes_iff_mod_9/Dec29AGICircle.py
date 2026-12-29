"""Exact symbolic checks for the elimination and family in Dec29AGICircle.md.
Run python3 Dec29AGICircle.py with SymPy. All assertions should pass.
"""
import sympy as sp

def numerator(f):
    return sp.fraction(sp.cancel(f))[0]

def swap(f, a, b):
    return f.xreplace({a:b, b:a})

# Coordinate reduction in the cubic function field.
a,b,c,A,B,C,k,K,D,g,h,u,t,n = sp.symbols('a b c A B C k K D g h u t n')
P = a+b*u+c*t
Q = A+B*u/t+C/t
Z = g+h*u**2/(D*t)+k*u+K*u/t
R = sp.rem(sp.expand(P*Q*(P+Q)+Z**3-n), u**3-D**2*t*(t+1),u).expand()

def coef(i,j):
    return R.coeff(u,i).coeff(t,j)

assert sp.expand(coef(0,2)-(A*c**2+D**2*k**3)) == 0
assert sp.expand(coef(1,1)-(2*A*b*c+B*c**2+3*D*h*k**2)) == 0
assert sp.expand(coef(2,0)-(A*b**2+2*B*b*c+3*g*k**2+3*h**2*k)) == 0

# h nonzero, 4 p^3 q^3=1. D=2 and g=1 after scaling.
x,y = sp.symbols('x y')
v = -x-2*y
ex = {D:2,A:c/2,a:C/2,k:-c/2,K:-C/2,B:-b-3*h/2}
assert sp.expand(coef(2,0).xreplace(ex)+3*c*(2*(b+h)**2-c*g)/4) == 0
assert sp.expand(coef(0,1).xreplace(ex).xreplace(
    {g:1, c:2*x**2, C:2*y**2, b:v, h:2*(x+y)}) + 2*x**2*(x**4+8*x+6*y)) == 0

# h nonzero, 4 p^3 q^3 != 1, g=0. Then n=0.
assert sp.expand(R.xreplace({D:1,A:c,a:C,k:-c,K:-C,h:1,g:0,b:-1,B:-1})+n)==0

# h and g nonzero, 4 p^3 q^3 != 1.
p,q,l = sp.symbols('p q l')
L = 1-4*p**3*q**3
b0 = -3*q**2*(1+2*p**2*q)/L
B0 = swap(b0,p,q)
M = -(2*p**3*q**3+3*p*q**2+1)**2/(p*L**2)
N = swap(M,p,q)
sub = {D:1, c:M, C:N, b:b0*l, B:B0*l, k:p*M, K:q*N,
       a:-q**3*N, A:-p**3*M, g:l**2, h:l}
for i in range(3):
    assert numerator(coef(i,2-i).xreplace(sub)) == 0
pairs = []
for i in range(3):
    expr = sp.Poly(coef(i,1-i).xreplace(sub).expand(deep=False),l)
    assert set(expr.monoms()) == {(i,), (i+3,)}
    pairs.append(tuple(sp.factor(expr.nth(j)) for j in (i,i+3)))
F,G = pairs[2]
assert G==3
polys = []
for i,(V,W) in enumerate(pairs[:2]):
    J = numerator(3*V-W*F)
    if i==0:
        factor = (2*p**3*q**3+3*p*q**2+1)**2
        assert sp.rem(J,factor,p)==0
        J = sp.cancel(J/factor)
    else:
        J *= p*q
    terms = sp.Poly(J,p,q).terms()
    assert all((r+s)%3==0 for (r,s),_ in terms)
    T = sum(v*x**((2*r-s)//3)*y**((2*s-r)//3) for (r,s),v in terms)
    T = numerator(T)
    polys.extend([T,swap(T,x,y)])
r1 = sp.resultant(polys[0],polys[1],y)
r2 = sp.resultant(polys[0],polys[2],y)
assert sp.Poly(sp.gcd(r1,r2),x).monic() == sp.Poly(x**13*(x+1)**19*(2*x+1)**25,x).monic()
print('h nonzero: elimination verified')

# h=0. The condition on the ratio c/C and the norm of that condition.
T = coef(0,1).xreplace({D:1,k:p*c,K:q*C,b:0,B:0,h:0,g:0,a:-q**3*C,A:-p**3*c})
assert sp.expand(T-c**2*(c*p**3*(p**3+1)+C*(2*p**3*q**3+1+3*p**2*q)))==0
w=x+y
v=x*y
r=x**2/y
norm = r*(r+1)*swap(r*(r+1),x,y) - (2*v+1+3*x)*(2*v+1+3*y)
assert numerator(norm+3*v**2+(12+9*w)*v+1+3*w-w**3)==0
z,r0=sp.symbols('z r0')
w0=(3*z**2-11)/4
v0=(3*z**3-9*z**2-3*z+17)/8
assert sp.expand(3*v0**2+(12+9*w0)*v0+1+3*w0-w0**3)==0
assert sp.expand(4*v0-w0**2+3*(z-1)**2*(z+1)*(3*z-5)/16)==0

# Explicit change of parameters, the family equation and the circle.
m,s,o,H0=sp.symbols('m s o H0')
def check(f):
    assert sp.rem(numerator(f),o**2+o+1,o)==0
def conj(f):
    return f.xreplace({o:-1-o})
j=1+2*o
r0=(m-s)/(m+s)
z0=sp.cancel((5-r0**2)/(3+r0**2))
H=m**2+m*s+s**2
T=m**2-m*s+s**2
D0=m**6+m**3*s**3+s**6
d=m**3-o*s**3
U=-(m-o*s)*conj(d)
V=conj(U)
check(U/H**2-(3*z0**2-11+j*r0*(z0**2-1))/8)
check(U*V-H*D0)
alpha=(conj(o)*m+s)*d
gamma=-(o*m+s)*(m-conj(o)*s)**3
kappa=(o*m+s)*(m-conj(o)*s)**2
scale=j*m*s*(m+s)
eta=H0
Pnum=alpha+gamma*eta
Qnum=conj(alpha)*eta+conj(gamma)
check(-Pnum*Qnum*(Pnum*eta-Qnum)
    +(kappa*eta-conj(kappa))**3*(d+conj(d)*eta)
    -scale**3*(m**3+s**3)*eta**2)
check(V*kappa-gamma*d)
check(6*alpha-j*(-3*(m**4+s**4)+j*(m-s)**3*(m+s)))
check(gamma*conj(gamma)-T*H**3)
print('h zero: norm, parametrization, family and circle verified')
