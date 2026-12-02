"""Check both discriminants for the constant lift of a cubic pair sum."""
from sympy import Poly, discriminant, expand, symbols

q,a,c,n,A,C = symbols('q a c n A C')
d = n-q**3
G = -(1+4*a**3)*d**2-12*a**2*c*q*d-12*a*c**2*q**2+4*c**3
F = (1728*A**7+6480*A**6+9396*A**5+6615*A**4+2349*A**3+405*A**2+27*A
     -16*C**3 + C**2*(512*A**3-2640*A**2+528*A+8)
     +C*(-4096*A**6-13056*A**5-15072*A**4-6140*A**3-996*A**2-240*A-1))
assert expand(discriminant(G,q) + 2985984*c**6*(4*a**3+1)*n**6
              *F.subs({A:a**3,C:c**3/n**2})) == 0
f = 64*A**3+48*A**2-96*A+1
g = 128*A**3+129*A**2+54*A-1
assert expand(discriminant(F,C) + 6912*A**2*f**2*g**3) == 0
for poly,p in ((f,5),(g,7)):
    assert int(Poly(poly,A).LC())%p != 0
    assert all(int(poly.subs(A,r))%p != 0 for r in range(p))
print('Both discriminant identities and both rational-root exclusions verified.')
