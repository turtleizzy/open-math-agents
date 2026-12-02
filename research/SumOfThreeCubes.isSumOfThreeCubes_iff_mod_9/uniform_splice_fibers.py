"""Finite-field certificates for the characteristic-zero exceptional pairs."""
import numpy as np, re
from ast import literal_eval
from functools import reduce
from pathlib import Path
P=101
def trim(a):
    j=np.flatnonzero(a)
    return a[:j[-1]+1] if j.size else np.zeros(0, dtype=np.int64)
class Poly:
    def __init__(self,a):
        if isinstance(a,Poly):self.a=a.a
        else:self.a=trim(np.array([a] if isinstance(a,(int,np.integer)) else a,dtype=np.int64)%P)
    def __add__(self,b):
        b=Poly(b).a;a=self.a
        if len(a)<len(b):a,b=b,a
        w=a.copy();w[:len(b)]+=b
        return Poly(w)
    __radd__=__add__
    def __neg__(self):return Poly(-self.a)
    def __sub__(self,b):return self+(-Poly(b))
    def __rsub__(self,b):return Poly(b)+(-self)
    def __mul__(self,b):
        b=Poly(b).a
        # Reduced coefficients are at most 100; this proves int64 convolution is exact.
        assert min(len(self.a),len(b))*(P-1)**2 < 2**63
        return Poly(np.convolve(self.a,b)) if self.a.size and b.size else Poly(0)
    __rmul__=__mul__
    def __pow__(self,n):
        if n==0:return Poly(1)
        q=self**(n//2)
        return q*q*self if n%2 else q*q
    @property
    def deg(self):return len(self.a)-1
def gcdp(A,B):
    a,b=A.a.copy(), B.a.copy()
    while len(b):
        ib=pow(int(b[-1]),-1,P)
        for j in range(len(a)-len(b),-1,-1):
            t=int(a[j+len(b)-1])*ib%P
            if t:a[j:j+len(b)]=(a[j:j+len(b)]-t*b)%P
        a,b=b,trim(a[:len(b)-1])
    return Poly(a)
T=Poly([0,1])
src=Path(__file__).with_name('SeedCoefficients.lean').read_text()
rows={j:literal_eval(re.search(rf'def family{j}\b.*?\n  !(\[.*?\]\])\n',src,re.DOTALL)[1]) for j in [1,2,3,6,12]}
def ev(row,z):
    return reduce(lambda a,c:a*z+int(c%P),row,Poly(0))
def seed(j,t):
    return [ev(r,t**3)*(t if i==3 else 1) for i,r in enumerate(rows[j])]
def rich(t):
    k=3*t**3; h=1-k+k*k
    return [(1+k)*h,3*k-1-k**3,3*k*(1-k),3*t*h]
def polar(p,q):
    return sum((p[i]**2*q[i] for i in range(3)), Poly(0))-p[3]**2*q[3]
def chord(p,q):
    a,b=polar(q,p),polar(p,q)
    return [a*x-b*y for x,y in zip(p,q)]
def tangent(p,b=1):
    a,c,e,_=p
    u=[-b*c*c-e*e,b*a*a,a*a,Poly(0)]
    f,m=polar(u,u),polar(u,p)
    return [f*x-3*m*y for x,y in zip(p,u)]
def perm(p,perm):
    return [p[i] for i in perm]+[p[3]]
def curve(j,op,t):
    p=rich(t) if j==0 else seed(j,t)
    if isinstance(op,tuple):
        s,idx=op
        return chord(p,perm(seed(j,s*t),idx))
    if op>=1:p=tangent(p)
    if op>=2:p=tangent(p,28)
    return p
# (seed, operation, omitted coordinate of the second infinity, degree bound
# for the first curve, evaluation of second parameter, evaluation of first parameter)
ROWS = [
    (1,0,0,12,1,2), (1,0,1,12,1,2), (2,0,0,18,1,1), (2,0,1,18,1,1),
    (3,0,0,36,1,2), (3,1,0,252,1,1), (3,2,0,1764,1,1),
    (6,(-97,(0,2,1)),1,192,1,1), (6,(-2,(1,2,0)),1,192,1,1),
    (6,(4,(0,2,1)),1,192,1,1), (12,0,0,48,1,1), (12,1,0,336,1,1),
    (12,2,0,2352,1,1), (0,1,0,63,1,1),
]


def verify(j,op,omit,degree,second_eval,first_eval):
    perm_b=(2,0,1) if omit==0 else (0,2,1)
    pa=curve(j,op,T)
    pb=perm(rich(T),perm_b)
    seed_degree={0:9,1:12,2:18,3:36,6:48,12:48}[j]
    theoretical=seed_degree*(4 if isinstance(op,tuple) else 7**op)
    assert degree==theoretical
    assert max(x.deg for x in pa)==degree and max(x.deg for x in pb)==9
    assert reduce(gcdp,pa).deg==reduce(gcdp,pb).deg==0
    assert pa[3].deg>=0
    assert (sum(pa[i] for i in range(3) if i!=omit)).deg>=0
    for fixed_first,parameter in ((False,second_eval),(True,first_eval)):
        w=(chord(curve(j,op,Poly(parameter)),pb) if fixed_first
           else chord(pa,perm(rich(Poly(parameter)),perm_b)))
        bound=2*(9 if fixed_first else degree)
        assert w[3].deg==bound
        assert all(x.deg<=bound and gcdp(w[3],x).deg==0 for x in w[:3])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without the optimization flag to check the assertions.")
    for row in ROWS:
        verify(*row)
    print(f"Verified {len(ROWS)} pairs of curves and {6*len(ROWS)} nonzero fiber resultants over F_101.")
