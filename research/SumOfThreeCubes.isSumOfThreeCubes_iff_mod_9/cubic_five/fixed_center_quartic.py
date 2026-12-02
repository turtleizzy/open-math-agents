from fractions import Fraction
from math import gcd
from functools import lru_cache
import sympy as sy
n=114
def norm(t):
 u,v,w=t
 return u**3+n*v**3+n*n*w**3-3*n*u*v*w
def coeffs(c,q):
 S=[(3,0,0),(0,0,0),(-2*q,0,0)]
 for j in range(3,28):
  u,v,w=S[j-3];a,b,d=S[j-2]
  S.append((q*(-a-c*u+n*w),q*(-b-c*v+u),q*(-d-c*w+v)))
 sums=[None]+[norm(S[j])//q**j for j in range(1,28)]
 assert all(sums[j]*q**j==norm(S[j]) for j in range(1,28))
 cs=[1]
 for j in range(1,28):
  val=-sum(cs[j-i]*sums[i] for i in range(1,j+1))
  assert val%j==0
  cs.append(val//j)
 return cs
def valuate(p,k):
 z=0
 for a in p:z=z*k+a
 return z
def garner(c):
 Q=sy.symbols('q')
 cs=[coeffs(c,q) for q in range(1,5)]
 def get(k):
  vals=[(k**3-(n-c**3))**9]+[valuate(p,k) for p in cs]
  # Newton forward interpolation on 0,1,2,3,4.
  z=[0]*5; p=[1]
  for i in range(5):
   u=Fraction(vals[0],sy.factorial(i))
   for j in range(i+1):z[j]+=u*p[j]
   p=[(p[j-1] if j else 0)-i*(p[j] if j<len(p) else 0) for j in range(len(p)+1)]
   vals=[b-a for a,b in zip(vals,vals[1:])]
  assert all(a.denominator==1 for a in z)
  return [int(a) for a in z]
 return get
def run(c):
 u=n-c**3
 ks=[s*int(d) for d in sy.divisors(abs(u)) for s in [-1,1]]
 rs0=[k for k in ks if all((k**3-u)%p==0 for p in [7,13,19])]
 g=garner(c)
 q=sy.symbols('q')
 rows=[]
 for k in rs0:
  co=g(k)
  assert co[0] or any(co[1:])
  roots=sy.polys.polytools.ground_roots(sy.Poly.from_list(list(reversed(co)),q))
  ns=[int(z) for z in roots if z.is_Integer and z !=0 and int(z)%(19*7**3*13**3)==0]
  if ns:rows.append((k,ns))
 return len(ks),len(rs0),rows
if __name__=='__main__':
 import sys
 for c in map(int,sys.argv[1:]):print(c,run(c),flush=True)
