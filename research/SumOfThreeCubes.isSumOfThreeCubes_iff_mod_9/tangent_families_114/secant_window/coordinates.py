"""Tangent and secant parametrizations in primitive tangent-direction lattices."""
import json
from pathlib import Path
from math import gcd
from functools import reduce
import sympy as s
X=s.Symbol('x')
SUR=[1,1,1,-114]; C=[55956937,-14232281,-55648340,2]
folder=Path(__file__).resolve().parent.parent
rows=json.loads((folder/'certified.json').read_text())['families']
def eg(a,b):
 if b==0:return 1,0,a
 l,r,g=eg(b,a%b);return r,l-(a//b)*r,g
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def basis(P):
 a,b,c=[i*i for i in P[:3]];x,y,g=eg(a,b);k=gcd(g,c)
 u=[b//g,-a//g,0];v=[c//k*x,c//k*y,-g//k]
 while True:
  if dot(v,v)<dot(u,u):u,v=v,u
  k=(2*dot(u,v)+dot(u,u))//(2*dot(u,u))
  if not k:return u,v
  v=[b-k*a for a,b in zip(u,v)]
def get(P):
 u,v=basis(P);W=[a*X+b for a,b in zip(u,v)]+[0]
 F=sum(f*t**3 for f,t in zip(SUR,W)); B=sum(f*p*t**2 for f,p,t in zip(SUR,P,W))
 H=[s.expand(p*F-3*B*t) for p,t in zip(P,W)]
 h=reduce(gcd,(int(c) for h in H for c in s.Poly(h,X).all_coeffs()))
 H=[q/h for q in H]; H=[s.Poly(q,X) for q in H]; A=sum(f*c*c*q for f,c,q in zip(SUR,C,H)); B=sum(f*c*q*q for f,c,q in zip(SUR,C,H))
 G=[c*B-q*A for c,q in zip(C,H)]
 g=reduce(gcd,(int(c) for f in G for c in f.all_coeffs()));G=[f.exquo_ground(g) for f in G]
 polys=[[int(f.nth(i)) for i in range(7)] for f in G];D=G[-1];r=reduce(gcd,[int(s.resultant(D,f)) for f in G[:3]])
 assert all(poly.degree()==6 for poly in G) and r
 return {'P':P,'u':u,'v':v,'forms':polys,'resultant':abs(r),'real_roots':int(D.count_roots(-s.oo,s.oo))}
