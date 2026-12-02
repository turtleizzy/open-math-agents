"""Possible p-adic contents at a parameter yielding integral affine coordinates."""
from math import gcd,comb
from functools import reduce
import sympy as sp
from sympy.polys.galoistools import gf_gcd
from sympy.polys.domains import ZZ
def reducep(a,p):
 t=list(reversed([i%p for i in a]))
 while t and not t[0]:t.pop(0)
 return t
def roots(forms,p):
 pol=[reducep(f,p) for f in forms]
 g=reduce(lambda a,b:gf_gcd(a,b,p,ZZ),pol)
 assert g
 if len(g)<=1:return []
 d=sp.Poly.from_list(g,sp.Symbol('X'),modulus=p)
 return [int(-f.nth(0)*pow(int(f.nth(1)),-1,p))%p for f,e in d.factor_list()[1] if f.degree()==1]
def affine(f,r,p):return [sum(f[j]*comb(j,i)*r**(j-i) for j in range(i,7))*p**i for i in range(7)]
def value(f,a,p):
 r=0
 for c in reversed(f):r=(r*a+c)%p
 return r
def options(forms,p):
 result=[]
 def visit(fs,e,chart,h,residue):
  content=reduce(gcd,[abs(c) for f in fs for c in f]);k=0
  while content%p==0:content//=p;k+=1
  if k:fs=[[c//(p**k) for c in f] for f in fs];e+=k
  if h>100:raise RuntimeError('infinite branch')
  ff=reducep(fs[-1],p)
  if len(ff)>0 and (p>6 or any(value(fs[-1],a,p) for a in range(p))):
   result.append([e,chart,h,residue,[int(i%(8 if p==2 else 9 if p==3 else p)) for i in fs[-1]]])
  for r in roots(fs,p):
   visit([affine(f,r,p) for f in fs],e,chart,h+1,residue+(p**h)*r)
 visit(forms,0,0,0,0)
 visit([affine(f[::-1],0,p) for f in forms],0,1,1,0)
 return result
