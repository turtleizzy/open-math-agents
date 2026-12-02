"""Verify local certificates for one fixed chart-changing secant at every prime."""
from math import gcd, prod
from pathlib import Path
import json
import sys

import sympy as sp

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"tangent_families_114"))
from secants import plane_forms
from check import cubic


def valuation(x,p):
    x=abs(int(x))
    if not x: return float("inf")
    e=0
    while x%p==0:
        x//=p
        e+=1
    return e


def hom(f,u,v,d):
    return sum(int(f.nth(i))*u**i*v**(d-i) for i in range(d+1))


def data():
    t=sp.symbols("t")
    row=json.loads((HERE.parent/"tangent_families_114"/"certified.json").read_text())["families"][5]
    assert row["P"]==[-3457,1106,3539,337]
    coeff=plane_forms(row)
    assert coeff[-1]==row["coefficients"]
    irreducible=row["irreducible_mod"]
    assert sp.isprime(irreducible) and coeff[-1][0]%irreducible
    assert all(cubic(coeff[-1],u,1)%irreducible for u in range(irreducible))
    assert gcd(*(cubic(coeff[-1],u,v) for u,v in [(1,0),(0,1),(1,1),(1,-1)]))==1
    assert 7*19-4*33==1
    r=[sp.Poly(cubic(f,7*t-33,19-4*t),t) for f in coeff]
    v=[int(f.eval(0)) for f in r]
    g=gcd(*v)
    seed=[x//g for x in v]
    assert seed==[-22053174079,-10097733964,22763739509,710509279]
    q=[seed[1],seed[0],seed[2],seed[3]]
    assert sum(x**3 for x in q[:3])==114*q[3]**3
    assert sum(a*a*b for a,b in zip(row["P"][:3],q))!=114*row["P"][3]**2*q[3]
    a=sum(x*x*f for x,f in zip(q[:3],r))-114*q[3]**2*r[3]
    b=sum(x*f*f for x,f in zip(q[:3],r))-114*q[3]*r[3]*r[3]
    raw=[x*b-a*f for x,f in zip(q,r)]
    content=gcd(*(gcd(*map(int,f.all_coeffs())) for f in raw))
    return r,[f.exquo_ground(content) for f in raw]


if __name__=="__main__":
    cert=json.loads((HERE/"clear_primes.json").read_text())
    assert cert["data"]==[710509279,5,-33,19,[1,0,2]]
    r,s=data()
    F,H=r[-1],s[-1]
    assert H.eval(0)==0
    ns=gcd(*(int(f.eval(0)) for f in s[:3]))
    rs=gcd(*(int(f.eval(0)) for f in r))
    numbers=[abs(int(F.eval(0))),abs(int(H.diff().eval(0))),ns]
    factors=[{int(p):e for p,e in f.items()} for f in cert["factors"]]
    for n,f in zip(numbers,factors,strict=True):
        assert n==prod(p**e for p,e in f.items()) and all(sp.isprime(p) and e>0 for p,e in f.items())
    bad=set().union(*(set(f) for f in factors))
    assert bad=={int(k) for k in cert["local"]}
    for key,(mode,proof) in cert["local"].items():
        p=int(key)
        if mode=="simple":
            a=proof
            assert H.eval(a)%p==0 and H.diff().eval(a)%p!=0
            assert F.eval(a)%p and any(f.eval(a)%p for f in s[:3])
        else:
            assert mode=="tail"
            h=valuation(H.diff().eval(0),p)
            b=valuation(ns,p)
            e=valuation(F.eval(0),p)
            assert e==valuation(rs,p)
            tail=max(h,b,e)+1+h-b
            assert {int(m) for m in proof}==set(range(1,tail))
            for exponent,(u,v) in proof.items():
                assert gcd(u,v)==1
                source=[valuation(hom(f,u,v,6),p) for f in s]
                target=[valuation(hom(f,u,v,3),p) for f in r]
                assert target[-1]==min(target)
                assert source[-1]-min(source)==int(exponent)
    zero_products=[]
    for u,v in [(-1,0),(-1,1),(405,1)]:
        first=[hom(f,u,v,3) for f in r]
        second=[hom(f,u,v,6) for f in s]
        assert first[-1] and second[-1]
        zero_products.append(abs(first[-1]*second[-1])//(gcd(*first)*gcd(*second)))
    assert gcd(*zero_products)==2
    at_zero=[int(f.eval(0)) for f in r]
    at_three=[int(f.eval(3)) for f in r]
    q=[at_three[i]//gcd(*at_three) for i in (1,0,2,3)]
    point=[n//gcd(*at_zero) for n in at_zero]
    left=sum(q[i]**2*point[i] for i in range(3))-114*q[3]**2*point[3]
    right=sum(q[i]*point[i]**2 for i in range(3))-114*q[3]*point[3]**2
    third=[right*a-left*b for a,b in zip(q,point)]
    assert [n%2 for n in q]==[0,1,1,0]
    assert [n%2 for n in point]==[1,0,1,1]
    assert [n%2 for n in third]==[1,1,0,1]
    print("Verified all prescribed local valuations, including zero at 2 with a moving center.")
