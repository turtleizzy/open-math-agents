"""Verify the nine integral tangent families. Uses only Python standard library."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd,prod
from pathlib import Path
import json

def add(*fs):
    return [sum(f[i] if i<len(f) else 0 for f in fs) for i in range(max(map(len,fs)))]

def scale(f,c):return [v*c for v in f]

def mul(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):h[i+j]+=a*b
    return h

def cubic(f):return mul(mul(f,f),f)

def value(f,x,y):
    n=len(f)-1
    return sum(t*x**(n-k)*y**k for k,t in enumerate(f))

def det(M):
    n=len(M)
    if n==1:return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n))

def disc(F):
    a,b,c,d=F;f3=[a,b,c,d];f2=[3*a,2*b,c]
    mat=[f3+[0],[0]+f3,f2+[0,0],[0]+f2+[0],[0,0]+f2]
    res=det(mat)
    assert res%a==0
    return -res//a

def norm_cubes(x):
    return sum(t**3 for t in x[:3])-114*x[3]**3

def audit():
    root=Path(__file__).resolve().parent
    data=json.loads((root/'certified.json').read_text())
    certified={2}
    for pstr,(g,factors) in sorted(data['pratt'].items(),key=lambda pair:int(pair[0])):
        p=int(pstr)
        assert len(dict(factors))==len(factors)
        assert all(q in certified and e>=1 for q,e in factors)
        assert prod(q**e for q,e in factors)==p-1
        assert 1<g<p and pow(g,p-1,p)==1
        assert all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q,e in factors)
        certified.add(p)
    pairs=set();total_special=0;split_special=0
    for R in data['families']:
        P,U,V=(R[k] for k in ['P','U','V'])
        assert gcd(*P)==1 and P[3]>0 and norm_cubes(P)==0 and U[3]==0 and V[3]==1
        E=(1,1,1,-114)
        assert all(sum(e*a*a*t for e,a,t in zip(E,P,W))==0 for W in (U,V))
        W=[[u,6*v] for u,v in zip(U,V)]
        cube=add(*(scale(cubic(f),e) for e,f in zip(E,W)))
        mixed=add(*(scale(mul(f,f),e*a) for e,a,f in zip(E,P,W)))
        assert all(z%3==0 for z in cube)
        family=[add(scale([n//3 for n in cube],a),scale(mul(mixed,f),-1)) for a,f in zip(P,W)]
        assert add(*(scale(cubic(f),e) for e,f in zip(E,family)))==[0]*10
        # The last coordinate is the independently expanded tangent denominator.
        F=family[3]
        assert F==R['coefficients'] and gcd(*F)==1
        u9={min(z%9,-z%9) for x,y in product(range(9),repeat=2) if (z:=value(F,x,y))%3}
        u7={pow(z,2,7) for x,y in product(range(7),repeat=2) if (z:=value(F,x,y))%7}
        assert u9=={R['unit9']}=={min((4*P[3])%9,(-4*P[3])%9)}
        assert u7=={R['unit7']}=={pow(P[3]*5,2,7)}
        assert pow(value(F,*R['witness7']),2,7)==R['unit7']
        assert min(F[0]%9,-F[0]%9)==R['unit9']
        pairs.add((R['unit9'],R['unit7']))
        q0=R['irreducible_mod']
        assert q0 in certified and value(F,1,0)%q0
        assert all(value(F,x,1)%q0 for x in range(q0))
        assert disc(F)==R['discriminant']!=0
        fq=R['discriminant_factorization']
        assert len(fq)==len(dict(fq)) and all(q in certified and e>0 for q,e in fq)
        assert prod(q**e for q,e in fq)==abs(disc(F))
        expected={q for q,e in fq}-{3,7}
        assert expected=={int(q) for q in R['witnesses']}
        for qstr,points in R['witnesses'].items():
            q=int(qstr);residues=[value(F,*point)%q for point in points]
            assert all(residues)
            if q%3==1:assert len({pow(v,(q-1)//3,q) for v in residues})==3
            else:assert len(residues)==1
            total_special+=1
            if q%3==1:split_special+=1
    assert len(data['families'])==9 and pairs==set(product((1,2,4),(1,2,4)))
    print(f'Verified nine exact degree-three tangent families for 114, all nine cubic-class pairs at 9 and 7, and irreducibility of each denominator.')
    print(f'Checked {total_special} discriminant-prime rows outside 3 and 7, including {split_special} split-prime rows; {len(certified)} primes certified recursively, largest {max(certified)}.')
if __name__=='__main__':audit()
